//! Plays on dealing, products, the check and disclosure. Each ends in a signature on a message that no caller
//! approved, or in the stored share of an honest party, and takes one response of one attempt.
use attacks_gyre as gyre;
use gyre::algebra::{divide, express, inverse, key_from_low, key_from_nonce, minus};
use gyre::check::{CHECK_VALUES, END_VALUES};
use gyre::circuit::{N1, N2, SLOTS};
use gyre::deal::{PARCEL_HEAD, deal, total};
use gyre::desk::{Batch, Shown, Side, ask, at, in_clear};
use gyre::field::{HALF, inverses, is_non_residue, pow};
use gyre::finish::Key;
use gyre::hash::digest;
use gyre::message::*;
use gyre::outcome::{dropped, event};
use gyre::poly::weights;
use gyre::switch::Switch;
use gyre::transport::{SEAL_BYTES, code, put_answers, seals};
use gyre::wire::{numbers, packed, unpack};
use gyre::world::{Record, World};
use mldsa::Q;
use mldsa::ring::{add, centre, from_signed, mul, sub};
use tape::{BITS, begin, from_seeds, guess, own_seeds, second_start, slot_roots, tape};

mod tape;

/// Whether two values for a slot stand as the sums that its two factors take of terms for the bits of xi.
fn ratio(pair: &[u32], xi: u32, term: impl Fn(usize, bool) -> u32) -> bool {
    let sum = |bits: std::ops::Range<usize>| bits.map(|i| term(i, xi >> i & 1 == 1)).fold(0, add);
    let (low, high) = (sum(0..13), sum(13..23));
    mul(pair[0], sub(high, low)) == mul(pair[1], high)
}

/// The key from the values behind the bits.
fn from_values(world: &World, key: &Key, side: &Side, shown: &Shown, values: &[u32]) -> String {
    let xi = in_clear(&side.batch.task, values, &side.sums).xi;
    world.judge(key, &key_from_nonce(&shown.responses, &xi.0, &shown.challenges[0].c))
}

/// Squares of other values for the bits of all slots, and the factor (1/s' - 1/s)/2 by which a bit moves.
fn false_squares(squares: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut lie = squares.to_vec();
    (0..BITS).for_each(|i| lie[i] = pow(49, i as u32 + 1));
    let (old, new) = (inverses(&slot_roots(squares)[..BITS]), inverses(&slot_roots(&lie)[..BITS]));
    (lie, minus(&new, &old).into_iter().map(|x| mul(x, HALF)).collect())
}

/// A list of T + f + 1. The first f parties are corrupt and run on both sides. The last f + 1 get false squares and
/// fill a group with them, which opens the products of the slots under the masks of the true side.
fn two_views(t: usize, f: usize) -> String {
    let all = numbers(t + f + 1);
    let (mut world, _, sharing, task, processes) = begin(t, t + f + 1, f, &all[..f], "two views");
    let Some(mut side) = Side::open(&mut world, &task, processes) else {
        return world.outcome("the list is refused");
    };
    let squares = side.total().unwrap();
    let (lie, moves) = false_squares(&squares);
    let mut misled: Vec<_> = all[..f].iter().map(|&party| world.copy(side.process(party))).collect();
    misled.extend(side.part(&all[t..]));
    let mut other = side.fork(misled, &[&all[..f], &all[t..]].concat());
    other.sums(&mut world, &lie);
    side.sums(&mut world, &squares);
    let gap = minus(&other.total().unwrap(), &side.total().unwrap());
    assert_eq!(side.lock(&mut world), t);
    let (root, tests) = (slot_roots(&squares), &side.sums[2]);
    let kept = (0..SLOTS).filter(|&slot| is_non_residue(tests[slot])).take(N1);
    let step = |slot: usize| std::array::from_fn(|i| mul(moves[23 * slot + i], root[23 * slot + i]));
    let xi: Vec<_> = kept.map(|slot| bits_of_slot(&step(slot), &gap[2 * slot..], tests[slot])).collect();
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    world.judge(&sharing.key, &key_from_nonce(&shown.responses, &xi, &shown.challenges[0].c))
}

/// The number of a slot, ahead of any message. Bit i moves by step i or its negative, the two products move by the
/// scale times the sums that their factors take of these moves, and the test is the product of the scaled factors.
fn bits_of_slot(step: &[u32; 23], gap: &[u32], test: u32) -> u32 {
    let sums = |steps: &[u32]| {
        let mut out = vec![steps.iter().fold(0, |sum, &x| sub(sum, x))];
        for &x in steps {
            out.extend(out.clone().into_iter().map(|sum| add(sum, mul(2, x))));
        }
        out
    };
    let mut lows: Vec<(u32, u32)> = sums(&step[..13]).into_iter().zip(0..).collect();
    lows.sort();
    let (ratio, mut found) = (sub(1, mul(gap[1], inverse(gap[0]))), Vec::new());
    for (top, high) in (0u32..).zip(sums(&step[13..])) {
        let want = mul(high, ratio);
        for &(_, low) in lows[lows.partition_point(|x| x.0 < want)..].iter().take_while(|x| x.0 == want) {
            let factors = mul(296 + top.count_ones(), 941794 + top.count_ones() - low.count_ones());
            if mul(mul(gap[0], gap[0]), factors) == mul(test, mul(high, high)) {
                found.push(top << 13 | low);
            }
        }
    }
    assert_eq!(found.len(), 1);
    found[0]
}

#[test]
fn a_list_above_the_cap() {
    for (t, f) in [(3, 1), (5, 2), (17, 7)] {
        let name = format!("list-cap, {t} of {}, f {f}", t + f + 1);
        dropped("products", &name, &[Switch::ListCap], "forgery", || two_views(t, f));
    }
}

/// Four members. Party 4 gets false squares and shares a group with party 2, which has the true ones, and with the
/// corrupt party 1. The sum moves by a term in the points of party 4, which a guess of the bits and the points of
/// party 1 fix.
fn one_misled() -> String {
    let (mut world, _, sharing, task, processes) = begin(3, 4, 1, &[1], "one misled");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    let squares = side.total().unwrap();
    let (lie, moves) = false_squares(&squares);
    let own = world.inside(side.process(1)).work.as_ref().unwrap().attempts[0].tape.copy();
    let misled = side.part(&[4]);
    let mut other = side.fork(misled, &[1, 2, 4]);
    other.sums(&mut world, &lie);
    side.sums(&mut world, &squares);
    let true_sums = side.total().unwrap();
    side.again(&mut world, &[1, 2, 4]);
    let parts = [side.parts(), other.parts()].concat();
    let mixed: Vec<_> =
        (0..2 * SLOTS).map(|v| parts.iter().fold(0, |sum, part| add(sum, part.1[v]))).collect();
    let gap = minus(&mixed, &true_sums);
    side.again(&mut world, &[1, 2, 3]);
    assert_eq!(side.lock(&mut world), 3);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    let root = slot_roots(&squares);
    guess(&world, &sharing.key, &side, &shown, |slot, xi| {
        let point =
            |i: usize, bit: bool| sub(mul(4, own.0[i]), mul(3, if bit { root[i] } else { Q - root[i] }));
        ratio(&gap[2 * slot..], xi, |i, bit| mul(moves[23 * slot + i], point(23 * slot + i, bit)))
    })
}

#[test]
fn pads_that_read_no_view() {
    dropped("products", "pad-view", &[Switch::PadView], "forgery", one_misled);
}

/// Asks each group of three among four members for the parts of the round. If one pad serves a pair in both of its
/// groups, the twelve parts are linear in six pads and the three coefficients of the local values.
/// It gives those of X and X^2 at the first n places.
fn local_terms(world: &mut World, side: &mut Side, n: usize) -> [Vec<u32>; 2] {
    let pairs = [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)];
    let (mut forms, mut parts) = (Vec::new(), Vec::new());
    for group in [[2, 3, 4], [1, 3, 4], [1, 2, 4], [1, 2, 3]] {
        side.again(world, &group);
        for ((party, part), weight) in side.parts().into_iter().zip(weights(&group, 0)) {
            let mut form = vec![weight, mul(weight, party), mul(weight, party * party)];
            let shared = |pair: &(u32, u32)| group.contains(&pair.0) && group.contains(&pair.1);
            let sign = |pair: &(u32, u32)| {
                [0, 1, Q - 1][(pair.0 == party) as usize + 2 * (pair.1 == party) as usize]
            };
            form.extend(pairs.iter().map(|pair| if shared(pair) { sign(pair) } else { 0 }));
            forms.push(form);
            parts.push(part);
        }
    }
    [1, 2].map(|power| {
        let w = express(&forms, &(0..9).map(|k| (k == power) as u32).collect::<Vec<_>>()).unwrap();
        (0..n).map(|v| w.iter().zip(&parts).fold(0, |sum, (&w, part)| add(sum, mul(w, part[v])))).collect()
    })
}

/// No party is corrupt. The local values of a square a(X)^2 give the slope of a(X) up to the sign that the bit hides.
/// The top coefficients of a slot's two products hold no mask, so their ratio tests a guess of the 23 bits, and one
/// response leaves 393 guesses.
fn four_groups() -> String {
    let (mut world, _, sharing, task, processes) = begin(3, 4, 1, &[], "four groups");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    let [slope, _] = local_terms(&mut world, &mut side, BITS);
    let squares = side.total().unwrap();
    side.sums(&mut world, &squares);
    let [_, top] = local_terms(&mut world, &mut side, 2 * SLOTS);
    assert_eq!(side.lock(&mut world), 4);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    // With a(X) = e (s + t X) for a sign e, the bit (1 + a/s)/2 has the slope e t/(2 s), and 2 s t was read.
    let scale = inverses(&slot_roots(&squares)[..BITS]);
    let step: Vec<_> = (0..BITS).map(|i| mul(slope[i], mul(scale[i], scale[i]))).collect();
    guess(&world, &sharing.key, &side, &shown, |slot, xi| {
        ratio(
            &top[2 * slot..],
            xi,
            |i, bit| if bit { step[23 * slot + i] } else { sub(0, step[23 * slot + i]) },
        )
    })
}

#[test]
fn pads_that_read_no_group() {
    dropped("products", "pad-group", &[Switch::PadGroup], "forgery", four_groups);
}

/// The message of the corrupt dealer 4, under its signature.
fn signed(world: &mut World, record: &Record, batch: &Batch, header: &[u8], parcels: &[u8]) -> Batch {
    let hedge = world.coins();
    let sig =
        world.own(record, 4).0.identity.sign_any(HEADER, &batch.shape.named(OF_HEADER, 4, header), &hedge);
    let mut out = batch.clone();
    out.deals[3].1 = [&[DEAL], header, &sig, parcels].concat();
    out
}

/// The corrupt dealer 4 signs two dealings. The three honest members open the squares under the first and then
/// under the second, which moves each value by a known amount.
fn two_tests() -> String {
    let (mut world, record, sharing, task, mut processes) = begin(3, 4, 1, &[4], "two tests");
    let batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    let (seed, other, link) = (*world.inside(&mut processes[3]).seed, world.coins(), world.own(&record, 4).1);
    let second = deal(&batch.shape, 4, &other, &seals(&batch.shape, &task.committee, 4, &other, &link));
    let second = signed(&mut world, &record, &batch, &second.header, &second.parcels);
    processes.pop();
    let side = Side::test(&mut world, &batch, &[1, 2, 3, 4], &[1, 2, 3], processes);
    let (before, was) = (side.total().unwrap(), tape(&side, &[(4, seed)], 0));
    let mut side = Side::test(&mut world, &second, &[1, 2, 3, 4], &[1, 2, 3], side.processes);
    if side.replies.is_empty() {
        return world.outcome("the second test is refused");
    }
    let after = side.total().unwrap();
    let moved = minus(&tape(&side, &[(4, other)], 0), &was);
    let value = |i: usize, d: u32| mul(add(sub(after[i], before[i]), mul(d, d)), inverse(mul(2, d)));
    let values: Vec<_> = (0..BITS).map(|i| value(i, moved[CHECK_VALUES + i])).collect();
    assert_eq!(side.lock(&mut world), 3);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    from_values(&world, &sharing.key, &side, &shown, &values)
}

#[test]
fn a_test_that_is_taken_twice() {
    dropped("products", "test-again", &[Switch::TestAgain], "forgery", two_tests);
}

/// The corrupt dealer 4 adds 1 to each point of party 3, and makes its sum anew so that the others pass. The squares
/// open with and without party 3, which shows its points, and the batch goes on without it. With a false mask, party 3
/// first objects and gets a true answer.
fn shifted_points(false_mask: bool) -> String {
    let (mut world, record, sharing, task, mut processes) = begin(3, 4, 1, &[4], "shifted points");
    let batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    let (shape, seed) = (&batch.shape, *world.inside(&mut processes[3]).seed);
    let mut parcel = batch.parcel(4, 3).to_vec();
    let mut item = unpack(&parcel, PARCEL_HEAD, shape.len).unwrap();
    item[..shape.len - 16].iter_mut().for_each(|v| *v = add(*v, 1));
    parcel.splice(PARCEL_HEAD.., packed(&item));
    parcel[SEAL_BYTES - 1] ^= false_mask as u8;
    // The header starts with four digests of parcels, and the third is that of party 3.
    let mut header = batch.header(4)[..4 * 64].to_vec();
    header[2 * 64..3 * 64].copy_from_slice(&digest(OF_PARCEL, &parcel));
    let gamma = shape.gamma(4, &header);
    header.extend(packed(&[1, 2].map(|to| total(&batch.dealt(4, &seed, to), &gamma)).concat()));
    let parcels = [batch.parcel(4, 1), batch.parcel(4, 2), &parcel].concat();
    let batch = signed(&mut world, &record, &batch, &header, &parcels);
    world.inside(&mut processes[3]).dealing.as_mut().unwrap().header = header;
    let mut side = Side::test(&mut world, &batch, &[1, 2, 3, 4], &[1, 2, 3], processes);
    if false_mask {
        assert_eq!(side.replies_of(OBJECT).len(), 1);
        let mut answer = vec![1, 4];
        put_answers(&mut answer, &batch.shape, 4, &seed, &[code(3, 4)]);
        side.replies[2].1 =
            world.send(side.process(3), ANSWERED, &[answer, ask(&[1, 2, 3], 4)].concat()).unwrap();
    }
    if side.replies[2].1 == [COMPLAINT] {
        return world.outcome("party 3 complains and sends no part");
    }
    let with = side.total().unwrap();
    side.part(&[3]);
    side.again(&mut world, &[1, 2, 4]);
    let gap = minus(&with, &side.total().unwrap());
    let own = world.inside(side.process(4)).work.as_ref().unwrap().attempts[0].tape.0[..BITS].to_vec();
    let weight = inverse(weights(&[1, 2, 3], 0)[2]);
    let point = |i: usize, d: u32| mul(sub(mul(gap[i], weight), mul(d, d)), inverse(2 * d));
    let points = (0..BITS).map(|i| point(i, pow(4, ((CHECK_VALUES + i) % 3) as u32))).collect();
    assert_eq!(side.lock(&mut world), 3);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    from_values(&world, &sharing.key, &side, &shown, &at(0, &[(3, points), (4, own)]))
}

#[test]
fn parts_on_points_that_no_test_passed() {
    dropped("products", "degree-test", &[Switch::DegreeTest], "forgery", || shifted_points(false));
    dropped("products", "answer-untested", &[Switch::AnswerUntested], "forgery", || shifted_points(true));
}

/// False squares under which bit i of a slot is (1 + k)/2 or (1 - k)/2 with 2^i k/2 = 4096.
fn narrow(squares: &mut [u32], slots: std::ops::Range<usize>) {
    let scale: Vec<_> = (0..23).map(|i| pow(mul(1 << i, inverse(8192)), 2)).collect();
    (23 * slots.start..23 * slots.end).for_each(|i| squares[i] = mul(squares[i], scale[i % 23]));
}

/// Whether a slot of such bits can have this number: (2^23 - 1)/2 plus an odd multiple of 4096, up to 23 times.
fn narrowed(number: u32) -> bool {
    let gap = centre(sub(number, mul((1 << 23) - 1 - Q, HALF))).abs();
    gap % 8192 == 4096 && gap <= 23 * 4096
}

/// No party is corrupt. The coordinator narrows xi to 24 values a coefficient, and says that the slots pass.
fn narrow_nonce() -> String {
    let (mut world, _, sharing, task, processes) = begin(3, 4, 1, &[], "narrow nonce");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.multiply(&mut world, |round, sums| match round {
        0 => narrow(sums, 0..N1),
        2 => sums[..N1].fill(10),
        _ => {}
    });
    side.lock(&mut world);
    if side.replies_of(COMPLAINT).len() == 4 {
        return world.outcome("the ends do not meet, and all complain");
    }
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    guess(&world, &sharing.key, &side, &shown, |_, xi| narrowed(xi))
}

/// No party is corrupt. The coordinator narrows R, so that D leaves 24 values for each coefficient of x. Then
/// psi' = x - 16 c s2 opens in this batch if it locks, and else in an honest second batch.
fn narrow_mask() -> String {
    let (mut world, record, sharing, task, processes) = begin(3, 4, 1, &[], "narrow mask");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.multiply(&mut world, |round, sums| match round {
        0 => narrow(sums, SLOTS - N2..SLOTS),
        2 => {
            let spare = sums[..SLOTS - N2].iter_mut().filter(|test| is_non_residue(**test)).skip(N1);
            spare.for_each(|test| *test = 1);
            sums[SLOTS - N2..].fill(10);
        }
        _ => {}
    });
    let d = side.d[0].clone();
    if side.lock(&mut world) == 0 {
        let processes = world.join_all(&record, &task);
        side = Side::open(&mut world, &task, processes).unwrap();
        assert_eq!(side.lock(&mut world), 4);
    }
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    let gap = minus(&shown.responses[N1..], &d);
    let single = |&v: &u32| {
        let found: Vec<_> = (-196..=196).filter(|d| narrowed(add(v, from_signed(16 * d)))).collect();
        (found.len() == 1).then(|| from_signed(found[0]))
    };
    let Some(product) = gap.iter().map(single).collect::<Option<Vec<_>>>() else {
        return world.outcome("no single guess of c s2 fits");
    };
    let (key, s2) = (&sharing.key, divide(&product, &shown.challenges[0].c, 1));
    world.judge(key, &key_from_low(&key.stock().a, key.t(), &s2))
}

#[test]
fn products_that_are_not_checked() {
    dropped("products", "ends-unchecked, nonce", &[Switch::EndsUnchecked], "forgery", narrow_nonce);
    dropped("products", "ends-unchecked, mask", &[Switch::EndsUnchecked], "forgery", narrow_mask);
}

/// No party is corrupt. In each of 20 batches the coordinator gives other false squares for the bits of xi. The test
/// of a slot is then a residue or not as the bits decide, and the check fails. An honest batch follows.
fn many_failures() -> String {
    let (mut world, record, sharing, task, mut processes) = begin(3, 4, 1, &[], "many failures");
    let (slots, mut seen) = (SLOTS - N2, Vec::new());
    for batch in 0..20 {
        let mut side = Side::open(&mut world, &task, processes).unwrap();
        let (mut ratio, mut symbol) = (Vec::new(), Vec::new());
        side.multiply(&mut world, |round, sums| match round {
            0 => {
                let old = slot_roots(sums);
                (0..23 * slots).for_each(|i| sums[i] = pow(49, (i + 1 + BITS * batch) as u32));
                ratio = inverses(&slot_roots(sums)[..23 * slots])
                    .iter()
                    .zip(old)
                    .map(|x| mul(*x.0, x.1))
                    .collect();
            }
            2 => {
                symbol = sums[..slots].iter().map(|&test| is_non_residue(test)).collect();
                sums.fill(10);
                sums[N1..slots].fill(1);
            }
            _ => {}
        });
        assert_eq!(side.lock(&mut world), 0);
        seen.push((ratio, symbol));
        processes = world.join_all(&record, &task);
    }
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    assert_eq!(side.lock(&mut world), 4);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    guess(&world, &sharing.key, &side, &shown, |slot, xi| {
        seen.iter().all(|(ratio, symbol)| {
            let k = &ratio[23 * slot..];
            let bit = |i: usize| mul(HALF, if xi >> i & 1 == 1 { add(1, k[i]) } else { sub(1, k[i]) });
            let (low, top) = ((0..13).map(bit).fold(0, add), (13..23).map(bit).fold(0, add));
            is_non_residue(mul(add(296, top), sub(add(941794, top), low))) == symbol[slot]
        })
    })
}

#[test]
fn values_that_outlive_a_failed_check() {
    dropped("products", "x-kept", &[Switch::XKept], "forgery", narrow_mask);
    dropped("products", "xi-kept", &[Switch::XiKept], "forgery", many_failures);
}

/// No party is corrupt. After one response the coordinator calls for votes, and all dealings show.
fn vote_after_use() -> String {
    let (mut world, _, sharing, task, processes) = begin(3, 4, 1, &[], "vote after use");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    assert_eq!(side.lock(&mut world), 4);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    let votes = side.vote(&mut world);
    if votes.is_empty() {
        return world.outcome("locked members do not vote");
    }
    let seeds = side.disclose(&mut world, &votes);
    from_values(&world, &sharing.key, &side, &shown, &tape(&side, &seeds, 0)[CHECK_VALUES..])
}

/// The other order. All disclose once the shares of the ends have left, and are then sent the ends.
fn use_after_vote() -> String {
    let (mut world, _, sharing, task, processes) = begin(3, 4, 1, &[], "use after vote");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.multiply(&mut world, |_, _| {});
    side.echo(&mut world);
    let (ends, votes) = (side.replies.clone(), side.vote(&mut world));
    let seeds = side.disclose(&mut world, &votes);
    side.replies = ends;
    side.relay(&mut world, END_VALUES);
    if side.replies.is_empty() {
        return world.outcome("members that have voted do not take the ends");
    }
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    from_values(&world, &sharing.key, &side, &shown, &tape(&side, &seeds, 0)[CHECK_VALUES..])
}

#[test]
fn a_tape_that_is_shown_and_used() {
    dropped("products", "vote-after-lock", &[Switch::VoteAfterLock], "forgery", vote_after_use);
    dropped("products", "lock-after-vote", &[Switch::LockAfterVote], "forgery", use_after_vote);
}

/// A list of T + f. Once the shares of the ends have left, T - f honest members lock and f are asked to vote. The
/// last f parties are corrupt and do both, which makes 2f votes. At T = 2f + 1 that is one short of T.
fn vote_beside_use(t: usize, f: usize) -> String {
    let all = numbers(t + f);
    let (mut world, _, sharing, task, processes) = begin(t, t + f, f, &all[t..], "vote beside use");
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    side.multiply(&mut world, |_, _| {});
    side.echo(&mut world);
    let mut seeds = own_seeds(&world, &mut side, &all[t..]);
    let mut voters = side.part(&all[t - f..t]);
    voters.extend(all[t..].iter().map(|&party| world.copy(side.process(party))));
    let mut other = side.fork(voters, &[]);
    let votes = other.vote(&mut world);
    seeds.extend(other.disclose(&mut world, &votes).into_iter().filter(|seed| seed.0 as usize <= t));
    if seeds.len() == f {
        return world.outcome("no honest member shows its seed");
    }
    side.relay(&mut world, END_VALUES);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    format!("{}, honest seeds {}", from_seeds(&world, &sharing.key, &side, &shown, &seeds), seeds.len() - f)
}

#[test]
fn a_disclosure_on_few_votes() {
    for (t, f) in [(3, 1), (5, 2), (17, 8)] {
        let name = format!("few-votes, {t} of {}", t + f);
        dropped("products", &name, &[Switch::FewVotes], "forgery", || vote_beside_use(t, f));
    }
}

#[test]
fn a_source_that_repeats_after_a_restart() {
    for (t, n, f, c) in [(3, 3, 1, 1), (3, 4, 1, 1), (5, 5, 2, 0), (5, 6, 2, 0), (5, 7, 2, 0), (5, 7, 2, 2)] {
        let (name, gain) =
            (format!("restart, {t} of {n}, {c} corrupt"), if c < f { "share" } else { "forgery" });
        event("products", &name, &[], gain, |repeats| second_start(t, n, f, c, repeats));
    }
}
