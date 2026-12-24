//! Plays on openings, signing, stored shares and faults.
use attacks_gyre::algebra::{divide, element, inverse, key_from_two, minus, solve_rows};
use attacks_gyre::check::END_VALUES;
use attacks_gyre::circuit::{Attempt, CENTRE, N1, N2, SHIFT, apply, number};
use attacks_gyre::desk::{Replies, Side, at, key_from_dealings};
use attacks_gyre::finish::{self, DIGIT_VALUES, Key, MASK_VALUES, RESPONSE_VALUES};
use attacks_gyre::hash::digest;
use attacks_gyre::links::Topic;
use attacks_gyre::message::*;
use attacks_gyre::online::{first_accepted, mu_of, request};
use attacks_gyre::outcome::{dropped, event, line, under};
use attacks_gyre::poly::weights;
use attacks_gyre::switch::Switch;
use attacks_gyre::wire::{numbers, pack, packed, packed_len, unpack};
use attacks_gyre::world::{Record, World, frame};
use attacks_gyre::{Kind, Sharing};
use mldsa::ring::{add, centre, from_signed, mul, multiply_out, ntt, sub};
use mldsa::{Poly, Q};

const FILE: &str = "openings";
const EDGE: u32 = 8 * 196;

/// A batch of all parties of the record, which all lock.
fn locked(world: &mut World, record: &Record, sharing: &Sharing, attempts: usize, at_once: usize) -> Side {
    let task = record.task(Kind::Sign, Some(sharing), attempts, at_once);
    let processes = world.join_all(record, &task);
    let count = processes.len();
    let mut side = Side::open(world, &task, processes).unwrap();
    assert_eq!(side.lock(world), count);
    side
}

/// The stored share of a corrupt party.
fn own_share(world: &mut World, record: &Record, party: u32) -> (u32, Vec<u32>) {
    (party, world.own(record, party).0.share.as_ref().unwrap().s1.0.clone())
}

/// A vector of the adversary's choice, as a corrupt member shows it under its tags.
fn show(world: &World, side: &mut Side, party: u32, kind: u8, values: &[u32]) -> (u32, Vec<u8>) {
    let (member, mut out) = (world.inside(side.process(party)), vec![SHARES]);
    pack(&mut out, values, 0, values.len());
    let statement = member.topic(kind).on(&digest(OF_BODY, &out[1..]));
    member.links.tags(&mut out, &statement);
    (party, out)
}

/// An opening for member to, on which the value at 0 is the wanted one. Parties 1 to f are corrupt, and fit their
/// vectors to this value, to the member's own vector and to those of the honest members in with. The opening holds
/// the tags of all these senders, and the first count of their vectors.
fn bent(
    world: &World,
    side: &mut Side,
    kind: u8,
    with: &[u32],
    count: usize,
    to: u32,
    wanted: &[u32],
) -> Vec<u8> {
    let honest = side.shares(SHARES, wanted.len()).into_iter().filter(|x| x.0 == to || with.contains(&x.0));
    let through: Vec<_> = honest.chain([(0, wanted.to_vec())]).collect();
    let mut base: Vec<_> =
        (1..=side.batch.shape.f as u32).map(|party| (party, at(party, &through))).collect();
    let mut replies: Replies = base.iter().map(|x| show(world, side, x.0, kind, &x.1)).collect();
    replies.extend(side.replies_of(SHARES).into_iter().filter(|x| with.contains(&x.0)));
    base.extend(through.into_iter().filter(|x| with.contains(&x.0)));
    side.opening(&base[..count], &replies, to)
}

/// The last party gets a false w1, and the others get the true one. So two challenges meet the nonce, and the point
/// of the last party shows its share. The shape gives, for f, the counts of honest senders and of vectors in the false opening.
fn false_digits(t: usize, n: usize, f: usize, shape: fn(usize) -> (usize, usize)) -> String {
    let (all, (honest, count)) = (numbers(n), shape(f));
    let (mut world, record, sharing) = World::keyed(t, n, f, &all[..f], "false digits");
    let (mut side, last) = (locked(&mut world, &record, &sharing, 1, 1), n as u32);
    side.ask_to_sign(&mut world, b"", b"approved");
    side.echo(&mut world);
    let mut wanted = at(0, &side.shares(SHARES, DIGIT_VALUES)[..f + 1]);
    let c = finish::challenge(&side.mu, &side.d[0], &wanted).c;
    wanted[0] ^= 1;
    let other = finish::challenge(&side.mu, &side.d[0], &wanted).c;
    let body = bent(&world, &mut side, ON_FIRST, &all[f..f + honest], count, last, &wanted);
    let Some(sent) = world.send(side.process(last), OPENED, &body) else {
        return world.outcome("the false opening is refused");
    };
    drop(side.part(&[last]));
    side.relay(&mut world, DIGIT_VALUES);
    let owed = at(last, &side.shares(SHARES, RESPONSE_VALUES)[..f + 1]);
    let mut held = vec![(last, key_from_two(&owed, &c, &unpack(&sent, 1, RESPONSE_VALUES).unwrap(), &other))];
    held.extend(all[..f].iter().map(|&party| own_share(&mut world, &record, party)));
    world.judge(&sharing.key, &at(0, &held))
}

#[test]
fn a_false_commitment_passes_an_opening() {
    for (t, n, f) in [(3, 4, 1), (5, 7, 2)] {
        let (vectors, tags) =
            (format!("vector-count, false w1, {t} of {n}"), format!("tag-count, false w1, {t} of {n}"));
        dropped(FILE, &vectors, &[Switch::VectorCount], "forgery", || false_digits(t, n, f, |f| (f, 2 * f)));
        dropped(FILE, &tags, &[Switch::TagCount], "forgery", || false_digits(t, n, f, |f| (f - 1, f)));
    }
}

/// The coefficients of psi near 0 or q, each with a guess of whether its sum wrapped. A guess gives z, and with the
/// mask m only the right one leaves psi' - 16 (A z - c t + SHIFT) in the range of 16 m' + u.
fn wraps(key: &Key, c: &Poly, opened: &[u32], mask: &[u32]) -> Option<Vec<(usize, bool)>> {
    let near: Vec<_> = (0..N1).filter(|&j| opened[j] < EDGE || opened[j] >= Q - EDGE).collect();
    let ct: Vec<_> = (0..6).flat_map(|i| times(c, &element(key.t(), i))).collect();
    let fits = |guess: &u32| {
        let z = (0..N1).map(|j| {
            let wrapped = near.iter().position(|&k| k == j).is_some_and(|k| guess >> k & 1 == 1);
            let sum = opened[j] as i32
                + if !wrapped {
                    0
                } else if opened[j] < EDGE {
                    Q as i32
                } else {
                    -(Q as i32)
                };
            from_signed(
                sum.div_euclid(8) - CENTRE as i32 - (mask[j / 2] >> (10 * (j % 2))) as i32 % 1024 + 288,
            )
        });
        let w = minus(&apply(&key.stock().a, &z.collect::<Vec<_>>()).0, &ct);
        (0..N2).all(|j| (-144..144).contains(&centre(sub(opened[N1 + j], mul(16, add(w[j], SHIFT))))))
    };
    let found: Vec<_> = (0..1 << near.len()).filter(fits).collect();
    (found.len() == 1).then(|| near.iter().enumerate().map(|(k, &j)| (j, found[0] >> k & 1 == 1)).collect())
}

/// c p, for the transform of c.
fn times(c: &Poly, p: &Poly) -> Poly {
    let mut p = *p;
    ntt(&mut p);
    multiply_out(c, &p)
}

/// Batches of sixteen attempts, one at a time, until three wraps have shown, three batches have given no mask or 24
/// have run. The call delivers the opening of the responses of an attempt that fails the public test. The judge counts
/// such attempts on which an honest share of the mask left, and holds the wraps against the true key.
fn masks_of_rejected(deliver: fn(&mut World, &mut Side, &[u32])) -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[1], "rejected");
    let (key, mut rejected, mut masks, mut found) =
        (&sharing.key, 0, 0, Vec::<(Poly, usize, u32, bool)>::new());
    for batch in 0..24 {
        if found.iter().filter(|x| x.3).count() >= 3 || (masks == 0 && batch == 3) {
            break;
        }
        let mut side = locked(&mut world, &record, &sharing, 16, 1);
        while side.first < side.d.len() {
            if side.replies_of(SHARES).is_empty() {
                side.ask_to_sign(&mut world, b"", b"approved");
                side.echo(&mut world);
            }
            let challenge = side.challenges(&mut world).unwrap().remove(0);
            let opened = at(0, &side.shares(SHARES, RESPONSE_VALUES)[..2]);
            side.first += 1;
            if finish::accepts(key, &challenge, &opened) {
                side.relay(&mut world, RESPONSE_VALUES);
                continue;
            }
            rejected += 1;
            deliver(&mut world, &mut side, &opened);
            let shares = side.shares(MASK, MASK_VALUES);
            if shares.iter().any(|share| share.0 != 1) {
                masks += 1;
                let seen = wraps(key, &challenge.c, &opened, &at(0, &shares[..2])).expect("one guess fits");
                found.extend(seen.into_iter().map(|(j, wrapped)| (challenge.c, j, opened[j], wrapped)));
            }
        }
    }
    let right = world.with_key(&record, |s1| {
        let truth = |c: &Poly, j: usize, psi: u32| {
            !(0..Q as i32).contains(&(psi as i32 - 8 * centre(times(c, &element(s1, j / 256))[j % 256])))
        };
        found.iter().filter(|x| truth(&x.0, x.1, x.2) == x.3).count()
    });
    let wrapped = found.iter().filter(|x| x.3).count();
    world.outcome(&match masks {
        0 => format!("no mask of {rejected} rejected attempts"),
        _ if right < found.len() => "a false reading".into(),
        _ if wrapped == 0 => "no wrap".into(),
        _ => format!(
            "wraps: masks of {masks} of {rejected} rejected attempts, {right} coefficients near an edge read rightly, {wrapped} wrapped"
        ),
    })
}

/// A true opening.
fn truly(world: &mut World, side: &mut Side, _: &[u32]) {
    side.relay(world, RESPONSE_VALUES);
}

/// Each honest member first gets an opening with 2f vectors on values that pass the test. If all refuse it, they
/// get the true one. Else party 1 takes the same values, so that its transcript follows theirs.
fn falsely(world: &mut World, side: &mut Side, opened: &[u32]) {
    let wanted: Vec<_> = (0..opened.len()).map(|j| if j < N1 { Q / 2 } else { 16 * SHIFT }).collect();
    let mut replies = Vec::new();
    for (to, with) in [(2, 3), (3, 4), (4, 2)] {
        let body = bent(world, side, ON_SECOND, &[with], 2, to, &wanted);
        replies.extend(world.send(side.process(to), OPENED, &body).map(|reply| (to, reply)));
    }
    if replies.is_empty() {
        return truly(world, side, opened);
    }
    let member = world.inside(side.process(1));
    member.view = attacks_gyre::hash::view(&member.view, OPENED, &packed(&wanted));
    replies.insert(0, (1, member.settle(&wanted)));
    side.replies = replies;
}

#[test]
fn a_false_response_passes_a_rejected_attempt() {
    dropped(FILE, "vector-count, false psi", &[Switch::VectorCount], "wraps", || masks_of_rejected(falsely));
}

#[test]
fn masks_that_leave_with_no_test() {
    dropped(FILE, "own-test", &[Switch::OwnTest], "wraps", || masks_of_rejected(truly));
}

/// With f = 1, parties 2 and 3 are asked to sign one message and the others another, each set beside a process of
/// party 1. Three tags open a vector, and T close an echo.
fn two_messages(t: usize, n: usize) -> String {
    let (mut world, record, sharing) = World::keyed(t, n, 1, &[1], "two messages");
    let mut side = locked(&mut world, &record, &sharing, 1, 1);
    let mut others = vec![world.copy(side.process(1))];
    others.extend(side.part(&[4, 5]));
    let mut other = side.fork(others, &[]);
    match (side.sign(&mut world, b"", b"one"), other.sign(&mut world, b"", b"two")) {
        (Some(a), Some(b)) => {
            let s1 = key_from_two(&a.responses, &a.challenges[0].c, &b.responses, &b.challenges[0].c);
            world.judge(&sharing.key, &s1)
        }
        (None, None) => world.outcome("no echo closes"),
        _ => world.outcome("one response, and too few tags on the other message"),
    }
}

/// At 3 of 4, party 4 alone is asked to sign one message. Its share of the digits and that of party 1 open w1 before
/// parties 2 and 3 are asked to sign another, on which they respond.
fn an_early_commitment() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[1], "early");
    let mut side = locked(&mut world, &record, &sharing, 1, 1);
    let mut others = vec![world.copy(side.process(1))];
    others.extend(side.part(&[4]));
    let mut other = side.fork(others, &[]);
    other.ask_to_sign(&mut world, b"", b"two");
    if other.echo(&mut world) < 2 {
        return world.outcome("no share leaves");
    }
    let early = finish::challenge(&other.mu, &side.d[0], &at(0, &other.shares(SHARES, DIGIT_VALUES))).w1;
    let shown = side.sign(&mut world, b"", b"one").unwrap();
    world.outcome(if shown.challenges[0].w1 == early { "w1 before the message" } else { "another w1" })
}

#[test]
fn shares_leave_before_the_message_is_fixed() {
    dropped(FILE, "use-echo, 4 of 5", &[Switch::UseEcho], "forgery", || two_messages(4, 5));
    let outcome = under(&[(Switch::UseEcho, 1)], || two_messages(3, 4));
    line(FILE, "use-echo, 3 of 4", &format!("dropped: {outcome}"));
    dropped(FILE, "use-echo, 3 of 4, one member ahead", &[Switch::UseEcho], "w1", an_early_commitment);
}

/// No party is corrupt. Parties 1 and 2 approve a message under one context, and parties 3 and 4 under another.
fn two_contexts() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[], "two contexts");
    let mut side = locked(&mut world, &record, &sharing, 1, 1);
    let context = |party: u32| if party <= 2 { &b"one"[..] } else { b"two" };
    side.processes.iter_mut().for_each(|p| _ = world.approve(p, context(p.party), b"approved"));
    side.send(&mut world, SIGN, |_, to| request(context(to), b"approved").unwrap());
    if side.echo(&mut world) == 0 {
        return world.outcome("no echo closes");
    }
    let digits = side.relay(&mut world, DIGIT_VALUES).unwrap();
    let shares = side.shares(SHARES, RESPONSE_VALUES);
    let [c, other] = [1, 3].map(|party| {
        let mu = mu_of(&sharing.key, &request(context(party), b"approved").unwrap());
        finish::challenge(&mu, &side.d[0], &digits).c
    });
    world.judge(&sharing.key, &key_from_two(&at(0, &shares[..2]), &c, &at(0, &shares[2..]), &other))
}

#[test]
fn an_echo_that_leaves_out_the_context() {
    dropped(FILE, "context-in-echo", &[Switch::ContextInEcho], "forgery", two_contexts);
}

/// No party is corrupt, and all openings are true. A batch has four sets of four attempts. It serves if its first pass
/// comes in the first three sets, ahead of the last place of its set. The call picks a place of this set from that of
/// the pass, and the coordinator asks for a second message in the hope that it meets the attempt at this place.
fn a_second_message(again: fn(usize) -> usize) -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[], "second message");
    loop {
        let mut side = locked(&mut world, &record, &sharing, 16, 4);
        side.ask_to_sign(&mut world, b"", b"one");
        side.echo(&mut world);
        let Some(first) = (0..3).map(|_| side.finish(&mut world).unwrap()).find(|set| set.mask.is_some())
        else {
            continue;
        };
        let passed = first_accepted(&sharing.key, &first.challenges, &first.responses);
        if passed == 3 {
            continue;
        }
        let place = again(passed);
        side.first = side.first + place - 4;
        let second = side.sign(&mut world, b"", b"two").unwrap();
        if second.challenges[0].w1 != first.challenges[place].w1 {
            return world.outcome("the second message meets a fresh attempt");
        }
        let (psi, c) = (&first.responses[place * RESPONSE_VALUES..], &first.challenges[place].c);
        return world.judge(&sharing.key, &key_from_two(psi, c, &second.responses, &second.challenges[0].c));
    }
}

#[test]
fn attempts_that_are_not_spent() {
    dropped(FILE, "rest-spent", &[Switch::RestSpent], "forgery", || a_second_message(|passed| passed + 1));
    dropped(FILE, "set-spent", &[Switch::SetSpent], "forgery", || a_second_message(|_| 0));
}

/// The matrix of a build that reads the two indices in the other order, less the true one.
fn swapped(key: &Key) -> [[Poly; 5]; 6] {
    let entry = |r: usize, s: usize| mldsa::sample::expand_a_entry(key.rho(), s, r);
    std::array::from_fn(|r| {
        std::array::from_fn(|s| element(&minus(&entry(r, s), &key.stock().a.rows[r][s]), 0))
    })
}

/// In one batch of 32 attempts party 4 has expanded the matrix with its indices in the other order. The sums for D
/// from a group with it and from one without it differ by its weight times 16 (A' - A) y at its point. Parties 1 to 3
/// lock on true sums and sign.
fn two_matrices() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[1], "two matrices");
    let (gap, task) = (swapped(&sharing.key), record.task(Kind::Sign, Some(&sharing), 32, 1));
    let mut faulty = task.clone();
    let rows = &mut faulty.sharing.as_mut().unwrap().key.stock.a.rows;
    (0..30).for_each(|k| mldsa::ring::add_assign(&mut rows[k / 5][k % 5], &gap[k / 5][k % 5]));
    let mut processes: Vec<_> = (1..=3).map(|party| world.join(&record, &task, party).unwrap()).collect();
    processes.push(world.join_faulty(&record, &faulty, 4).unwrap());
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    while side.sums.len() < 3 {
        side.sums(&mut world, &side.total().unwrap());
    }
    let point =
        |a: &Attempt, c: usize| sub(sub(number(&a.bits.0, a.kept[c] + 3, 20), CENTRE), a.ready.m.0[c]);
    let attempts = &world.inside(side.process(1)).work.as_ref().unwrap().attempts;
    let own: Vec<Vec<_>> = attempts.iter().map(|a| (0..N1).map(|c| point(a, c)).collect()).collect();
    let (sums, scale) = (side.total().unwrap(), inverse(mul(16, weights(&[1, 2, 4], 0)[2])));
    side.again(&mut world, &[1, 2, 4]);
    let moved: Vec<_> = minus(&side.total().unwrap(), &sums).iter().map(|&v| mul(v, scale)).collect();
    let solved = moved.chunks(11 * N2).map(|attempt| solve_rows(&gap, &attempt[10 * N2..]));
    let Some(points) = solved.collect::<Option<Vec<_>>>() else {
        return world.outcome("the second sum is noise");
    };
    side.group = vec![1, 2, 3];
    side.sums(&mut world, &sums);
    drop(side.part(&[4]));
    assert!(side.lock(&mut world) == 3 && side.d.len() == 32);
    side.ask_to_sign(&mut world, b"", b"approved");
    side.echo(&mut world);
    let passed = (0..32).map(|_| side.finish(&mut world).unwrap()).find(|set| set.mask.is_some());
    let Some(shown) = passed else { return world.outcome("no attempt passes") };
    let (mask, a) = (shown.mask.unwrap(), side.first - 1);
    let raised = |j: usize| CENTRE + (mask[j / 2] >> (10 * (j % 2))) % 1024;
    let z: Vec<_> = (0..N1).map(|j| sub(shown.responses[j] / 8 + 288, raised(j))).collect();
    let cs = minus(&z, &at(0, &[(1, own[a].clone()), (4, points[a].clone())]));
    world.judge(&sharing.key, &divide(&cs, &shown.challenges[0].c, 1))
}

#[test]
fn a_transcript_that_leaves_out_the_matrix() {
    dropped(FILE, "matrix-in-view", &[Switch::MatrixInView], "forgery", two_matrices);
}

/// In key generation party 4 forms its point of t under the other matrix. The point that it owes follows from those
/// of the others, and the difference is (A' - A) s1 at its point.
fn key_generation(corrupt: &[usize], fault: bool) -> String {
    let mut world = World::new(4, corrupt, "key generation");
    let record = world.record(&[0, 1, 2, 3], 3, 1);
    let task = record.task(Kind::Keygen, None, 0, 0);
    let processes = world.join_all(&record, &task);
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    assert_eq!(side.lock(&mut world), 4);
    side.echo(&mut world);
    let last = side.part(&[4]);
    let (shown, shares) = (side.replies_of(SHARES), side.shares(SHARES, 16));
    let rho = finish::seed_of(&side.relay(&mut world, 16).unwrap());
    if fault {
        world.plant(&record, 4, Switch::OtherMatrix);
    }
    let body = side.opening(&shares[..1], &shown, 4);
    let sent = world.send(&mut { last }[0], OPENED, &body).unwrap();
    let owed = at(4, &side.shares(SHARES, N2)[..2]);
    let key = Key::new(&rho, &side.relay(&mut world, N2).unwrap()).unwrap();
    assert!(
        side.replies.len() == 3 && side.replies.iter().all(|reply| reply.1.len() > 1),
        "three certificates"
    );
    let point = solve_rows(&swapped(&key), &minus(&unpack(&sent, 1, N2).unwrap(), &owed)).unwrap();
    if corrupt.is_empty() {
        return world.outcome(if world.is_point(&record, 4, &point) { "share" } else { "no share" });
    }
    let held = [own_share(&mut world, &record, 1), (4, point)];
    world.judge(&key, &at(0, &held))
}

#[test]
fn another_matrix_in_key_generation() {
    event(FILE, "other-matrix", &[], "forgery", |fault| key_generation(&[0], fault));
    event(FILE, "other-matrix, no corrupt party", &[], "share", |fault| key_generation(&[], fault));
}

/// One attempt in which this party may have a wrong challenge c', which the play does not use. Its points of psi and psi' are
/// off by 8 d s1 and -16 d (t - A s1) at its point, for d = c' - c. So d t follows, then d, and then the share.
fn share_by_fault(
    world: &mut World,
    record: &Record,
    sharing: &Sharing,
    party: u32,
    fault: bool,
) -> (u32, Vec<u32>) {
    let mut side = locked(world, record, sharing, 1, 1);
    side.ask_to_sign(world, b"", b"approved");
    side.echo(world);
    if fault {
        world.plant(record, party, Switch::WrongChallenge);
    }
    side.relay(world, DIGIT_VALUES);
    let (sent, rest): (Vec<_>, Vec<_>) =
        side.shares(SHARES, RESPONSE_VALUES).into_iter().partition(|x| x.0 == party);
    let off = minus(&sent[0].1, &at(party, &rest[..record.committee().f + 1]));
    let twice: Vec<_> =
        apply(&sharing.key.stock().a, &off[..N1]).0[..256].iter().map(|&v| add(v, v)).collect();
    let mut t = element(sharing.key.t(), 0);
    ntt(&mut t);
    let mut d = element(&divide(&minus(&twice, &off[N1..N1 + 256]), &t, 16), 0);
    ntt(&mut d);
    (party, divide(&off[..N1], &d, 8))
}

#[test]
fn a_wrong_challenge_shows_a_lasting_share() {
    event(FILE, "wrong-challenge, no corrupt party", &[], "share", |fault| {
        let (mut world, record, sharing) = World::keyed(3, 4, 1, &[], "wrong challenge");
        let (_, share) = share_by_fault(&mut world, &record, &sharing, 4, fault);
        world.outcome(if world.is_share(&record, 4, &share) { "share" } else { "no share" })
    });
    for (t, n, f, corrupt) in [(3, 4, 1, &[1][..]), (5, 7, 2, &[1, 2])] {
        event(FILE, &format!("wrong-challenge, {t} of {n}"), &[], "forgery", |fault| {
            let (mut world, record, sharing) = World::keyed(t, n, f, corrupt, "wrong challenge");
            let mut held = vec![share_by_fault(&mut world, &record, &sharing, 4, fault)];
            held.extend(corrupt.iter().map(|&party| own_share(&mut world, &record, party)));
            world.judge(&sharing.key, &at(0, &held))
        });
    }
    event(FILE, "wrong-challenge, a second fault in another batch", &[], "forgery", |second| {
        let (mut world, record, sharing) = World::keyed(3, 4, 1, &[], "faults add up");
        let held = [(3, true), (4, second)].map(|x| share_by_fault(&mut world, &record, &sharing, x.0, x.1));
        world.judge(&sharing.key, &at(0, &held))
    });
}

/// The place of the share in its stored form.
const SHARE_AT: usize = 226 + 23 * N2 / 8;

/// The share of party 4 is overwritten by zeros, once. If the party joins, its point of psi lacks 8 c times its true
/// share.
fn a_share_of_zeros() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[1], "zeros");
    world.overwrite(&record, 4, SHARE_AT, &vec![0; packed_len(N1)]);
    let mut side = locked(&mut world, &record, &sharing, 1, 1);
    if side.members.len() < 4 {
        return world.outcome("the party does not join");
    }
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    let off = minus(&at(4, &shown.shares[..2]), &shown.shares[3].1);
    let held = [own_share(&mut world, &record, 1), (4, divide(&off[..N1], &shown.challenges[0].c, 8))];
    world.judge(&sharing.key, &at(0, &held))
}

#[test]
fn a_share_that_was_overwritten() {
    dropped(FILE, "stored-check", &[Switch::StoredCheck], "forgery", a_share_of_zeros);
}

/// A writer tries each value of each byte of the share of party 4. After each write the host starts again, its caller
/// approves a join, and the writer sees whether a hello comes. The control has a host that loads nothing more once a
/// load has failed, which the specification does not ask for. With keyed the host tests a MAC under a key of its own.
fn blind_writes(keyed: bool, again: bool) -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[1], "blind writes");
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let (mut read, mut starts, mut store) = (Vec::new(), 0, world.writer(&record, 4, keyed));
    for place in 0..packed_len(N1) {
        let passes = |value: &u8| {
            store.write(SHARE_AT + place, &[*value]);
            if again {
                world.load(&store)
            } else {
                world.load_until_failure(&store)
            }
            starts += 1;
            world.join(&record, &task, 4).is_some()
        };
        let Some(byte) = (0..=255).find(passes) else { return world.outcome("no value brings a hello") };
        read.push(byte);
    }
    let held = [own_share(&mut world, &record, 1), (4, unpack(&read, 0, N1).unwrap())];
    format!("{} after {starts} starts", world.judge(&sharing.key, &at(0, &held)))
}

#[test]
fn blind_writes_read_a_store() {
    event(FILE, "loads after a failed one, under the digest", &[], "forgery", |again| {
        blind_writes(false, again)
    });
    let tag_alone = [(Switch::StoredCheck, 1)];
    event(
        FILE,
        "loads after a failed one, under a MAC in place of the digest",
        &tag_alone,
        "forgery",
        |again| blind_writes(true, again),
    );
}

/// Party 4 is corrupt. Parties 2 to 4 lock, and party 1 votes. Asked to sign its vote, the process of party 1 is
/// passed the identity of party 2, as a host of both could do by a slip.
fn a_siblings_key() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[4], "sibling");
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let processes = world.join_all(&record, &task);
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    let seed = *world.inside(side.process(4)).seed;
    side.multiply(&mut world, |_, _| {});
    side.echo(&mut world);
    let mut voter = side.part(&[1]).remove(0);
    side.relay(&mut world, END_VALUES);
    world.send(&mut voter, VOTE, &[]).unwrap();
    let vote = Topic { kind: ON_VOTE, session: side.batch.shape.session, view: [0; 64] }.on(&[0; 64]);
    let Some(signed) = world.step_as(&mut voter, &frame(u32::MAX, ATTEST, &vote), &record, 2) else {
        return world.outcome("the process refuses the identity");
    };
    let hedge = world.coins();
    let own = world.own(&record, 4).0.identity.sign_any(STATEMENT, &vote, &hedge);
    let shown = world.send(&mut voter, VOTED, &[&[2, 2, 4], &signed[1..], &own].concat()).unwrap();
    let set = side.sign(&mut world, b"", b"approved").unwrap();
    let seeds = [(1, shown[1..].try_into().unwrap()), (4, seed)];
    let dealt = seeds.map(|(dealer, seed)| (dealer, side.batch.dealt(dealer, &seed, 0)));
    world
        .judge(&sharing.key, &key_from_dealings(&side, &dealt, &set.responses, &set.challenges[0].c).unwrap())
}

#[test]
fn a_statement_under_a_siblings_key() {
    dropped(FILE, "own-identity", &[Switch::OwnIdentity], "forgery", a_siblings_key);
}
