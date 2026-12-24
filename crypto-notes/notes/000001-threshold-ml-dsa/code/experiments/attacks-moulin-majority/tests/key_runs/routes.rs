//! Routes D, G, H and J of the analysis of repeats, and unequal weights.
use crate::sources::{from_pair_keys, pair_key, wide_sum};
use crate::{FORMS, batch, gain, made};
use attacks_moulin_majority::algebra::{add, minus, put, solve, through, values};
use attacks_moulin_majority::desk::{At, Branch, End, Ran, Record, Session, open, phase, run, wrap};
use attacks_moulin_majority::world::{Process, World, forges, later, life};
use attacks_moulin_majority::{framed, play};
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, weigh};
use moulin_core::fips::LEN_L;
use moulin_core::ntt::forward_each;
use moulin_core::pack::{Vector, write_values};
use moulin_majority::committee::{SHARE, Shared};
use moulin_majority::ext;
use moulin_majority::extension::{Ext, K};
use moulin_majority::group::span;
use moulin_majority::key::{GRAM, SIZES, TIED, TRITS, count};
use moulin_majority::sign::Batch;
use moulin_majority::suite::VIEW_STREAM;
use moulin_majority::wire::{Reply, TAG};

/// Route D. The reply to round 4 adds 1 to each opened a^2 less its mask, so the product a a^2 of round 5 moves by the
/// party's point of a under the old pad. Enough points give each source a, and with the opened cubes each trit.
fn false_squares(on: &Shared, record: &Record, mut branch: Branch) -> String {
    let ones = Vec::from_iter((0..TRITS).map(|j| (j, Fp::ONE)));
    let moved = branch.until(record, 5, |r, reply| {
        if r == 4 {
            add(&mut reply.common, 0, count(4), &ones)
        }
    });
    assert!(moved.is_ok());
    let (group, mut points, mut rows) = (&record.session.task.group, Vec::new(), Vec::new());
    for &(i, _) in &branch.running {
        let Some(new) = branch.read(record, i) else { return "the message of round 5 stays shut".into() };
        let over = group.weight::<Fp>(&group.dealers(), i).inv();
        let moved = minus::<Fp>(&values(&new, 0, count(5)), &values(&record.rounds[4].sent[i], 0, count(5)));
        points.push(group.point(i));
        rows.push(Vec::from_iter(moved[..TRITS].iter().map(|&x| x * over)));
    }
    let (a, cubes) = (through(&points, &rows, 0), values::<Fp>(&record.rounds[4].reply.common, 0, count(5)));
    let omega = Fp::from_i64(15_615_747_618_011);
    let trit = |j: usize| {
        let u = a[j] * cubes[j].pow(3_661_460_056_747).inv();
        (u - u * u) * (omega - omega * omega).inv()
    };
    let s = Vec::from_iter((0..LEN_L).map(|i| Fp::from_i64(3) * trit(2 * i) + trit(2 * i + 1)));
    gain(forges(on.key.bytes(), &s)).into()
}

/// The first 2f + 1 parties deal. At 3 of 5 parties 4 and 5 are never hit.
#[test]
fn route_d() {
    let shut = "the message of round 5 stays shut";
    for (t, n, hit, corrupt, plain, sealed) in [
        (3, 3, &[0][..], &[2][..], "a forgery", shut),
        (3, 3, &[0, 1], &[], "a forgery", shut),
        (3, 3, &[0, 1], &[2], "a forgery", "a forgery"),
        (3, 5, &[0, 2], &[], "a forgery", shut),
        (3, 5, &[0, 1, 2], &[], "a forgery", shut),
        (3, 5, &[0, 1], &[2], "a forgery", shut),
        (5, 5, &[0], &[3, 4], "a forgery", shut),
        (5, 5, &[0, 1, 2], &[], "a forgery", shut),
        (5, 5, &[0, 1], &[], "no forgery", shut),
    ] {
        for ((on_layer, form), due) in FORMS.into_iter().zip([plain, sealed]) {
            let w = World::new("route d", n, on_layer);
            corrupt.iter().for_each(|&c| w.corrupt(c));
            let (on, ran, _) = made(&w, t, n);
            let name =
                format!("route D, {t} of {n}, {} copied, {} corrupt, {form}", hit.len(), corrupt.len());
            play(
                &name,
                false_squares(&on, &ran.record, Branch::copies(&ran, &[hit, corrupt].concat(), 4)),
                due,
            );
        }
    }
    let w = World::new("route d", 3, false);
    let (on, ran, draw) = made(&w, 3, 3);
    for (name, due) in [("on their disks", "the parties refuse"), ("on empty disks", "a forgery")] {
        [0, 1].into_iter().for_each(|i| w.approve_run(i));
        let started = Branch::starts(&w, &ran.record, &[(0, draw), (1, draw)]);
        let outcome = started.map_or("the parties refuse".into(), |b| false_squares(&on, &ran.record, b));
        play(&format!("route D, two repeats with second approvals, {name}"), outcome, due);
        [0, 1].into_iter().for_each(|i| w.write_disk(i, None));
    }
}

/// Route H. Parties restart on the source bytes of key generation, each before a batch of its own. The adversary takes
/// the first 32 bytes of a nonce for the coins of the party's first ciphertext.
fn nonces_as_coins(sealed: bool, hits: usize) -> String {
    let w = World::new("route h", 3, sealed);
    w.corrupt(2);
    let (on, made, draw) = made(&w, 3, 3);
    let draws = |i: usize| [0, 1, 2].map(|j| if i == j && i < hits { draw } else { life(i as u64) });
    let batches = [0, 1].map(|i| batch(&w, &on, 0, &[1, 2, 3], 4, &draws(i)));
    let secret = |i: usize| {
        let coins = batches[i].record.rounds[0].sent[i][..32].try_into().unwrap();
        let (ciphertext, secret) = ext::encapsulate(on.committee.key(2 - i as u8), coins).unwrap();
        (ciphertext[..] == made.record.rounds[0].entry(1, i)[..1_568]).then_some(secret)
    };
    let (Some(a), Some(b)) = (secret(0), secret(1)) else {
        return format!("{} of 2 halves of a pair key", (0..2).filter_map(secret).count());
    };
    let sent = [0, 1].map(|i| made.record.rounds[0].entry(1, i)[..1_568].to_vec());
    let key = pair_key(&made.record.session.task, [0, 1], [&a, &b], [&sent[0], &sent[1]]);
    let keys = [&[0; 64], &key[..], &w.inside(2).share.unwrap().pair_keys[..64]].concat();
    let share = from_pair_keys(&batches[1].record, &on, 0, keys);
    format!("a pair key, and {}", gain(w.forges_from(&on, &[(1, share)], &[2])))
}

fn route_h(sealed: bool, form: &str) {
    for hits in [1, 2] {
        let name = format!("route H, {hits} of 3 hit, 1 corrupt, {form}");
        play(&name, nonces_as_coins(sealed, hits), "0 of 2 halves of a pair key");
    }
    // Without the layer key generation reads the source three times and a batch once, so the third batch after the
    // restart meets the bytes that fed the wide masks. With the layer each run reads it once.
    for hits in [4, 5] {
        let w = World::new("route h", 5, sealed);
        let (on, made, draw) = made(&w, 5, 5);
        let again = later(draw.life, if sealed { 0 } else { 2 });
        let draws = Vec::from_iter((0..5).map(|i| if i < hits { again } else { life(0) }));
        let nonces = batch(&w, &on, 0, &[1, 2, 3, 4, 5], 4, &draws).record.rounds.remove(0).sent;
        let s1 = wide_sum(&made.record, &Vec::from_iter(nonces.iter().map(|m| m[..64].to_vec())));
        let name = format!("route H, {hits} of 5 hit, a listener alone, {form}");
        play(&name, gain(forges(on.key.bytes(), &s1)), "no forgery");
    }
}

#[test]
fn route_h_without_the_layer() {
    route_h(false, "no layer");
}

#[test]
fn route_h_under_the_layer() {
    route_h(true, "sealed");
}

type Coin = Ext<Fq, 32>;

/// The powers 1 to 1,280 of a coin.
fn powers(coin: Coin) -> Vec<Coin> {
    let next = |power: &mut Coin, _| {
        *power = *power * coin;
        Some(*power)
    };
    (0..LEN_L).scan(Coin::ONE, next).collect()
}

/// The 32 equations sum (a_i - b_i) k_i = value.
fn equations(a: &[Coin], b: &[Coin], value: &[Fq]) -> Vec<Vec<Fq>> {
    (0..32).map(|c| a.iter().zip(b).map(|(a, b)| a.0[c] - b.0[c]).chain([value[c]]).collect()).collect()
}

/// The values mod q in an entry of round 5 or 6 of a resharing.
fn mod_q(entry: &[u8]) -> Vec<Fq> {
    values(entry, 88, 32)
}

/// Route J. A resharing ends well. Forty copies of old party 1 then get a shifted entry of the coin's deal, and the f
/// corrupt parties fit their points of the coin to the honest ones.
fn shifted_coin(t: usize, m: usize, sealed: bool, old_list: bool) -> String {
    let (w, f) = (World::new("route j", m + 3, sealed), (t - 1) / 2);
    (m - f..m).for_each(|c| w.corrupt(c));
    let (on, ..) = made(&w, t, m);
    let set = Vec::from_iter(1..=m as u8);
    let ran = run(
        &w,
        &Session::reshare(&w, &on, 0, &set, &w.committee(3, m..m + 3), m),
        &vec![life(0); m + 3],
        &mut |_, _| {},
    );
    let (record, honest, mut rows) = (&ran.record, &set[..m - f], Vec::new());
    let listed = |common: &[u8]| Vec::from_iter((0..m - f).map(|i| mod_q(&common[180 * i..])));
    let (deal, old) =
        (&record.rounds[1].fields[0], through(honest, &listed(&record.rounds[4].reply.common), 0));
    if deal.sources(0).is_empty() {
        return "no entry to shift".into();
    }
    let (old, [p, q]) = (powers(Coin::at(&old, 0)), [deal.entry[0][0], deal.entry[0][1]]);
    for hit in 1..=40 {
        let (mut branch, mut coin) = (Branch::copies(&ran, &[0], 2), Vec::new());
        branch.old_list = old_list;
        let shift = |r, reply: &mut Reply| {
            if r == 2 {
                add(&mut reply.private[0], p.len(), q.count, &[(0, Fq::from_i64(hit))])
            }
        };
        let moved = branch.until(record, 5, shift).and_then(|_| {
            let view = branch.view;
            branch.step(record, |reply| {
                let points = listed(&reply.common);
                coin = through(honest, &points, 0);
                for c in m - f..m {
                    put(&mut reply.common, 180 * c + 88, &through(honest, &points, c as i64 + 1));
                    let mut ch = record.channel(&w, c, life(0));
                    ch.view = view;
                    let tag = ch.tag(b"coin", c, 0, &reply.common[180 * c..180 * (c + 1)]);
                    reply.private[0][TAG * (c - 1)..TAG * c].copy_from_slice(&tag);
                }
            })
        });
        if let Err((_, abort)) = moved {
            return End::Party(branch.round - 1, 0, abort).told();
        }
        let moved = minus(&mod_q(&branch.read(record, 0).unwrap()), &mod_q(&record.rounds[5].sent[0]));
        rows.extend(equations(&powers(Coin::at(&coin, 0)), &old, &moved));
    }
    let (rank, share) = solve(rows);
    let (mut points, mut shares) = (vec![1], vec![share.unwrap_or(vec![Fq::ZERO; LEN_L])]);
    for share in (m - f..m).map(|c| w.inside(c).share.unwrap()) {
        points.push(share.index);
        shares.push(share.mod_q.to_vec());
    }
    let (right, forged) =
        (w.right_mod_q(0, &shares[0]), forges(on.key.bytes(), &through(&points, &shares, 0)));
    format!("rank {rank} from 40 hits, {right} of 1280 values of the share, {}", gain(forged))
}

#[test]
fn route_j() {
    for (t, m, due) in [
        (5, 5, "rank 1280 from 40 hits, 1280 of 1280 values of the share, a forgery"),
        (5, 6, "place 0 stops at reply 5 (Inconsistent)"),
        (4, 4, "place 0 stops at reply 5 (Inconsistent)"),
        (3, 3, "no entry to shift"),
    ] {
        play(
            &format!("route J, threshold {t}, {m} old parties, no layer"),
            shifted_coin(t, m, false, false),
            due,
        );
    }
}

#[test]
fn route_j_under_the_layer() {
    for (old_list, name, due) in [
        (false, "new hashes", "place 0 stops at reply 3 (FalseTag)"),
        (true, "the old hashes", "place 0 stops at reply 2 (OwnEntryChanged)"),
    ] {
        play(
            &format!("route J, 5 of 5, sealed, {name} of private parts"),
            shifted_coin(5, 5, true, old_list),
            due,
        );
    }
    let w = World::new("route j", 6, true);
    let session = Session::reshare(&w, &made(&w, 3, 3).0, 0, &[1, 2, 3], &w.committee(3, 3..6), 3);
    let round = run(&w, &session, &[life(0); 6], &mut |_, _| {}).record.rounds.remove(3);
    play(
        "round 4 of a sealed resharing",
        if round.wire == round.sent { "clear" } else { "encrypted" },
        "encrypted",
    );
}

/// Forty resharings with nobody corrupt, each approved by all six parties and ended after round 6. The coordinator reads
/// the two lists as if new parties weighed their masks of s1 by the powers of the coin plus 1.
#[test]
fn unequal_weights() {
    for (sealed, form) in FORMS {
        let w = World::new("weights", 6, sealed);
        let (on, ..) = made(&w, 3, 3);
        let mut session = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..6), 3);
        session.hold = Some(6);
        let (mut rows, mut ends) = (Vec::new(), String::new());
        for k in 0..40 {
            let ran = run(&w, &session, &[life(k); 6], &mut |_, _| {});
            let at = |r: usize, i: usize| {
                through(&[1, 2], &[i, i + 1].map(|i| mod_q(&ran.record.rounds[r].sent[i])), 0)
            };
            let sums = values::<Fq>(
                &ran.record.rounds[3].reply.common,
                Vector::values(SHARE + 16).len(),
                LEN_L + 32,
            );
            let (coin, other) = (Coin::at(&at(4, 0), 0), Coin::at(&at(4, 0), 0) + Coin::ONE);
            let known = Coin::at(&sums[LEN_L..], 0) + weigh(other, &sums[..LEN_L], &[]);
            rows.extend(equations(
                &powers(coin),
                &powers(other),
                &minus(&minus(&at(5, 0), &at(5, 3)), &known.0),
            ));
            ends = ran.end.told();
        }
        let forged = solve(rows).1.is_some_and(|s1| forges(on.key.bytes(), &s1));
        let due = "a reply is held back, and no forgery";
        play(&format!("40 resharings, nobody corrupt, {form}"), format!("{ends}, and {}", gain(forged)), due);
    }
}

/// Copies of the processes at these places run ahead of the round at hand, on replies with these common parts. It gives
/// their last messages, as far as they open.
fn ahead(
    record: &Record,
    all: &[Process],
    places: &[usize],
    commons: &[Vec<u8>],
) -> Result<Vec<Vec<u8>>, String> {
    let (task, last) = (&record.session.task, record.rounds.last().unwrap());
    let (mut copies, mut wire, mut view) =
        (Vec::from_iter(places.iter().map(|&i| all[i].copy())), last.wire.clone(), last.view);
    for (k, common) in commons.iter().enumerate() {
        let (r, inner) =
            (record.rounds.len() + k, Reply { common: common.clone(), private: vec![vec![]; wire.len()] });
        let outer = wrap(task, &last.group, r, inner, &wire, &mut view);
        for (copy, &i) in copies.iter_mut().zip(places) {
            wire[i] = copy
                .round(&outer.to(i))
                .map_err(|abort| format!("the copy stops at reply {r} ({abort:?})"))?;
        }
    }
    let read = |&i: &usize| match task.sealed {
        true => open(VIEW_STREAM, &view, &last.group, &span(0, wire.len()), &wire, i, false),
        false => Some(wire[i].clone()),
    };
    places.iter().map(read).collect::<Option<_>>().ok_or("the coin stays shut".into())
}

/// The error on coefficient 0 of the stored autocorrelation that adds 1.6 10^12 to each tested value.
fn on_gram() -> Fp {
    -Fp::from_i64(1_600_000_000_000) * Fp::from_i64(12 * 49).inv()
}

/// Two large errors on coefficients of s mod P.
fn on_key() -> [(usize, Fp); 2] {
    [(0, Fp::from_i64(1 << 30)), (1, Fp::from_i64(3 << 38))]
}

fn mend_gram(batch: &mut Batch) {
    batch.gram[0] = batch.gram[0] - on_gram();
}

fn mend_key(batch: &mut Batch) {
    let mut error = vec![Fp::ZERO; COORDINATES];
    on_key().into_iter().for_each(|(i, e)| error[i] = e);
    forward_each(&mut error);
    batch.difference = minus(&batch.difference, &error);
}

/// Two batches of 32 on a sharing with a false value. The judge alone runs them again on the same draws with the value
/// mended, to see which attempts the true test refuses.
fn released(w: &World, on: &Shared, first: usize, mend: fn(&mut Batch)) -> String {
    let (m, mut left, mut all, mut valid) = (framed(b"one"), [0, 0], [0, 0], 0);
    w.approve(&span(first, first + 3), &m);
    for k in 0..2 {
        let [(bits, signed), (truth, _)] = [|_: &mut Batch| {}, mend].map(|mend| {
            let mut ran = batch(w, on, first, &[1, 2, 3], 32, &[life(50 + k); 3]);
            let End::Batch(desk) = &mut ran.end else { panic!() };
            ran.processes.iter_mut().for_each(|p| p.faulty_memory(mend));
            let left = desk.left();
            let done = phase(&mut ran.processes, desk, &left, &m, &mut |_, _| {});
            let count = done.rounds[4].fields[0].entry[0][0].count;
            let bits = through(&[1, 2], &[0, 1].map(|i| values::<Fp>(&done.rounds[4].sent[i], 0, count)), 0);
            (bits, done.signatures.len())
        });
        valid += signed;
        for (truth, bit) in truth.iter().zip(&bits) {
            all[truth.value() as usize] += 1;
            left[truth.value() as usize] += bit.value();
        }
    }
    format!(
        "{} of {} refused and {} of {} accepted responses leave, {valid} sign",
        left[0], all[0], left[1], all[1]
    )
}

/// The coordinator's own test has failed on an echo. It relays the echo, and a place answers.
fn relayed(mut ran: Ran, place: usize) -> String {
    let (r, round) = (ran.record.rounds.len(), ran.record.rounds.last().unwrap());
    let answer = ran.processes[place].round(&round.relay(&round.sent, false).unwrap().to(place));
    End::Party(r, place, answer.unwrap_err()).told()
}

/// Route G in a resharing. Copies list their shares of the coin before the sum of round 4 leaves. The corrupt old party
/// then adds an error to its term, and to the blind the amount that keeps the test of agreement.
fn false_resharing(sealed: bool, copied: &[usize], error: &[(usize, Fp)], mend: fn(&mut Batch)) -> String {
    let w = World::new("route g", 6, sealed);
    w.corrupt(2);
    let (on, ..) = made(&w, 3, 3);
    let session = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..6), 3);
    let mut coin = Err(String::new());
    let ran = run(&w, &session, &[life(0); 6], &mut |record, at| match at {
        At::Processes(all) if record.rounds.len() == 4 => {
            let zeros = vec![0; Vector::values(SHARE + 16).len() + Vector::values_q(LEN_L + 32).len()];
            let old = Vec::from_iter(copied.iter().filter(|&&i| i < 3).map(|&i| i as u8 + 1));
            let rows =
                |sent: Vec<Vec<u8>>| Vec::from_iter(sent[..old.len()].iter().map(|m| values(m, 0, 16)));
            coin = ahead(record, all, copied, &[zeros]).map(|sent| through::<Fp>(&old, &rows(sent), 0));
        }
        At::Sent(sent) if record.rounds.len() == 4 => {
            let (Ok(coin), mut all) = (&coin, vec![Fp::ZERO; SHARE]) else { return };
            error.iter().for_each(|&(i, e)| all[i] = e);
            let blind = weigh(Ext::<Fp, 16>::at(coin, 0), &all, &[]).0.map(|x| -x);
            let both = error.iter().copied().chain((SHARE..).zip(blind));
            add(&mut sent[2], 0, SHARE + 16, &Vec::from_iter(both));
        }
        _ => {}
    });
    match (coin, &ran.end) {
        (Err(stop), _) => stop,
        (_, End::Key(to, _)) => format!("{}, {}", ran.end.told(), released(&w, to, 3, mend)),
        _ => relayed(ran, 3),
    }
}

#[test]
fn route_g_in_a_resharing() {
    let (gram, all) = ([(COORDINATES, on_gram())], span(0, 6));
    for (name, sealed, copied, due) in [
        (
            "one copy, no layer",
            false,
            &[0, 2][..],
            "3 parties report, 28 of 28 refused and 35 of 36 accepted responses leave, 63 sign",
        ),
        ("no copy, no layer", false, &[2], "place 3 stops at reply 6 (FalseRelation)"),
        ("one copy, sealed", true, &[0, 2], "the coin stays shut"),
        (
            "all copied, sealed",
            true,
            &all,
            "3 parties report, 25 of 27 refused and 36 of 36 accepted responses leave, 61 sign",
        ),
    ] {
        play(
            &format!("route G, a shifted Gamma_0 in a resharing, {name}"),
            false_resharing(sealed, copied, &gram, mend_gram),
            due,
        );
    }
    let outcome = false_resharing(false, &[0, 2], &on_key(), mend_key);
    play(
        "route G, two false coefficients of s, one copy, no layer",
        outcome,
        "3 parties report, 13 of 24 refused and 26 of 40 accepted responses leave, 38 sign",
    );
}

/// The errors by round and place that shift Gamma_0 in key generation, hide the shift from the key test and cancel
/// under the first coin of the check. Eight pairs of errors cancel each other in the bits of the key test.
fn cancelling(coin: K) -> Vec<(usize, usize, Fp)> {
    let weight =
        |r: usize, at: usize| coin.pow((SIZES.signs + (4..r).map(count).sum::<usize>() + at + 1) as u64);
    let mut errors = Vec::from_iter((TIED..TIED + GRAM).map(|at| (6, at, on_gram())));
    errors.push((11, 0, -on_gram() * Fp::from_i64(25).inv()));
    let sum = errors.iter().fold(K::ZERO, |sum, &(r, at, e)| sum + weight(r, at).scale(e));
    let pairs =
        Vec::from_iter((0..4).flat_map(|c| [[(12, 21 * c), (13, 10 * c)], [(14, 5 * c), (15, 2 * c)]]));
    let columns = Vec::from_iter(pairs.iter().map(|&[(r, a), (s, b)]| weight(r, a) - weight(s, b)));
    let rows = (0..8).map(|c| Vec::from_iter(columns.iter().map(|x| x.0[c]).chain([-sum.0[c]])));
    for (&[(r, a), (s, b)], e) in pairs.iter().zip(solve(rows.collect()).1.unwrap()) {
        errors.extend([(r, a, e), (s, b, -e)]);
    }
    errors
}

/// Route G in key generation. Copies run from round 6 to the first coin of the check, on made-up sums.
fn false_key(sealed: bool, copied: &[usize]) -> String {
    let w = World::new("route g", 3, sealed);
    w.corrupt(2);
    let session = Session::keygen(&w, &w.committee(3, 0..3), 0);
    let mut errors = Err(String::new());
    let ran: Ran = run(&w, &session, &[life(0); 3], &mut |record, at| match (at, record.rounds.len()) {
        (At::Processes(all), 6) => {
            let sums = Vec::from_iter((6..17).map(|r| write_values(&vec![Fp::ONE; count(r)])));
            let points = Vec::from_iter(copied.iter().map(|&i| i as u8 + 1));
            let rows = |sent: Vec<Vec<u8>>| Vec::from_iter(sent.iter().map(|m| values(m, 0, 8)));
            errors = ahead(record, all, copied, &sums)
                .map(|sent| cancelling(K::at(&through(&points, &rows(sent), 0), 0)));
        }
        (At::Sent(sent), r @ 6..17) => {
            let now = errors.iter().flatten().filter(|e| e.0 == r).map(|&(_, at, e)| (at, e));
            add(&mut sent[2], 0, count(r), &Vec::from_iter(now));
        }
        _ => {}
    });
    match (errors, &ran.end) {
        (Err(stop), _) => stop,
        (_, End::Key(on, _)) => format!("{}, {}", ran.end.told(), released(&w, on, 0, mend_gram)),
        _ => relayed(ran, 0),
    }
}

#[test]
fn route_g_in_key_generation() {
    for (name, sealed, copied, due) in [
        (
            "one copy, no layer",
            false,
            &[0, 2][..],
            "3 parties report, 28 of 28 refused and 34 of 36 accepted responses leave, 61 sign",
        ),
        ("no copy, no layer", false, &[2], "place 0 stops at reply 22 (FalseRelation)"),
        ("one copy, sealed", true, &[0, 2], "the copy stops at reply 7 (FalseTag)"),
        (
            "all copied, sealed",
            true,
            &[0, 1, 2],
            "3 parties report, 26 of 26 refused and 35 of 37 accepted responses leave, 61 sign",
        ),
    ] {
        play(
            &format!("route G, a shifted Gamma_0 in key generation, {name}"),
            false_key(sealed, copied),
            due,
        );
    }
}
