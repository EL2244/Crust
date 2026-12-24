//! Repeated sources, copied processes and restored disks, against batches and online phases.
mod online;
mod routes;
mod signs;

use attacks_moulin_majority::algebra::{add, minus, solve, through, values};
use attacks_moulin_majority::desk::{
    At, Branch, End, Phase, Ran, Record, Round, Session, keyed, phase, run, wrap,
};
use attacks_moulin_majority::world::{Draw, Process, World, forges, life};
use attacks_moulin_majority::{each, framed, play};
use harness::stock;
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Scalar};
use moulin_core::pack::{Vector, len, read_values};
use moulin_core::shamir::{lagrange, numbers};
use moulin_majority::Abort;
use moulin_majority::committee::{Shared, Task};
use moulin_majority::extension::K;
use moulin_majority::rounding::Audit;
use moulin_majority::sign::Batch;
use moulin_majority::wire::Reply;
use online::{beside_good, desk, from_two, ready_copies};
use routes::*;

/// The draw of all recorded batches, unless a play names another.
const OLD: Draw = life(1);

fn bed(t: usize, n: usize, machines: usize) -> (World, Shared) {
    let w = World::new("repeats", machines, false);
    let on = keyed(&w, t, n, 0).0;
    (w, on)
}

fn session(w: &World, on: &Shared, attempts: usize) -> Session {
    let set = Vec::from_iter(1..=on.committee.n() as u8);
    Session::batch(w, on, 0, Task::batch(on, &set, attempts, 0, 0).unwrap())
}

/// An honest batch on all parties.
fn batch(w: &World, on: &Shared, attempts: usize, draw: Draw) -> Ran {
    let ran = run(w, &session(w, on, attempts), &vec![draw; on.committee.n()], &mut |_, _| {});
    assert!(ready(&ran), "{}", ran.end.told());
    ran
}

fn sign(held: &mut [Process], batch: &mut Batch, numbers: &[u8], message: &[u8]) -> Phase {
    phase(held, batch, numbers, &framed(message), &mut |_, _| {})
}

fn key(found: bool) -> &'static str {
    if found { "key" } else { "no key" }
}

fn old(places: impl IntoIterator<Item = usize>) -> Vec<(usize, Draw)> {
    places.into_iter().map(|i| (i, OLD)).collect()
}

/// Place 0 draws anew, and the corrupt places 1 to f run beside it.
fn anew(f: usize) -> Vec<(usize, Draw)> {
    [vec![(0, life(2))], old(1..=f)].concat()
}

type Route = fn(&World, &Shared, &Record, usize, Running) -> Option<Vec<Fp>>;

/// A route on place 0 beside the corrupt places 1 to f. Without the layer place 0 alone repeats, or it draws anew. With
/// the layer all places but the last repeat, or all do.
fn forms(route: Route, t: usize, attempts: usize) -> String {
    let (mut w, on) = bed(t, t, t);
    let corrupt = Vec::from_iter(1..=on.committee.f());
    corrupt.iter().for_each(|&c| w.corrupt(c));
    let mut out = Vec::new();
    for (sealed, runs) in [(false, [old(0..1), anew(corrupt.len())]), (true, [old(0..t - 1), old(0..t)])] {
        w.sealed = sealed;
        let record = batch(&w, &on, attempts, OLD).record;
        let read = |running: &Vec<_>| Vec::from_iter(route(&w, &on, &record, 0, running).map(|x| (1, x)));
        out.extend(runs.iter().map(|running| key(w.forges_from(&on, &read(running), &corrupt))));
    }
    format!("one hit {}, a new draw {}; sealed, one good {}, none good {}", out[0], out[1], out[2], out[3])
}

const OPEN_WITHOUT_THE_LAYER: &str = "one hit key, a new draw no key; sealed, one good no key, none good key";

#[test]
fn holdings() {
    for (t, as_built) in [
        (3, "one hit 2816 of 2816, no key; two key; three key; f corrupt and one hit key; 421 bytes"),
        (4, "one hit 2816 of 2816, no key; two key; three key; f corrupt and one hit key; 486 bytes"),
        (5, "one hit 2816 of 2816, no key; two no key; three key; f corrupt and one hit key; 551 bytes"),
    ] {
        let (w, on) = bed(t, t, t);
        let records = Vec::from_iter((0..3).map(|b| batch(&w, &on, 4, life(10 + b)).record));
        let hit = |b: usize| disclosure(&w, &on, &records[b], b, &[(b, life(10 + b as u64))]).unwrap();
        let read = Vec::from_iter((0..3).map(|b| (b as u8 + 1, hit(b))));
        let alone = [1, 2, 3].map(|hits| key(w.forges_from(&on, &read[..hits], &[])));
        let corrupt = Vec::from_iter(t - on.committee.f()..t);
        corrupt.iter().for_each(|&c| w.corrupt(c));
        let beside = key(w.forges_from(&on, &read[..1], &corrupt));
        // The task and the list of nonces. End has no bytes of its own.
        let bytes = records[0].session.task.write().len() + records[0].rounds[0].reply.to(0).len();
        let (right, [one, two, three]) = (w.right_mod_p(0, &read[0].1), alone);
        let found = format!("one hit {right} of {COORDINATES}, {one}; two {two}; three {three}");
        play(
            &format!("holdings at T = {t}"),
            format!("{found}; f corrupt and one hit {beside}; {bytes} bytes"),
            as_built,
        );
    }
}

#[test]
fn route_a() {
    for t in [3, 4, 5] {
        play(&format!("route A at T = {t}"), forms(disclosure, t, 4), OPEN_WITHOUT_THE_LAYER);
    }
    // A party that draws anew refuses the old list. On a list with its new nonce it discloses keys of no use.
    let (w, on) = bed(3, 3, 3);
    let record = batch(&w, &on, 4, OLD).record;
    let nonces = record.rounds[0].reply.common.clone();
    let mut branch = Branch::starts(&w, &record, &[(0, life(2))]).unwrap();
    let refused = branch.step(&record, |reply| reply.common = nonces).unwrap_err().1;
    let right = w.right_mod_p(0, &disclosure(&w, &on, &record, 0, &[(0, life(2))]).unwrap());
    let outcome = format!("old list refused ({refused:?}); new nonce listed {right} of {COORDINATES}");
    play("route A on a new draw", outcome, "old list refused (OwnEntryChanged); new nonce listed 0 of 2816");
}

#[test]
fn route_a_on_a_copy_after_each_round() {
    let (mut w, on) = bed(3, 3, 3);
    w.corrupt(1);
    for (sealed, places, as_built) in [
        (false, &[0][..], "key after rounds 1 to 16, refused after 17 to 19"),
        (true, &[0, 1], "key after no round, refused after 17 to 19"),
        (true, &[0, 1, 2], "key after rounds 1 to 16, refused after 17 to 19"),
    ] {
        w.sealed = sealed;
        let ran = batch(&w, &on, 4, OLD);
        let one = |r: usize| {
            let mut branch = Branch::copies(&ran, places, r);
            branch.until(&ran.record, 2, |_, _| {}).unwrap();
            let refused = ran.processes[0].copy_at(branch.round - 1).disclose().is_none();
            let share = shown(&ran.record, branch, 0).and_then(|x| unmasked(&on, &ran.record, 0, &x));
            (refused, w.forges_from(&on, &Vec::from_iter(share.map(|x| (1, x))), &[1]))
        };
        let got = Vec::from_iter((1..20).map(one));
        let rounds =
            |pick: fn(&(bool, bool)) -> bool| match Vec::from_iter((1..20).filter(|r| pick(&got[r - 1])))[..]
            {
                [] => "no round".into(),
                [a, .., b] if (a..=b).all(|r| pick(&got[r - 1])) => format!("{a} to {b}"),
                ref other => format!("{other:?}"),
            };
        let (keys, refused) = (rounds(|x| x.1), rounds(|x| x.0));
        let keys = if keys == "no round" { keys } else { format!("rounds {keys}") };
        let name = format!("a copy, sealed {sealed}, {} of 3 copied", places.len());
        play(&name, format!("key after {keys}, refused after {refused}"), as_built);
    }
}

#[test]
fn route_b() {
    play("route B at K = 8", forms(shifted_sum, 3, 8), OPEN_WITHOUT_THE_LAYER);
    let (w, on) = bed(3, 3, 3);
    w.corrupt(1);
    let record = batch(&w, &on, 4, OLD).record;
    let hit = |polys: &[usize]| shifted_masks(&w, &record, 0, &old(0..1), polys).unwrap();
    let share = |mask: Vec<Fp>| Vec::from_iter(record.loaded(0).iter().zip(mask).map(|(&a, b)| a + b));
    let (one, two) = (share(hit(&[0, 1, 2, 3])), share([hit(&[0, 1, 2, 3]), hit(&[4])].concat()));
    let [one, both] = [&one, &two].map(|x| w.right_mod_p(0, x));
    let found = key(w.forges_from(&on, &[(1, two)], &[1]));
    let outcome = format!("values of the share of s1: one hit {one}, two hits {both}, {found}");
    play(
        "route B by polynomials at K = 4",
        outcome,
        "values of the share of s1: one hit 1024, two hits 1280, key",
    );
}

#[test]
fn route_b_on_one_attempt() {
    for t in [3, 5] {
        let (mut w, on) = bed(t, t, t);
        let (f, mut out) = (on.committee.f(), Vec::new());
        let points = Vec::from_iter(1..=f as u8 + 1);
        let found = |rows: Option<Vec<Vec<Fp>>>| {
            key(rows.is_some_and(|rows| {
                forges(on.key.bytes(), &digits(&through(&points[..rows.len()], &rows, 0)))
            }))
        };
        let record = batch(&w, &on, 4, OLD).record;
        for hits in [f, f + 1] {
            out.push(found((0..hits).map(|i| shifted_in_nines(&w, &record, i, &old(i..i + 1))).collect()));
        }
        (1..=f).for_each(|c| w.corrupt(c));
        for (sealed, runs) in [(false, [old(0..1), anew(f)]), (true, [old(0..t - 1), old(0..t)])] {
            w.sealed = sealed;
            let record = batch(&w, &on, 4, OLD).record;
            let own = (1..=f).map(|c| Some(in_nines(&w.inside(c).share.unwrap().mod_p)));
            let rows = |running| {
                [shifted_in_nines(&w, &record, 0, running)].into_iter().chain(own.clone()).collect()
            };
            out.extend(runs.iter().map(|running| found(rows(running))));
        }
        let alone = format!("nobody corrupt: f hits {}, f + 1 hits {}", out[0], out[1]);
        let beside = format!(
            "one hit {}, a new draw {}; sealed, one good {}, none good {}",
            out[2], out[3], out[4], out[5]
        );
        let as_built =
            format!("nobody corrupt: f hits no key, f + 1 hits key; f corrupt: {OPEN_WITHOUT_THE_LAYER}");
        play(
            &format!("route B in powers of 9 at K = 4, T = {t}"),
            format!("{alone}; f corrupt: {beside}"),
            &as_built,
        );
    }
}

#[test]
fn route_c() {
    let (mut w, on) = bed(3, 3, 3);
    w.corrupt(1);
    let whole =
        "11264 of 11264 coordinates decode, 11264 last signs, 2400 of 9048 equations, rank 2304 of 2304, key";
    for (name, sealed, running, as_built) in [
        ("one hit", false, old(0..1), whole),
        ("a new draw", false, anew(1), "the party stops at reply 3 (Complaint(3)), no key"),
        ("sealed, one good", true, old(0..2), "the answer to reply 3 does not open, no key"),
        ("sealed, none good", true, old(0..3), whole),
    ] {
        w.sealed = sealed;
        let ran = batch(&w, &on, 4, OLD);
        let (words, share) = signs::rescaled_signs(&w, &ran.record, &ran.processes[1], &running);
        let found = key(w.forges_from(&on, &Vec::from_iter(share.map(|x| (1, x))), &[1]));
        play(&format!("route C, {name}"), format!("{words}, {found}"), as_built);
    }
}

#[test]
fn route_e() {
    play("route E at T = 5", forms(shifted_entry, 5, 8), OPEN_WITHOUT_THE_LAYER);
    let (w, on) = bed(5, 5, 5);
    let record = batch(&w, &on, 8, OLD).record;
    let read = Vec::from_iter(
        (0..3).map(|i| (i as u8 + 1, shifted_entry(&w, &on, &record, i, &old(i..i + 1)).unwrap())),
    );
    let [two, three] = [2, 3].map(|hits| key(w.forges_from(&on, &read[..hits], &[])));
    let pieces = |t| {
        let (w, on) = bed(t, t, t);
        batch(&w, &on, 4, OLD).record.rounds[1].fields[1].sources(0).len()
    };
    let [a, b, c] = [3, 4, 5].map(pieces);
    let outcome = format!("two hits {two}, three {three}; entries to a dealer at T = 3, 4, 5: {a}, {b}, {c}");
    play(
        "route E, nobody corrupt",
        outcome,
        "two hits no key, three key; entries to a dealer at T = 3, 4, 5: 0, 0, 1",
    );
}

#[test]
fn route_f() {
    let ((mut w, on), (mut twin, _)) = (bed(3, 3, 3), bed(3, 3, 3));
    w.corrupt(1);
    twin.corrupt(0);
    w.approve(&[0, 1, 2], &framed(b"one"));
    for (sealed, places, as_built) in [
        (false, 1, "4 of 4 seeds, 40 of 40 sums; 22 of 48 seeds in honest batches"),
        (true, 2, "0 of 4 seeds, 0 of 40 sums; 0 of 48 seeds in honest batches"),
        (true, 3, "4 of 4 seeds, 40 of 40 sums; 24 of 48 seeds in honest batches"),
    ] {
        (w.sealed, twin.sealed) = (sealed, sealed);
        let mut ran = batch(&w, &on, 4, OLD);
        let End::Batch(first) = &mut ran.end else { unreachable!() };
        assert!(!sign(&mut ran.processes, first, &[0, 1, 2, 3], b"one").signatures.is_empty());
        let record = ran.record;
        // The judge reads the masks of place 0 in a second world with the same seeds.
        let (seeds, keys) = batch(&twin, &on, 4, OLD).processes[0].early_inside();
        let made = record.outputs(&on.key, 0, &seeds, &keys).unwrap().attempts;
        let masks = Vec::from_iter(made.iter().flat_map(|a| a.as_ref().unwrap().mask_q.to_vec()));
        let (mut seeds, mut sums) = (0, 0);
        if let Some((salt, message)) = other_audit(&w, &record, 0, &old(0..places)) {
            let drawn = Audit::draw(&record.session.task, &record.rid(), &salt).unwrap();
            let last = message.len() - Vector::values_q(SUMS).len();
            let (due, told) = (subset_sums(&record, &salt, &masks), values(&message, last, SUMS));
            (seeds, sums) = (
                served_seeds(&record, 0, &drawn, &message),
                minus(&due, &told).iter().filter(|x| x.value() == 0).count(),
            );
        }
        let honest = |b: u64| {
            let mut session = session(&w, &on, 4);
            session.salts = [0, 1].map(|k| resets::source("salts", k, b));
            let draws = [0, 1, 2].map(|i| if i < places { OLD } else { life(20 + b) });
            let later = run(&w, &session, &draws, &mut |_, _| {}).record;
            served_seeds(&record, 0, &audit(&later), &later.rounds[3].sent[0])
        };
        let later: usize = (0..12).map(honest).sum();
        let outcome =
            format!("{seeds} of 4 seeds, {sums} of {SUMS} sums; {later} of 48 seeds in honest batches");
        play(&format!("route F, sealed {sealed}, {places} of 3 repeat"), outcome, as_built);
    }
}

/// For each attempt on its own: the last round of its phase, which is 5 if b opens as 0, and whether a signature came.
fn released(mut ran: Ran) -> Vec<(usize, bool)> {
    let End::Batch(batch) = &mut ran.end else { return vec![] };
    let one = |a| sign(&mut ran.processes, batch, &[a], b"one");
    (0..4).map(one).map(|p| (p.rounds.len(), !p.signatures.is_empty())).collect()
}

#[test]
fn route_g() {
    let ((mut w, on), (mut twin, _)) = (bed(3, 3, 3), bed(3, 3, 3));
    w.corrupt(1);
    [&w, &twin].iter().for_each(|w| w.approve(&[0, 1, 2], &framed(b"one")));
    for (sealed, places, as_built) in [
        (
            false,
            &[0, 1][..],
            "false values pass in 4 of 4 batches; 5 of 5 rejected responses of 16 attempts leave, 5 verify",
        ),
        (
            false,
            &[1],
            "false values pass in 0 of 4 batches; 0 of 5 rejected responses of 16 attempts leave, 0 verify",
        ),
        (
            true,
            &[0, 1],
            "false values pass in 0 of 4 batches; 0 of 6 rejected responses of 16 attempts leave, 0 verify",
        ),
        (
            true,
            &[0, 1, 2],
            "false values pass in 4 of 4 batches; 5 of 6 rejected responses of 16 attempts leave, 5 verify",
        ),
    ] {
        (w.sealed, twin.sealed) = (sealed, sealed);
        let mut counts = [0; 4];
        for draw in [30, 31, 32, 33].map(life) {
            // The judge learns which attempts the true test rejects from a second world with the same seeds and no lie.
            let truth = released(batch(&twin, &on, 4, draw));
            let running = Vec::from_iter(places.iter().map(|&i| (i, draw)));
            let cheated = released(early_coin(&w, &session(&w, &on, 4), &[draw; 3], &running));
            let left = |all: bool| {
                cheated.iter().zip(&truth).filter(|(c, t)| c.0 == 6 && (all || c.1) && t.0 == 5).count()
            };
            let rejected = truth.iter().filter(|t| t.0 == 5).count();
            let more = [usize::from(!cheated.is_empty()), left(true), rejected, left(false)];
            (0..4).for_each(|k| counts[k] += more[k]);
        }
        let [passed, left, rejected, verify] = counts;
        let outcome = format!(
            "false values pass in {passed} of 4 batches; {left} of {rejected} rejected responses of 16 attempts leave"
        );
        play(
            &format!("route G, sealed {sealed}, places {places:?} run ahead"),
            format!("{outcome}, {verify} verify"),
            as_built,
        );
    }
    w.sealed = false;
    let outcome = moved_coin(&w, &batch(&w, &on, 4, OLD), OLD);
    play("a moved coin", outcome, "new values");
}

#[test]
fn all_dealers_repeat() {
    for (t, n) in [(4, 4), (3, 5)] {
        let (mut w, on) = bed(t, n, n);
        let mut out = Vec::new();
        for sealed in [false, true] {
            w.sealed = sealed;
            let record = batch(&w, &on, 8, OLD).record;
            // The coordinator tries the sum over the dealers, and the answers of places 0 and 1 on their own.
            let found = |places: usize| {
                let sum = shifted_at_all_dealers(&w, &record, &old(0..places));
                let one = |i: usize| Some((i as u8 + 1, shifted_sum(&w, &on, &record, i, &old(0..places))?));
                let apart = Vec::from_iter((0..places.min(2)).filter_map(one));
                key(sum.is_some_and(|s| forges(on.key.bytes(), &s)) || w.forges_from(&on, &apart, &[]))
            };
            let one = shifted_sum(&w, &on, &record, 0, &old(0..1)).map_or(0, |x| w.right_mod_p(0, &x));
            let [two, three, all] = [2, 3, n].map(found);
            out.push(format!("one dealer {one} of 1280, two {two}, three {three}, all parties {all}"));
        }
        let as_built = "one dealer 1280 of 1280, two key, three key, all parties key; \
            sealed: one dealer 0 of 1280, two no key, three no key, all parties key";
        play(&format!("dealers repeat in a set of {n}"), out.join("; sealed: "), as_built);
    }
}

#[test]
fn another_batch_discloses() {
    let (mut w, on) = bed(3, 3, 3);
    for sealed in [false, true] {
        w.sealed = sealed;
        let (first, second) = (batch(&w, &on, 4, OLD).record, batch(&w, &on, 8, life(2)).record);
        // Two further batches on the second task fail at once, each on new draws at all parties.
        let read = |i: usize| {
            let mut branch =
                Branch::starts(&w, &second, &[0, 1, 2].map(|j| (j, life(3 + i as u64)))).unwrap();
            let mut failed = second.clone();
            branch.step(&second, |reply| failed.rounds[0].reply = reply.clone()).unwrap();
            (i as u8 + 1, unmasked(&on, &first, i, &shown(&failed, branch, i).unwrap()).unwrap())
        };
        let found = key(w.forges_from(&on, &[read(0), read(1)], &[]));
        play(&format!("failed batches of another task, sealed {sealed}"), found, "no key");
    }
}

const BOTH_COMPLAIN: &str = "place 0 stops (Complaint(3)), place 1 stops (Complaint(3))";

#[test]
fn copies_of_a_ready_batch() {
    let (mut w, on) = bed(3, 3, 3);
    ["one", "two"].iter().for_each(|m| w.approve(&[0, 1, 2], &framed(m.as_bytes())));
    for (sealed, as_built) in [
        (false, "one signs 34 of 63, both 32, key from 32 pairs"),
        (true, "one signs 41 of 64, both 38, key from 38 pairs"),
    ] {
        w.sealed = sealed;
        let one = |draw| {
            let mut ran = batch(&w, &on, 32, draw);
            let (mut copies, mut second) = (ready_copies(&ran, &[0, 1, 2]), desk(&on, &ran.record));
            let End::Batch(first) = &mut ran.end else { unreachable!() };
            let (left, mut counts) = (first.left(), [0; 4]);
            for &a in &left {
                let (x, y) = (
                    sign(&mut ran.processes, first, &[a], b"one"),
                    sign(&mut copies, &mut second, &[a], b"two"),
                );
                let pair = x.signatures.first().zip(y.signatures.first());
                let more = [
                    true,
                    !x.signatures.is_empty(),
                    pair.is_some(),
                    pair.is_some_and(|(x, y)| from_two(&on, x, y)),
                ];
                (0..4).for_each(|k| counts[k] += usize::from(more[k]));
            }
            counts
        };
        let [all, one, both, keys] = each([40, 41].map(life), one)
            .into_iter()
            .reduce(|a, b| std::array::from_fn(|k| a[k] + b[k]))
            .unwrap();
        let outcome = format!("one signs {one} of {all}, both {both}, key from {keys} pairs");
        play(&format!("all signers copied, sealed {sealed}"), outcome, as_built);
        let mut ran = batch(&w, &on, 4, OLD);
        let mut copies = ready_copies(&ran, &[0, 1]);
        let End::Batch(first) = &mut ran.end else { unreachable!() };
        let truth = sign(&mut ran.processes, first, &[0], b"one");
        let outcome = beside_good(&mut copies, &desk(&on, &ran.record), &truth);
        play(&format!("party 3 not copied, sealed {sealed}"), outcome, BOTH_COMPLAIN);
    }
}

/// A recorded batch at 5 of 5 with a phase that releases a response, on one attempt or on all.
fn signed_at_five(w: &World, on: &Shared, alone: bool) -> (Ran, Phase, u8) {
    let mut ran = batch(w, on, 4, OLD);
    let End::Batch(first) = &mut ran.end else { unreachable!() };
    let lists = if alone { first.left().iter().map(|&a| vec![a]).collect() } else { vec![first.left()] };
    let mut phases = lists.into_iter().map(|list| (sign(&mut ran.processes, first, &list, b"one"), list[0]));
    let (truth, a) = phases.find(|(p, _)| p.rounds.len() == 6).unwrap();
    (ran, truth, a)
}

#[test]
fn what_does_not_work() {
    let (mut w, on) = bed(5, 5, 5);
    (2..4).for_each(|c| w.corrupt(c));
    ["one", "two"].iter().for_each(|m| w.approve(&[0, 1, 4], &framed(m.as_bytes())));
    let (ran, truth, _) = signed_at_five(&w, &on, false);
    let lies =
        [(0, 0), (0, 1)].into_iter().chain((2..6).flat_map(|r| (0..3).map(move |k| (r, k)))).chain([(6, 0)]);
    let got = Vec::from_iter(lies.map(|lie| online::one_lie(&ran, &on, &truth, lie)));
    let (stops, new): (Vec<_>, Vec<_>) = got.into_iter().unzip();
    let outcome = format!("stops at {stops:?}, {} new messages", new.iter().sum::<usize>());
    play(
        "single lies to copies",
        outcome,
        "stops at [1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6], 0 new messages",
    );
    for (sealed, as_built) in [
        (false, "second challenge true, new value of v true, stops at reply 4 (Complaint(2))"),
        (true, "the batch stops at reply 3 (FalseTag)"),
    ] {
        w.sealed = sealed;
        let (ran, truth, a) = signed_at_five(&w, &on, true);
        play(
            &format!("moved points, sealed {sealed}"),
            online::moved_points(&w, &on, &ran, &truth, a, OLD),
            as_built,
        );
    }
    // Place 3 of four deals nothing. Its points of the mask of the key move where the recorded coin does not see it.
    let (w, on) = bed(3, 4, 4);
    let record = batch(&w, &on, 4, OLD).record;
    let rows = Vec::from_iter((0..2).map(|i| values::<Fp>(&record.rounds[10].entry(0, i), 0, 8)));
    let by = in_powers(K::at(&through(&[1, 2], &rows, 0), 0).pow(2), K::ZERO);
    let replay = |moves: bool| {
        let (mut branch, by) = (
            Branch::starts(&w, &record, &old(3..4)).unwrap(),
            Vec::from_iter((4 * COORDINATES..).zip(by.clone())),
        );
        let lie = |r, reply: &mut Reply| {
            if r == 2 && moves {
                move_entry(&record, 3, reply, &by)
            }
        };
        branch.until(&record, 18, lie).unwrap();
        let message = branch.read(&record, 3).unwrap();
        (message, branch.step(&record, |_| {}).err().map(|x| x.1))
    };
    let ((again, _), (moved, stop)) = (replay(false), replay(true));
    let change = minus(&record.loaded(3), &values(&moved, 0, COORDINATES));
    let known = (0..COORDINATES).all(|k| change[k] == by.get(k / 2).copied().unwrap_or(Fp::ZERO));
    let outcome = format!(
        "same bytes {}; moved by the known amount {known}, then it stops ({:?})",
        again == record.rounds[17].sent[3],
        stop.unwrap()
    );
    play(
        "the key less its mask",
        outcome,
        "same bytes true; moved by the known amount true, then it stops (Inconsistent)",
    );
}

#[test]
fn late_hits_on_a_sealed_batch() {
    let (mut w, on) = bed(3, 3, 3);
    w.sealed = true;
    w.corrupt(1);
    ["one", "two"].iter().for_each(|m| w.approve(&[0, 2], &framed(m.as_bytes())));
    let mut ran = batch(&w, &on, 8, OLD);
    let (mut copies, early) = (ready_copies(&ran, &[1, 2]), Branch::copies(&ran, &[1, 2], 2));
    let End::Batch(first) = &mut ran.end else { unreachable!() };
    let signed =
        Vec::from_iter(first.left().into_iter().map(|a| (a, sign(&mut ran.processes, first, &[a], b"one"))));
    let record = &ran.record;
    let replayed = |draw| {
        let mut branch = Branch::starts(&w, record, &[(0, draw)]).unwrap();
        let nonces = record.rounds[0].reply.common.clone();
        branch.step(record, |reply| reply.common = nonces)?;
        branch.until(record, 20, |_, _| {}).map(|_| branch.running.remove(0).1)
    };
    let second = |held: &mut [Process]| {
        let mut second = desk(&on, record);
        let pair = |(a, x): &(u8, Phase)| {
            let y = sign(held, &mut second, &[*a], b"two");
            x.signatures.first().zip(y.signatures.first()).is_some_and(|(x, y)| from_two(&on, x, y))
        };
        key(signed.iter().any(pair))
    };
    let mut all = vec![replayed(OLD).unwrap(), copies[0].copy(), copies.remove(1)];
    let uncopied =
        beside_good(&mut [replayed(OLD).unwrap(), copies.remove(0)], &desk(&on, record), &signed[0].1);
    let later = replayed(Draw { period: 1, ..OLD }).err().unwrap().1;
    let outcome = format!(
        "{}; party 3 not copied: {uncopied}; in the next period party 1 stops ({later:?})",
        second(&mut all),
    );
    play(
        "a copy when ready and a later repeat",
        outcome,
        &format!(
            "key; party 3 not copied: {BOTH_COMPLAIN}; in the next period party 1 stops (OwnEntryChanged)"
        ),
    );
    // Party 3 was also copied before the commit point. A later repeat at party 1 gives the last tags on the failure.
    let opens = |draw: Option<Draw>| {
        let mut branch = Branch {
            running: early.running.iter().map(|(i, p)| (*i, p.copy())).collect(),
            wire: vec![],
            ..early
        };
        if let Some(mut good) = draw.and_then(|draw| Branch::starts(&w, record, &[(0, draw)])) {
            good.step(record, |_| {}).unwrap();
            branch.running.extend(good.running);
        }
        let share = shown(record, branch, 2).and_then(|x| unmasked(&on, record, 2, &x));
        key(w.forges_from(&on, &Vec::from_iter(share.map(|x| (3, x))), &[1]))
    };
    let outcome =
        format!("{}; no repeat {}; a new draw {}", opens(Some(OLD)), opens(None), opens(Some(life(3))));
    play("a later repeat of the good party", outcome, "key; no repeat no key; a new draw no key");
}

#[test]
fn restored_disks() {
    let (w, on) = bed(3, 3, 6);
    let backups = [0, 1, 2].map(|i| w.backup(i));
    w.corrupt(0);
    let early = (1, w.inside(0).share.unwrap().mod_p.to_vec());
    let moving = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..6), 3);
    assert!(matches!(run(&w, &moving, &[OLD; 6], &mut |_, _| {}).end, End::Key(..)));
    (0..3).for_each(|i| w.write_disk(i, None));
    w.approve(&[0, 1, 2], &framed(b"one"));
    let signs = || {
        let mut ran = run(&w, &session(&w, &on, 8), &[life(2); 3], &mut |_, _| {});
        let End::Batch(batch) = &mut ran.end else { return false };
        let left = batch.left();
        let made = sign(&mut ran.processes, batch, &left, b"one").signatures;
        made.first().is_some_and(|sig| stock::verifies(on.key.bytes(), b"", b"one", sig))
    };
    // Machine 0 was read before the move, and machine 1 is read after the erasure.
    w.corrupt(1);
    let read = || {
        let late = w.inside(1).share.map(|share| (2, share.mod_p.to_vec()));
        key(w.forges_from(&on, &Vec::from_iter([early.clone()].into_iter().chain(late)), &[]))
    };
    let erased = (signs(), read());
    (0..3).for_each(|i| w.restore(i, &backups[i]));
    let outcome =
        format!("erased: signs {}, {}; restored: signs {}, {}", erased.0, erased.1, signs(), read());
    play("disks of the old committee", outcome, "erased: signs false, no key; restored: signs true, key");
}

#[test]
fn two_points_finish_a_signature() {
    let (w, on) = bed(3, 5, 5);
    w.corrupt(1);
    w.approve(&[0, 2, 3, 4], &framed(b"one"));
    let mut ran = batch(&w, &on, 8, OLD);
    let (End::Batch(first), mut answers) = (&mut ran.end, Vec::new()) else { unreachable!() };
    // The reply to round 5 comes whole to places 0 and 1 alone, so the others send no share of a response.
    let mut cheat = |rounds: &[Round], at: At| match (at, rounds.len()) {
        (At::Reply(reply), 5) => (2..5).for_each(|i| reply.private[i].clear()),
        (At::Answers(got, _), 5) => answers = got.to_vec(),
        _ => {}
    };
    let left = first.left();
    let cut = phase(&mut ran.processes, first, &left, &framed(b"one"), &mut cheat);
    let sent = Vec::from_iter(answers.iter().flatten().map(|m| read_values(m)));
    let [two, one] = [2, 1].map(|points| online::assembled(&on, &ran.record, &cut, &sent[..points]));
    let outcome = format!("{} of 5 answer; signatures from two points {two}, from one {one}", sent.len());
    play(
        "a phase that most signers do not finish",
        outcome,
        "2 of 5 answer; signatures from two points 3, from one 0",
    );
}

/// The key less its mask as a batch opened it, and the sum on the output values mod P that its check opened.
fn opened(record: &Record) -> [Vec<Fp>; 2] {
    let group = &record.session.task.group;
    let sums = group.olds().into_iter().map(|i| values(&record.rounds[15].entry(0, i), 0, 8));
    let loaded = group.olds().into_iter().map(|i| record.loaded(i));
    [Vec::from_iter(loaded), Vec::from_iter(sums)].map(|rows| through(&group.old, &rows, 0))
}

/// How many parties refuse the list of round 16, if the coordinator hands it on untested.
fn refusing(ran: &mut Ran) -> usize {
    let (task, round) = (&ran.record.session.task, &ran.record.rounds[15]);
    let (inner, mut view) = (round.relay(&round.sent, true).unwrap(), round.view);
    let outer = wrap(task, &round.group, 16, inner, &round.wire, &mut view);
    let refuses = |(i, p): (usize, &mut Process)| p.round(&outer.to(i)) == Err(Abort::Inconsistent);
    ran.processes.iter_mut().enumerate().map(refuses).filter(|&x| x).count()
}

#[test]
fn dealt_messages_move_unseen() {
    let moves =
        "4 values of the key less its mask move, 8 of the sum, it signs; off by one, 7 parties refuse";
    let last = "0 values of the key less its mask move, 2 of the sum, it signs; off by one, 5 parties refuse";
    for (t, sealed, full, as_built) in [
        (5, false, true, "no move fits"),
        (5, false, false, last),
        (7, false, true, moves),
        (7, true, true, moves),
    ] {
        let ((mut w, on), (mut twin, _)) = (bed(t, t, t), bed(t, t, t));
        (w.sealed, twin.sealed) = (sealed, sealed);
        let (session, f) = (session(&w, &on, 4), on.committee.f());
        w.approve(&session.machines, &framed(b"one"));
        // The judge compares with a second world with the same seeds and no lie.
        let truth = batch(&twin, &on, 4, OLD).record;
        // The first whole dealing of the mask of the key has f + 1 outputs. The last at T = 5 has two, which are blinds.
        let field = &truth.rounds[1].fields[1];
        let (dealing, outputs) =
            if full { ((8 * COORDINATES).div_ceil(f + 1), f + 1) } else { (field.entry[0][0].count - 1, 2) };
        // One unknown for each piece of the dealing. Each output must move on a polynomial of degree f.
        let pieces = Vec::from_iter((0..t).flat_map(|j| field.sources(j).into_iter().map(move |i| (i, j))));
        let nodes = numbers::<Fp>(&Vec::from_iter(1..=f as u8 + 1));
        let misfit = |(x, h): (i64, usize)| {
            let weights = lagrange(&nodes, Fp::from_i64(x));
            let less = |j: usize| weights.get(j).copied().unwrap_or(-Fp::small((j as i64 + 1 == x).into()));
            let row = pieces.iter().map(|&(i, j)| Fp::from_i64(i as i64 + 1).pow(h as u64) * less(j));
            Vec::from_iter(row.chain([Fp::ZERO]))
        };
        let rows = (0..outputs).flat_map(|h| (f as i64 + 2..=t as i64).map(move |x| (x, h)));
        let mut rows = Vec::from_iter(rows.map(misfit));
        let (rank, name) = (solve(rows.clone()).0, format!("T = {t}, {outputs} outputs, sealed {sealed}"));
        for fixed in 0..pieces.len() - rank {
            rows.push((0..=pieces.len()).map(|k| Fp::from_i64(fixed as i64 + 2).pow(k as u64)).collect());
        }
        let Some(by) = solve(rows).1.filter(|_| rank < pieces.len()) else {
            play(&format!("a moved dealing, {name}"), "no move fits", as_built);
            continue;
        };
        let moved = |off: Fp, draw| {
            let mut cheat = |record: &Record, at: At| {
                let (At::Reply(reply), 2) = (at, record.rounds.len()) else { return };
                let plain = &record.rounds[1].fields[0];
                for (k, &(i, j)) in pieces.iter().enumerate() {
                    let s = field.sources(j).iter().position(|&other| other == i).unwrap();
                    let start = len(&plain.entry[0]) * plain.sources(j).len() + len(&field.entry[0]) * s;
                    let e = by[k] + if k == 0 { off } else { Fp::ZERO };
                    add(&mut reply.private[j], start, field.entry[0][0].count, &[(dealing, e)]);
                }
            };
            run(&w, &session, &vec![draw; t], &mut cheat)
        };
        let (mut ran, off) = (moved(Fp::ZERO, OLD), refusing(&mut moved(Fp::ONE, life(2))));
        let End::Batch(batch) = &mut ran.end else { panic!("{}", ran.end.told()) };
        let left = batch.left();
        let made = sign(&mut ran.processes, batch, &left, b"one").signatures;
        let signs = made.first().is_some_and(|sig| stock::verifies(on.key.bytes(), b"", b"one", sig));
        let ([a, b], [c, d]) = (opened(&ran.record), opened(&truth));
        let [x, y] = [minus(&a, &c), minus(&b, &d)].map(|by| by.iter().filter(|&&x| x != Fp::ZERO).count());
        let signs = if signs { "signs" } else { "does not sign" };
        let outcome = format!(
            "{x} values of the key less its mask move, {y} of the sum, it {signs}; off by one, {off} parties refuse"
        );
        play(&format!("a moved dealing, {name}"), outcome, as_built);
    }
}
