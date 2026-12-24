//! Runs after the message, beside copies that were taken after the pass of a batch. The holders run set-ups, key
//! generation and batches. Cheaters, if there are any, are the first holders. No play reads a true value to pick an
//! attempt or a message.
mod kit;
#[path = "runs/net.rs"]
mod net;
use kit::common::replay::{minus, plus};
use kit::common::standard::{self, End as Pass};
use kit::{gap, report, signs};
use mldsa::ring;
use net::*;
use seed_engine::program::members;
use seed_engine::{Abort, Set, fp, hash, rule, wire};
use yedoma::Party;
use yedoma::items::Name;
use yedoma::party::digests;
use yedoma::profile::{G, Profile};
use yedoma::sealed::{SEAL_LOW, Seals};
use yedoma::sign::{Facts, PARTS, Stage};

const ALL_ROUNDS: usize = usize::MAX;

fn prepared(p: &Profile, seed: u64, batches: usize, attempts: usize, gates: usize) -> (Net, Vec<Party>) {
    let mut net = Net::new(p, seed);
    let mut all = net.start();
    (0..batches).for_each(|_| net.batch(&mut all, &order(p, attempts, gates, |a| a)));
    (net, all)
}

fn flat(f: usize) -> Profile {
    Profile { n: 3 * f + 1, m: 3 * f + 1, t: 3 * f + 1, flat: true, ..Profile::least(f) }
}

fn first(count: usize) -> Set {
    (1 << count) - 1
}

/// The replies to Fetch in the last slot of each part, which is empty and reads the places (h, 0): attempt, part, place
/// and value.
type Fetched = Vec<(usize, usize, usize, u32)>;

fn last_slots(run: &Run, out: &mut Fetched) {
    for (a, t) in run.script.tries.iter().enumerate() {
        for (part, kind) in PARTS.into_iter().enumerate() {
            let (shape, y) = (kind.shape(), t.parts[part].fetched.first().and_then(|&w| run.fetched(w)));
            let rows = y.iter().flat_map(|y| y.chunks(shape.slots).enumerate());
            out.extend(rows.map(|(h, row)| (a, part, h << shape.inner, row[shape.slots - 1])));
        }
    }
}

/// An attempt signs. Then all but one good party are resumed, beside f cheaters, or all are resumed and none is corrupt.
/// A second message is asked on the attempt. The recorded messages of a party that refuses stand for its new ones, and
/// all marks are told as zero. The coordinator reads sums alone. The outcome for each good party: refusals at the start, the ends of the honest copies,
/// and the key from two signatures.
type Second = (Vec<(usize, Abort)>, Vec<Abort>, bool);

fn second_run(p: &Profile, good: &[Option<usize>]) -> Vec<Second> {
    let (net, mut all) = prepared(p, 1, 1, 24, 10);
    let (ready, gates, mut gate) = (net.ready(), net.gates(), 0);
    let mut sign = |a: &(Name, Facts)| {
        let one = Run::whole(&net, &mut all, &net.call(b"one", &[*a], gates[gate]));
        gate += one.spent as usize;
        Some((*a, one.signature(b"one")?, one.sent))
    };
    let (a, sig, old) = ready.iter().find_map(&mut sign).expect("an attempt signs");
    let mut again = |good: &Option<usize>| {
        let mut now = net.start();
        net.resume(&mut now, first(p.n) & !good.map_or(0, |j| 1 << j));
        if let Some(j) = *good {
            std::mem::swap(&mut now[j], &mut all[j]);
            net.corrupt(&mut now, first(p.f));
        }
        let mut two = Run::new(&net, &net.call(b"two", &[a], gates[gate]));
        two.ask(&mut now, first(p.t), Some(&old));
        let refused = two.refused.clone();
        two.answer(&mut truth);
        two.go(&mut now, first(p.t), ALL_ROUNDS, Some(&old), &mut |run| run.no_marks());
        let mut ends: Vec<_> = two.refused[refused.len()..].iter().map(|x| x.1).collect();
        ends.dedup();
        let found = two.signature(b"two").and_then(|other| from_signatures(&sig, &other));
        (refused, ends, found.is_some_and(|s| signs(net.group(), &s)))
    };
    good.iter().map(&mut again).collect()
}

#[test]
fn one_good_party_of_a_fixed_set_stops_a_second_run() {
    let plain = [1, 2, 4].into_iter().flat_map(|f| [Profile::least(f), flat(f)]);
    for p in plain.chain([Profile::least(1).under(Seals::All), flat(1).under(Seals::All)]) {
        let stopped = |j| (vec![(j, Abort::Used)], vec![Abort::Test], false);
        let form = if p.sealed() { "sealed" } else { "plain" };
        report(
            &format!("a second run among {}, {form}: a good helper, a good approver, all copied", p.n),
            second_run(&p, &[Some(p.n - 1), Some(p.f), None]),
            vec![stopped(p.n - 1), stopped(p.f), (vec![], vec![], true)],
        );
    }
}

/// All start again on old bytes or on new ones, and sign another message. A reader of signatures tries all pairs. The
/// outcome: attempts, signatures on the first message and on the second, and pairs that give the key.
fn two_signatures(p: &Profile, batches: usize, old_bytes: bool) -> [usize; 4] {
    let (mut net, mut all) = prepared(p, 2, batches, 64, 24);
    let sets = (first(p.t), first(p.approvers));
    let one = sign_each(&net, &mut all, sets, b"one", &mut 0);
    if old_bytes {
        net.resume(&mut all, first(p.n));
    } else {
        all = net.start();
        (0..batches).for_each(|_| net.batch(&mut all, &order(p, 64, 24, |a| a)));
        net.batches.drain(..batches);
    }
    let two = sign_each(&net, &mut all, sets, b"two", &mut 0);
    let count = |x: &[Option<Vec<u8>>]| x.iter().flatten().count();
    [one.len(), count(&one), count(&two), keys_from(net.group(), &one, &two)]
}

#[test]
fn two_signatures_on_one_attempt_give_the_key_to_anyone() {
    let p = Profile::least(1);
    report("all three start again on old bytes", two_signatures(&p, 4, true), [256, 51, 50, 47]);
    report("control, new bytes", two_signatures(&p, 4, false), [256, 51, 54, 0]);
}

#[test]
fn the_same_in_the_sealed_form_and_on_slots() {
    let (sealed, packed) = (Profile::least(1).under(Seals::All), Profile::packed(1));
    report(
        "sealed form, all three start again on old bytes",
        two_signatures(&sealed, 1, true),
        [64, 14, 14, 13],
    );
    report("control, sealed form, new bytes", two_signatures(&sealed, 1, false), [64, 14, 10, 0]);
    report("on slots, all four start again on old bytes", two_signatures(&packed, 1, true), [64, 12, 13, 12]);
}

/// The same values as last_slots, from the terms of the senders in who alone. Among 3f + 1 these are enough points of
/// a form of degree 2f. The reader holds the pair keys among the holders in known, and takes their pads off.
fn last_slots_of(net: &Net, run: &Run, who: Set, known: Set, out: &mut Fetched) {
    let (shape, r, all) = (PARTS[0].shape(), run.script.done() + 1, first(net.made.p.n));
    let Some(&w) = run.script.tries[0].parts[0].fetched.first() else { return };
    let (place, count) = (run.plan.place_of(w), run.plan.count(w));
    if run.plan.round(place) != r {
        return;
    }
    let view = if net.limits.engine & rule::ROUND_VIEW == 0 { run.view } else { run.name };
    let term = |j: usize| {
        let mut x = values(&run.sent.last().unwrap()[j][run.plan.sent_at(place, j)], count, 10);
        for l in members(known & !(1 << j)) {
            // The pads of Shift on K and on F come first in this round.
            let (keys, ends, mut pad) =
                (&net.made.keys[l], [j.min(l) as u8, j.max(l) as u8], vec![0; 32 + count]);
            let parts: [&[u8]; 4] = [&keys.name, &ends, &[r as u8, 0], &view];
            fp::residues(&mut hash::prf(&keys.pair_key(j), "seed-engine/pad", &parts), &mut pad);
            let off = |(x, &y): (&mut u32, &u32)| *x = if j < l { fp::sub(*x, y) } else { fp::add(*x, y) };
            x.iter_mut().zip(&pad[32..]).for_each(off);
        }
        x
    };
    let weight = |j| fp::mul(fp::lagrange_at(who, j, 0), fp::inverse(fp::lagrange_at(all, j, 0)));
    let terms: Vec<_> = members(who).into_iter().map(|j| (weight(j), term(j))).collect();
    let sum = |l: usize| terms.iter().fold(0, |s, x| fp::add(s, fp::mul(x.0, x.1[l])));
    out.extend((0..shape.rows()).map(|h| (0, 0, h << shape.inner, sum((h + 1) * shape.slots - 1))));
}

/// One approved message and no release. Each view takes false tops and zero marks up to Fetch, on all attempts, ten to
/// a run. All but the good parties are resumed for each further view, known goes to last_slots_of, and off holds the
/// rules that all leave out. The outcome: resumptions and pairs of an attempt and a resumption at which the key fell, and true differences among
/// those read.
fn by_fetch(
    p: &Profile,
    attempts: usize,
    parts: &[usize],
    (good, known): (Set, Set),
    off: u64,
) -> (Option<[usize; 2]>, [usize; 2]) {
    let (mut net, mut all) = prepared(p, 3, 1, attempts, 1);
    net.limits.engine = off;
    all.iter_mut().for_each(|x| x.set_limits(net.limits));
    let (ready, gate, key) = (net.ready(), net.gates()[0], net.made.secret());
    let (mut system, mut old, mut right) = (System::new(net.group()), Vec::new(), 0);
    for view in 0..=64 {
        if view > 0 {
            net.resume(&mut all, first(p.n) & !good);
        }
        for (k, some) in ready.chunks(10).enumerate() {
            let (mut run, mut got) = (Run::new(&net, &net.call(b"approved", some, gate)), Vec::new());
            let (rounds, sent) = (if p.flat { 4 } else { 5 }, old.get(k).map(|x: &(Run, Fetched)| &x.0.sent));
            run.go(&mut all, first(p.t), rounds, sent, &mut |run| {
                if good == 0 {
                    last_slots(run, &mut got);
                } else {
                    last_slots_of(&net, run, first(p.n) & !good, known, &mut got);
                }
                run.other_top_and_no_marks((100 * view + k) as u64);
            });
            close(&mut all);
            let Some((base, before)) = old.get(k) else {
                old.push((run, got));
                continue;
            };
            for a in 0..some.len() {
                let d = gap(&run.script.tries[a].c, &base.script.tries[a].c);
                for (x, y) in got.iter().zip(before).filter(|x| x.0.0 == a && parts.contains(&x.0.1)) {
                    system.shift(&d, x.1, x.2, fp::sub(x.3, y.3));
                    right += (fp::sub(x.3, y.3) == true_shift(&key, &d, x.1, x.2)) as usize;
                }
                if let Some(s) = system.solved() {
                    let at = [view, (view - 1) * ready.len() + 10 * k + a + 1];
                    return (signs(net.group(), &s).then_some(at), [right, system.given]);
                }
            }
        }
    }
    (None, [right, system.given])
}

#[test]
fn replies_to_fetch_give_the_key_to_the_coordinator() {
    for p in [Profile::least(1), Profile::least(2)] {
        let play = |how: &str, attempts, parts: &[usize], expected| {
            let what = format!("Fetch among {}, all copied, {how}", p.n);
            report(&what, by_fetch(&p, attempts, parts, (0, 0), 0), expected)
        };
        play("one attempt, part w", 1, &[0], (Some([54, 54]), [1296; 2]));
        play("one attempt, all parts", 1, &[0, 1, 2], (Some([20, 20]), [1280; 2]));
        play("20 attempts, all parts", 20, &[0, 1, 2], (Some([1, 20]), [1280; 2]));
    }
}

/// The reader gets more than f cheaters hold: all pair keys among the parties that are not good.
#[test]
fn pads_toward_one_good_party_hide_the_terms_of_fetch() {
    for p in [flat(1), flat(2)] {
        let (good, key) = (1 << (p.n - 1), (Some([54, 54]), [1296; 2]));
        let play = |how: &str, known, off, expected| {
            let what = format!("Fetch among {}, all copied but one, single terms, {how}", p.n);
            report(&what, by_fetch(&p, 1, &[0], (good, known), off), expected)
        };
        play("pads among the others taken off", first(p.n - 1), 0, (None, [2, 1296]));
        play("the same, with a read of the good party's pair keys", first(p.n), 0, key);
        play("the same with no such read, if pads read no view", first(p.n - 1), rule::ROUND_VIEW, key);
    }
}

/// The cheaters and one honest approver alone get a request on a first message, for each attempt, and answer up to
/// Top. Then the processes of resumed are resumed, and all run on a second message. It gives both runs on the first
/// attempt that signs to judge, or the first refusal.
fn early_top<T>(
    p: &Profile,
    resumed: Set,
    judge: impl Fn(&Net, &Name, &Run, &Run) -> T,
) -> Result<T, (usize, Abort)> {
    let (net, mut all) = prepared(p, 4, 1, 24, 10);
    let (ready, gates, mut early, mut gate) = (net.ready(), net.gates(), Vec::new(), 0);
    for a in &ready {
        let mut run = Run::new(&net, &net.call(b"first", &[*a], gates[0]));
        run.go(&mut all, first(p.f + 1), 1, None, &mut truth);
        close(&mut all);
        early.push(run);
    }
    net.resume(&mut all, resumed);
    for (a, one) in ready.iter().zip(&early) {
        let two = Run::whole(&net, &mut all, &net.call(b"second", &[*a], gates[gate]));
        two.refused.first().map_or(Ok(()), |x| Err(*x))?;
        gate += two.spent as usize;
        if two.signature(b"second").is_some() {
            return Ok(judge(&net, &a.0, one, &two));
        }
    }
    panic!("no attempt signs")
}

/// The outcome: bits of w_1 in pieces that showed whole ahead of the signature.
#[test]
fn top_from_the_approvers_opens_before_the_message_is_bound() {
    for (f, piece) in [(1, 2048), (2, 1224), (4, 680)] {
        let (p, x) = (Profile::least(f), first(f + 1));
        let play = |how: &str, p: Profile, resumed, expected| {
            let shown = early_top(&p, resumed, |_, _, one, two| same_top(one, two));
            report(&format!("Top among {}, {how}", p.n), shown, expected)
        };
        play("one approver copied", p, x, Ok(6144));
        play("the same, in pieces after a round of approval", Profile { approval: true, ..p }, x, Ok(piece));
        play("control, no copy", p, first(f), Err((f, Abort::Used)));
    }
}

/// Among three that all send Top, holder 0 takes the pads under the keys of these holders off the term of holder 1, and
/// solves for w_1 with its own points. It gives the count of true bits among 6,144.
fn from_one_term(net: &Net, name: &Name, one: &Run, two: &Run, known: &[usize]) -> u32 {
    let (e, mut bits) = (net.terms().small(), one.sent[0][1].clone());
    for &l in known {
        let (keys, ends, mut pad) = (&net.made.keys[l], [l.min(1) as u8, l.max(1) as u8], vec![0; 768]);
        let parts: [&[u8]; 4] = [&keys.name, &ends, &[1, 0], &one.name];
        hash::prf(&keys.pair_key(1), "seed-engine/pad", &parts).squeeze(&mut pad);
        bits.iter_mut().zip(pad).for_each(|(x, y)| *x ^= y);
    }
    // The point of holder 1 is (1 + z) w + z x for the point x of holder 0, and its term is the first coordinate of L_1
    // times this point.
    let (cheater, weight, mut own) = (net.copy(0), e.lagrange(0b111, 1), vec![0; 2 * 96]);
    assert_eq!(e.mul(weight, 3) & 1, 1);
    e.add_scaled(&mut own, &cheater.attempt(name).unwrap().0.w1[0], 96, e.mul(weight, 2));
    let (term, truth) =
        (wire::take_bits(&bits, 6144).unwrap(), two.relay.public_bits(two.script.tries[0].top[0]));
    (0..96).map(|i| (term[i] ^ own[i] ^ truth[i]).count_zeros()).sum()
}

#[test]
fn top_from_all_stays_under_the_pad_toward_a_good_party() {
    let p = Profile::least(1);
    for (form, p, half) in
        [("all approve", Profile { approvers: 3, ..p }, 3013), ("sealed form", p.under(Seals::All), 3066)]
    {
        let both = |net: &Net, name: &Name, one: &Run, two: &Run| {
            [&[0][..], &[0, 2]].map(|known| from_one_term(net, name, one, two, known))
        };
        let what = format!("Top from all three, {form}: true bits, and with a read of the third store");
        report(&what, early_top(&p, 0b11, both), Ok([half, 6144]));
    }
}

/// The first T holders sign. Then the cheaters and some honest holders are resumed, and a second set, which meets the
/// first in 2T - M holders, is asked to sign another message on the same attempts. The outcome: whether two signatures
/// give the key, and the first refusal.
fn two_sets(p: &Profile, cheaters: usize, hits: usize) -> (bool, Option<(usize, Abort)>) {
    let (net, mut all) = prepared(p, 5, 1, 20, 16);
    let (ready, gates, mut gate) = (net.ready(), net.gates(), 0);
    let (online, approvers) = (first(2 * p.t - p.m) | first(p.m) & !first(p.t), first(p.f + 1));
    let one = sign_each(&net, &mut all, (first(p.t), approvers), b"one", &mut gate);
    net.resume(&mut all, first(cheaters + hits));
    net.corrupt(&mut all, first(cheaters));
    let mut refused = None;
    for (a, sig) in ready.iter().zip(&one).filter_map(|x| Some((x.0, x.1.as_ref()?))) {
        let mut two = Run::new(&net, &Call { online, approvers, ..net.call(b"two", &[*a], gates[gate]) });
        two.go(&mut all, online, ALL_ROUNDS, None, &mut |run| run.no_marks());
        close(&mut all);
        (gate, refused) = (gate + 1, refused.or(two.refused.first().copied()));
        if let Some(s) = two.signature(b"two").and_then(|other| from_signatures(sig, &other)) {
            return (signs(net.group(), &s), refused);
        }
    }
    (false, refused)
}

#[test]
fn two_free_sets_meet_in_cheaters_and_copies() {
    let four = Profile { n: 4, m: 4, t: 3, fixed: false, ..Profile::least(1) };
    let six = Profile { n: 6, m: 6, t: 5, fixed: false, ..Profile::least(2) };
    report("3 of 4, one cheater, one copy", two_sets(&four, 1, 1), (true, None));
    report("3 of 4, no cheater, two copies", two_sets(&four, 0, 2), (true, None));
    report("control, 3 of 4, no copy", two_sets(&four, 1, 0), (false, Some((1, Abort::Used))));
    report("5 of 6, two cheaters, two copies", two_sets(&six, 2, 2), (true, None));
    report("control, 5 of 6, one copy", two_sets(&six, 2, 1), (false, Some((3, Abort::Used))));
    report("control, 5 of 6, no copy", two_sets(&six, 2, 0), (false, Some((2, Abort::Used))));
}

/// Among 3f + 1 the marks on K and F open beside check 1. The coordinator hides a mark, and only the first panel gets
/// this reply and sends its piece of Low. Then the processes of resumed are resumed, and another attempt signs with the
/// same gate, which shows the gate. The outcome: how the standard ends the first attempt, and the places of its low part
/// that show, or the first refusal. off holds the rules that all leave out.
fn gate_twice(p: &Profile, resumed: Set, off: u64) -> (Pass, Result<usize, (usize, Abort)>) {
    let (mut net, mut all) = prepared(p, 6, 1, 40, 12);
    net.limits.without = off;
    all.iter_mut().for_each(|x| x.set_limits(net.limits));
    let (ready, gates, g, panel, mut next) = (net.ready(), net.gates(), net.group(), first(p.f + 1), 0);
    let nonces: Vec<_> = ready.iter().map(|a| net.nonce(&all, &a.0)).collect();
    let hide = |a: &(Name, Facts)| {
        let (mut run, mut marked) = (Run::new(&net, &net.call(b"one", &[*a], gates[next])), false);
        run.go(&mut all, first(p.t), 4, None, &mut truth);
        run.go(&mut all, first(p.t), 5, None, &mut |run| {
            marked = run.marked();
            run.no_marks();
        });
        if marked {
            run.ask(&mut all, panel, None);
        }
        close(&mut all);
        next += (run.spent && !marked) as usize;
        marked.then_some(run)
    };
    let (at, one) = ready.iter().map(hide).enumerate().find_map(|x| Some((x.0, x.1?))).unwrap();
    let (place, sent) = (one.plan.place_of_public(one.script.pieces[0]), one.unsealed());
    let count = yedoma::sign::cut(1536, 1, p.t);
    let term = |j: usize| values(&sent[j][one.plan.sent_at(place, j)], count, 23);
    let add = |s: Vec<u32>, j| plus(&s, &term(j).iter().map(|x| x % mldsa::Q).collect::<Vec<_>>());
    let v1 = members(panel).into_iter().fold(vec![0; count], add);
    let truth = standard::pass(&net.made.secret(), &digests(g, b"", b"one").unwrap().0, &nonces[at], 55);
    net.resume(&mut all, resumed);
    for a in &ready[at + 1..] {
        let two = Run::whole(&net, &mut all, &net.call(b"two", &[*a], gates[next]));
        if let Some(x) = two.refused.first() {
            return (truth.end, Err(*x));
        }
        if two.signature(b"two").is_some() {
            let (t, mut w) = (&two.script.tries[0], [[0; 256]; 6]);
            g.a.times(two.first(Stage::Release).unwrap().as_chunks().0, &mut w);
            (0..6).for_each(|i| ring::sub_assign(&mut w[i], &ring::multiply(&t.c, &g.t[i])));
            let high: Vec<_> = t.w1.as_flattened().iter().map(|x| G / 2 + G * x).collect();
            let mask = minus(two.first(Stage::Low).unwrap(), &minus(&high, w.as_flattened()));
            return (truth.end, Ok(minus(&v1, &mask).iter().zip(&truth.u).filter(|x| x.0 == x.1).count()));
        }
    }
    panic!("no attempt signs")
}

#[test]
fn a_gate_that_is_marked_at_low_serves_twice() {
    for (f, piece) in [(1, 384), (2, 216)] {
        let (p, x) = (flat(f), first(f + 1));
        let play = |how: &str, p: Profile, resumed, off, expected| {
            report(&format!("a gate among {}, {how}", p.t), gate_twice(&p, resumed, off), (Pass::Z, expected))
        };
        play("one copy", p, x, 0, Ok(piece));
        play("control, no copy", p, first(f), 0, Err((f, Abort::Used)));
        play("control, sealed form", p.under(Seals::All), x, 0, Ok(0));
        play("sealed form with no seal on Low", p.under(Seals::All), x, SEAL_LOW, Ok(piece));
    }
}

/// What happens to the attempts of a batch, with nobody corrupt and no copy.
#[derive(Clone, Copy, PartialEq)]
enum Move {
    None,
    /// Requests on a message that nobody approved go to the helper first.
    Helper,
    /// The helper gets no message.
    Absent,
    /// The callers of the approvers take their approval back after the first signature.
    Withdrawn,
    /// Marks on w are hidden, and then a mark on K is told.
    Mark,
    /// All marks are hidden.
    Hide,
    /// A value outside the range is told at Low.
    Low,
}

/// Two approvers with one approval and one helper, on a batch of 32 attempts and 12 gates. The outcome: attempts that
/// the standard signs, distinct signatures, and the parts K, gates and attempts that the helper holds at the end, or
/// right after the requests to it; then the reasons for which parties stopped, where a run that closes on a mark or a
/// count gives Test, and whether a Verdict came on a false reply.
fn spend(how: Move) -> ([usize; 5], Vec<Abort>, bool) {
    let p = Profile::least(1);
    let (net, mut all) = prepared(&p, 7, 1, 32, 12);
    let (ready, gates, key) = (net.ready(), net.gates(), net.made.secret());
    let mu = digests(net.group(), b"", b"approved").unwrap().0;
    let good = |a: &&(Name, Facts)| kit::signed(&standard::pass(&key, &mu, &net.nonce(&all, &a.0), 55).end);
    let (due, mut signatures, mut why, mut gate, mut judged) =
        (ready.iter().filter(good).count(), Vec::new(), Vec::new(), 0, false);
    for some in ready.chunks(16).filter(|_| how == Move::Helper) {
        Run::new(&net, &net.call(b"not approved", some, gates[0])).ask(&mut all, 0b100, None);
    }
    close(&mut all);
    let (call, early) = (net.call(b"approved", &[], gates[0]), all[2].held());
    for a in &ready {
        let call = Call { attempts: vec![*a], gates: vec![gates[gate]], ..call.clone() };
        let (mut run, mut lied) = (Run::new(&net, &call), false);
        run.withdrawn = if how == Move::Withdrawn && !signatures.is_empty() { 0b11 } else { 0 };
        let set = if how == Move::Absent { 0b11 } else { 0b111 };
        run.go(&mut all, set, ALL_ROUNDS, None, &mut |run| {
            let r = run.script.done() + 1;
            judged |= lied && !run.plan.verdict_at(r, 0).is_empty();
            if how == Move::Hide || (how == Move::Mark && run.script.stage == Stage::Mark(0)) {
                lied |= run.marked();
                run.no_marks();
            }
            if how == Move::Mark && run.script.stage == Stage::Mark(1) {
                let (mark, mut bits) = (run.script.tries[0].parts[1].mark.unwrap(), vec![0; 17]);
                (bits[0], lied) = (1, true);
                run.tell(mark, bits, 1);
            }
            if how == Move::Low && run.script.stage == Stage::Low {
                let piece = run.script.pieces[0];
                run.tell(piece, vec![0; run.relay.public_residues(piece).len()], 23);
                lied = true;
            }
        });
        if run.end == End::Closed {
            run.hand_over(&mut all, set);
        }
        why.extend(run.refused.iter().map(|x| x.1));
        close(&mut all);
        gate += (run.spent && gate < 11) as usize;
        signatures.extend(run.signature(b"approved"));
    }
    why.sort_by_key(|x| *x as u8);
    why.dedup();
    signatures.sort();
    signatures.dedup();
    let [parts, gates, attempts] = if how == Move::Helper { early } else { all[2].held() };
    ([due, signatures.len(), parts, gates, attempts], why, judged)
}

#[test]
fn the_coordinator_alone_spends_attempts_parts_and_gates() {
    let play = |what: &str, how, expected| report(what, spend(how), expected);
    play(
        "one approval, honest runs on all attempts",
        Move::None,
        ([4, 4, 26, 8, 0], vec![Abort::Test], false),
    );
    play("requests to the helper", Move::Helper, ([4, 0, 32, 12, 0], vec![Abort::Used, Abort::Test], false));
    play("the helper is absent", Move::Absent, ([4, 0, 32, 12, 32], vec![Abort::Test], false));
    play(
        "the approval is taken back after one signature",
        Move::Withdrawn,
        ([4, 1, 30, 11, 0], vec![Abort::Order, Abort::Test], false),
    );
    play("no marks on w, false marks on K", Move::Mark, ([4, 0, 0, 12, 0], vec![Abort::Test], false));
    play("a false value at Low", Move::Low, ([4, 0, 26, 8, 0], vec![Abort::Test], false));
    play(
        "control, hidden marks meet a check",
        Move::Hide,
        ([4, 1, 20, 0, 20], vec![Abort::Used, Abort::Test], true),
    );
}

/// The last replies of a key generation among three. The outcome: the end of each holder.
#[test]
fn the_coordinator_gives_the_pass_of_key_generation_to_one_holder() {
    let p = Profile::least(1);
    let up = kit::SetUp::new(&p, harness::seed::Seeds::Run(8));
    let ends = |lies: bool| {
        let mut lie = |host: &yedoma::keygen::Host, round: usize, replies: &mut Vec<Vec<u8>>| {
            if lies && round == host.layout().0.rounds() + 2 {
                replies[1..].iter_mut().for_each(|x| x[0] ^= 1);
            }
        };
        let (m, seeds) = (&mut harness::Meter::new(3), harness::seed::Seeds::Run(8));
        let record = kit::record(&up.terms, up.keys[0].origin());
        let all =
            kit::common::keys::generate_with(m, &[p; 3], (&up.keys, &record), seeds, 0, 0, &mut lie).unwrap();
        all.into_iter().map(|x| x.map(drop)).collect::<Vec<_>>()
    };
    report(
        "false sums of Verdict to two holders",
        ends(true),
        vec![Ok(()), Err(Abort::Test), Err(Abort::Test)],
    );
    report("control, true sums", ends(false), vec![Ok(()); 3]);
}
