//! Copies and repeats in the lists of Frazil, on generated keys and real batches (security/randomness-seeds.md, the
//! rows on lists and on hits, and section 11 of specs/frazil.md).
//!
//! No rule of the crate is left out at an honest party. A copy is a new process on the stored forms of a holder, which
//! is given the old bytes for its salt and the recorded messages, so that it stands where the first process stood.
//! The adversary is the coordinator, with its record and the stores of the cheaters. A key counts if it signs a new
//! message for the stock verifiers. Counts are those of linear algebra or of least squares.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
#[path = "lists/rig.rs"]
mod rig;

use attacks_frazil::{each, forges, outcome};
use common::play::Play;
use common::{Fail, World};
use frazil::coordinator::{entry, response, xor};
use frazil::key::Group;
use frazil::profile::Profile;
use frazil::sealed::Guards;
use frazil::{Abort, garble, view};
use harness::Meter;
use harness::seed::fixed;
use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use rig::*;
use seed_engine::program::members;
use seed_engine::{Set, large, wire};

const SMALL: [Cell; 3] = [(3, 3, 1), (3, 4, 1), (5, 7, 2)];
const LARGE: [Cell; 5] = [(5, 5, 2), (7, 10, 3), (9, 9, 4), (9, 13, 4), (13, 13, 6)];

/// T - f resumptions, and the approvals that they take.
fn resumed(w: &mut World, run: (&Record, &Seen), who: (usize, &[usize]), event: Event) -> (Vec<Gap>, usize) {
    let mut approvals = 0;
    let gaps = (0..w.p.lanes() as u64).map(|i| resume(w, run, who, (event, i), &mut approvals)).collect();
    (gaps, approvals)
}

/// One copy from the pass answers released lists of its batch, each on a false coin, until the gaps are enough.
fn on_lists(
    w: &World,
    (r, all): (&Record, &[Seen]),
    who: (usize, &[usize]),
    enough: impl Fn(&[Gap]) -> bool,
) -> (Vec<Gap>, usize) {
    let (mut x, mut approvals, mut gaps) = (copy(w, r, who.0, &fixed("resumed", 0)), 0, Vec::new());
    for seen in all {
        if !enough(&gaps) {
            approved(w, &mut x, &again(w, seen), &mut approvals);
            gaps.push(misled(w, &mut x, seen, who, 0));
        }
    }
    (gaps, approvals)
}

fn one_copy(p: &Profile) -> Vec<String> {
    let mut out = Vec::new();
    for (j, cheaters) in [(p.t - 1, 0..p.f), (0, p.n - p.f..p.n)] {
        let (mut w, cheaters): (_, Vec<_>) = (world(p, Guards::None, "lists"), cheaters.collect());
        let signers = w.signers(0);
        let (r, seen) = until(&mut w, signers, true);
        out.push(format!("{}: holder {j} is hit, {cheaters:?} cheat", title(p)));
        // The moves that lack the event.
        let (mut play, noise) = (again(&w, &seen), fixed("resumed", 0));
        let (list, (coin, _)) = (play.out.clone(), false_coin(&w, &play, 0));
        play.step(&w, 1, &coin);
        let (approval, spend) = (play.approval(&w), entry(view::SPEND, &play.coin, &[&[3]]));
        let unapproved = copy(&w, &r, j, &noise).sign(None, &list).unwrap_err();
        let (old, x) = (w.seeds.get("salt", j, r.number), &mut w.parties[j]);
        let (step, list) = (x.sign(None, &play.out).unwrap_err(), x.sign(approval, &list).unwrap_err());
        // A party refuses the bytes of its newest salt, so other bytes come between.
        x.salt(&[7; 64], &[]).unwrap();
        x.salt(&old, &[]).unwrap();
        let held = replay(x, &r, j, &noise).unwrap_err();
        x.salt(&fixed("new salt", 0), &spend).unwrap();
        let new = replay(x, &r, j, &noise).unwrap_err();
        out.push(format!("  no copy: the holder refuses the Step ({step:?}) and the List ({list:?})"));
        out.push(format!("  a copy after the pass with no approval refuses the List ({unapproved:?})"));
        out.push(format!("  the old salt with no Spend: {held:?}; a Spend with a new salt: {new:?}"));
        for (event, name) in [
            (Event::Pass, "a copy after the pass"),
            (Event::List, "a copy after List"),
            (Event::Spend, "the old salt after a Spend"),
            (Event::Message, "a copy on other messages and the true coin"),
        ] {
            let (gaps, approvals) = resumed(&mut w, (&r, &seen), (j, &cheaters), event);
            let (open, key) = (opened(&w, j, &gaps), count(least(&w, j, &cheaters, &gaps), "resumptions"));
            out.push(format!("  one release, {name}: {open}, {key}, {approvals} new approvals"));
            if event == Event::Pass {
                out.push(format!(
                    "  the same beside f - 1 cheaters, key: {}",
                    key_at(&w, j, &cheaters[1..], &gaps)
                ));
            }
        }
        let (r, all) = releases(&mut w, signers, p.lanes());
        let (gaps, approvals) = on_lists(&w, (&r, &all), (j, &cheaters), |_| false);
        let (open, key) = (opened(&w, j, &gaps), count(least(&w, j, &cheaters, &gaps), "releases"));
        out.push(format!(
            "  one resumption on several released lists: {open}, {key}, {approvals} new approvals"
        ));
        out.extend(sealed(p, j, &cheaters));
    }
    out
}

/// The same moves on a sealed key. Two more are given the layer keys of honest signers, from which tags come. With
/// those of all other signers they lie outside the budget of the sealed form.
fn sealed(p: &Profile, j: usize, cheaters: &[usize]) -> [String; 3] {
    let mut w = world(p, Guards::All, "lists");
    let signers = w.signers(0);
    let ((r, all), others) = (releases(&mut w, signers, p.lanes()), members(signers & !(1 << j)));
    let gaps = on_lists(&w, (&r, &all), (j, cheaters), |_| false).0;
    let (several, key) = (opened(&w, j, &gaps), key_at(&w, j, cheaters, &gaps));
    let mut play = |known: &[usize]| {
        let one = |event| resume(&mut w, (&r, &all[0]), (j, known), (event, 0), &mut 0);
        let gaps = [Event::Pass, Event::List, Event::Message].map(one);
        opened(&w, j, &gaps)
    };
    let (three, most, every) = (play(cheaters), play(&others[1..]), play(&others));
    let (old, x) = (w.seeds.get("salt", j, r.number), &mut w.parties[j]);
    x.salt(&old, &entry(view::SPEND, &all[0].play.coin, &[&[3]])).unwrap();
    let spent = replay(x, &r, j, &fixed("resumed", 0)).unwrap_err();
    [
        format!("  sealed key, the three copies: {three}; the old salt after a Spend: {spent:?}"),
        format!("  sealed key, several released lists: {several}, key: {key}"),
        format!(
            "  sealed key, given the layer keys of all other signers but one: {most}; of all of them: {every}"
        ),
    ]
}

#[test]
fn a_copy_beside_f_cheaters() {
    outcome("lists-one-copy", &each(&rows(&SMALL[1..]), one_copy).concat());
}

#[test]
#[ignore = "ten minutes"]
fn with_other_sizes_one_copy() {
    let all = rows(&[(13, 13, 6), (9, 13, 4), (7, 10, 3), (5, 5, 2), (3, 3, 1)]);
    outcome("lists-one-copy-more", &each(&all, one_copy).concat());
}

/// One batch with a release by the first set, and a list of the second set that passes or is refused.
fn two_lists(w: &mut World, (first, second): (Set, Set), passes: bool) -> (Record, Seen, Seen) {
    loop {
        let r = few(w, 6);
        let mut find = |signers, message: &[u8], passes| {
            let one = |_| {
                let play = Play::fresh(w, signers, message, 1);
                run(w, play).ok()
            };
            (0..3).filter_map(one).find(|x| x.response().is_some() == passes)
        };
        let (a, b) = (find(first, b"approved", true), find(second, b"approved too", passes));
        if let Some((a, b)) = a.zip(b) {
            return (r, a, b);
        }
    }
}

/// The last holder is absent when an attempt is released, and answers another list. Its copy lists the released attempt
/// on the coin of this other list, and in three rounds on its kit.
fn absent(p: &Profile) -> Vec<String> {
    let (j, cheaters): (_, Vec<_>) = (p.n - 1, (0..p.f).collect());
    let one = |passes: bool| {
        let mut w = world(p, Guards::None, "lists");
        let sets = (w.signers(0), w.signers(j));
        let (r, first, other) = two_lists(&mut w, sets, passes);
        let (attempt, mut by) = (first.play.positions[0].0, other.keys[other.rank(j)].clone());
        let kit = if three(p) { other.play.positions[0].1 } else { attempt };
        if !three(p) {
            by.accept = first.accept[j].to_vec();
        }
        let list = |coin| Play::new(&w, sets.1, b"approved too", coin, &[(attempt, kit)]);
        let mut approvals = 0;
        let resume = |number: u64| {
            let (mut play, mut x) = (list(other.play.coin), copy(&w, &r, j, &fixed("resumed", number)));
            approved(&w, &mut x, &play, &mut approvals);
            let (coin, c) = false_coin(&w, &play, number);
            let sent = steps(&w, &mut play, &mut [&mut x], &coin, &other.told).unwrap();
            gap((&c, &point(&w, &play, (j, &sent[0]), &by)), (&first.c, &first.point(&w, j)))
        };
        let gaps: Vec<_> = (0..p.lanes() as u64).map(resume).collect();
        let (end, key) = (if passes { "passed" } else { "was refused" }, least(&w, j, &cheaters, &gaps));
        let (open, key) = (opened(&w, j, &gaps), count(key, "resumptions"));
        (format!("  its list {end}: {open}, {key}, {approvals} new approvals"), w, r, first, sets.1)
    };
    let ((refused, ..), (passed, mut w, r, first, second)) = (one(false), one(true));
    let mut out = vec![format!("{}: holder {j} is hit, {cheaters:?} cheat", title(p)), refused, passed];
    // With no copy it still holds the attempt and the coin of the release. The sum for its key needs all signers. The
    // first call plays the first process, and leaves a copy for the second.
    let mut beside = |others: &[usize]| {
        let mut play = Play::new(&w, second, b"approved too", first.play.coin, &first.play.positions);
        let other = copy(&w, &r, j, &fixed("resumed", 0));
        let mut all = vec![core::mem::replace(&mut w.parties[j], other)];
        all.extend(others.iter().map(|&l| copy(&w, &r, l, &fixed("resumed", 0))));
        all.iter_mut().for_each(|x| approved(&w, x, &play, &mut 0));
        let (coin, mut who): (_, Vec<_>) = (first.play.shown.clone(), all.iter_mut().collect());
        let c = challenge(&w, &play, &coin).unwrap();
        let sent = steps(&w, &mut play, &mut who, &coin, &[]).unwrap();
        let by =
            Opens { coin: xor(&sent, 32 * (p.t - 1), 32), keeper: None, accept: first.accept[j].to_vec() };
        opened(&w, j, &[gap((&c, &point(&w, &play, (j, &sent[0]), &by)), (&first.c, &first.point(&w, j)))])
    };
    if !three(p) {
        let (few, all) = (beside(&cheaters), beside(&members(second & !(1 << j))));
        out.push(format!("  on the coin of the release, no copy: {few}; copies of all signers: {all}"));
    }
    out
}

#[test]
fn a_copy_of_an_absent_holder() {
    outcome("lists-absent", &each(&rows(&[(3, 4, 1), (5, 7, 2)]), absent).concat());
}

/// f + 1 holders are copied, each on a batch of its own, and nobody cheats.
fn hits(p: &Profile) -> String {
    let play = |guards| {
        let (mut w, mut sums, mut counts, mut approvals) =
            (world(p, guards, "lists"), Vec::new(), Vec::new(), 0);
        for j in 0..=p.f {
            let signers = w.signers(0);
            let ((r, seen), mut gaps) = (until(&mut w, signers, true), Vec::new());
            let found = (0..).find_map(|i| {
                gaps.push(resume(&mut w, (&r, &seen), (j, &[]), (Event::Pass, i), &mut approvals));
                (gaps.len() >= p.lanes()).then(|| own_sums(p, &gaps)).flatten()
            });
            sums.push((j, found.unwrap()));
            counts.push(gaps.len());
        }
        let key = |x: &[(usize, Vec<u32>)]| joined(p, x).is_some_and(|s| signs(&w, &s));
        (counts, approvals, key(&sums), key(&sums[1..]))
    };
    let ((counts, approvals, key, fewer), (.., sealed, _)) = (play(Guards::None), play(Guards::All));
    format!(
        "{}: one release for each hit, resumptions {counts:?}, {} in all, {approvals} new approvals, key: {key}; from f \
         of these hits: {fewer}; sealed key: {sealed}",
        title(p),
        counts.iter().sum::<usize>()
    )
}

/// The same with one resumption of each copy, on several released lists of its batch.
fn hits_once(p: &Profile) -> String {
    let (mut w, mut sums, mut counts, mut approvals) =
        (world(p, Guards::None, "lists"), Vec::new(), Vec::new(), 0);
    for j in 0..=p.f {
        let signers = w.signers(0);
        let (r, all) = releases(&mut w, signers, p.lanes() + 1);
        let enough = |gaps: &[Gap]| gaps.len() >= p.lanes() && own_sums(p, gaps).is_some();
        let (gaps, more) = on_lists(&w, (&r, &all), (j, &[]), enough);
        sums.push((j, own_sums(p, &gaps).unwrap()));
        counts.push(gaps.len());
        approvals += more;
    }
    let key = |x: &[(usize, Vec<u32>)]| joined(p, x).is_some_and(|s| signs(&w, &s));
    format!(
        "{}: one resumption for each hit, released lists {counts:?}, {} in all, {approvals} new approvals, key: {}; \
         from f of these hits: {}",
        title(p),
        counts.iter().sum::<usize>(),
        key(&sums),
        key(&sums[1..])
    )
}

#[test]
#[ignore = "a minute"]
fn with_one_resumption_for_each_hit() {
    outcome("lists-hits-once", &each(&rows(&[(3, 4, 1), (5, 7, 2), (7, 10, 3)]), hits_once));
}

#[test]
fn hits_on_different_batches() {
    outcome("lists-hits", &each(&rows(&SMALL), hits));
}

#[test]
#[ignore = "some minutes"]
fn among_more_holders_hits() {
    outcome("lists-hits-more", &each(&rows(&LARGE), hits));
}

fn ends(x: Result<Option<[usize; 3]>, Abort>) -> String {
    match x {
        Ok(Some([lists, releases, times])) => {
            format!("key (lists {lists}, releases {releases}, resumptions {times})")
        }
        Ok(None) => "no key".into(),
        Err(refusal) => format!("refused ({refusal:?})"),
    }
}

/// Two sets of signers meet in 2T - N holders, of which f cheat. A cheater acts as a copy does.
fn second_set(p: &Profile) -> Vec<String> {
    let sets = (p.arc(0, p.t), p.arc(p.t, p.t));
    let (meet, hit) = (sets.0 & sets.1, 2 * p.t - p.n - p.f);
    let line = |(guards, name)| {
        let play = |renewed| ends(twice(&mut world(p, guards, "lists"), sets, renewed));
        let (all, fewer) = (play(meet), play(meet & (meet >> 1)));
        format!("  {name}: copies at {hit}, {all}; at {}, {fewer}", hit - 1)
    };
    let good = members(p.all() & !meet);
    let head = format!("{}: sets {:?} and {:?}, good {good:?}", title(p), members(sets.0), members(sets.1));
    [head].into_iter().chain([(Guards::None, "plain key"), (Guards::All, "sealed key")].map(line)).collect()
}

#[test]
fn a_second_set_of_signers() {
    outcome("lists-second-set", &each(&rows(&SMALL), second_set).concat());
}

#[test]
#[ignore = "some minutes"]
fn among_more_holders_a_second_set() {
    outcome("lists-second-set-more", &each(&rows(&LARGE), second_set).concat());
}

#[test]
fn all_named_signers_run_twice() {
    let play = |p: &Profile| {
        let play = |good: bool| {
            let mut w = world(p, Guards::Signers(0), "lists");
            let signers = w.signers(0);
            ends(twice(&mut w, (signers, signers), if good { signers & (signers >> 1) } else { signers }))
        };
        let (all, fewer) = (play(false), play(true));
        format!(
            "{}, sealed key, good helpers: copies of all signers, {all}; of all but one, {fewer}",
            title(p)
        )
    };
    outcome("lists-named", &each(&rows(&[(3, 4, 1), (5, 7, 2)]), play));
}

/// Copies of all signers from the pass answer the list of the first run once more, on a new approval, a false coin and
/// this reply to Mask. The keys of the first run open their chains. It gives the list, its challenge and the bodies.
fn all_again(
    w: &World,
    (r, first): (&Record, &Seen),
    number: u64,
    told: &[u8],
) -> (Play, Poly, Vec<Vec<u8>>) {
    let (mut play, all) = (again(w, first), members(first.play.signers));
    let mut copies: Vec<_> = all.iter().map(|&j| copy(w, r, j, &fixed("resumed", number))).collect();
    copies.iter_mut().for_each(|x| drop(x.sign(play.approval(w), &play.out).unwrap()));
    let (coin, c) = false_coin(w, &play, number);
    let sent = steps(w, &mut play, &mut copies.iter_mut().collect::<Vec<_>>(), &coin, told).unwrap();
    let bodies = (0..all.len()).map(|l| body(w, &play, (all[l], &sent[l]), &first.keys[l])).collect();
    (play, c, bodies)
}

/// The reply to Mask of the first run, lowered by about a third of the circle, where verdict bits are set. The tries
/// step through the cells, which number 128.
fn lowered(first: &Seen, number: u64) -> Vec<u8> {
    let (cells, mut out) = ([43, 47, 39, 51, 35, 55][number as usize - 1], Vec::new());
    let told = large::take(&first.told, 1).unwrap()[0];
    wire::put_wide(&mut out, &[large::sub(told, cells * (large::P / 128))], 49);
    out
}

/// The bodies of the first run.
fn first_bodies(w: &World, first: &Seen) -> Vec<Vec<u8>> {
    let one = |(l, j): (usize, usize)| body(w, &first.play, (j, &first.answers[l]), &first.keys[l]);
    members(first.play.signers).into_iter().enumerate().map(one).collect()
}

/// The response in these bodies, if these accept keys, by rank, open it.
fn under(w: &World, play: &Play, bodies: &[Vec<u8>], accept: &[Vec<u8>]) -> Option<Vec<u32>> {
    let (all, e) = (members(play.signers), &w.coordinator.kept(&play.positions[0].0).unwrap().e);
    let point = |l: usize| unlocked(w, play, (all[l], &bodies[l]), &accept[l]);
    response(&w.p, play.signers, &(0..all.len()).map(point).collect::<Vec<_>>(), e)
}

/// Accept keys that open the refused response of the first run, from its bodies and those of a second run.
fn accept_keys(w: &World, first: &Seen, second: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
    let (old, shown) = (first_bodies(w, first), |l: usize| xor(second, 32 * l, 32));
    let opens = |keys: &Vec<Vec<u8>>| under(w, &first.play, &old, keys).is_some();
    if three(&w.p) {
        Some((0..w.p.t).map(shown).collect()).filter(opens)
    } else {
        walks(w, first, second, opens)
    }
}

/// Two rounds: labels on two values give the labels on other values, and so the rows of other arcs.
fn walks(
    w: &World,
    first: &Seen,
    second: &[Vec<u8>],
    opens: impl Fn(&Vec<Vec<u8>>) -> bool,
) -> Option<Vec<Vec<u8>>> {
    let (p, all, name) = (w.p, members(first.play.signers), first.play.positions[0].0);
    let (walk, left) = (garble::Walk::new(&p), w.coordinator.kept(&name).unwrap().left.as_ref().unwrap());
    let named = garble::Name { kid: w.parties[0].group().kid, batch: name.batch, index: name.index };
    let sums = |bodies: &[Vec<u8>]| {
        let terms: Vec<_> = bodies.iter().map(|x| x[..garble::term_bytes(&p)].to_vec()).collect();
        garble::sums(&p, &walk, &terms).unwrap()
    };
    let ((v, at_v), (u, at_u)) = (sums(&first_bodies(w, first)), sums(second));
    // Modulo a prime at which both values agree, only this residue has a label.
    let same: u64 = walk.primes.iter().map(|x| x.0.m).filter(|m| u % m == v % m).product();
    let tries = (1..97).map(|k| (v + k * (walk.whole.m / 97 / same) * same) % walk.whole.m);
    tries.into_iter().find_map(|x| {
        let label = |i: usize| {
            let m = walk.primes[i % 5].0;
            let by = if same.is_multiple_of(m.m) { 0 } else { m.inverse(m.sub(u % m.m, v % m.m)) };
            let step = m.mul(m.sub(x % m.m, v % m.m), by);
            at_v[i].iter().zip(&at_u[i]).map(|(a, b)| m.add(*a, m.mul(step, m.sub(*b, *a)))).collect()
        };
        let labels: Vec<Vec<u64>> = (0..at_v.len()).map(label).collect();
        let key = |(k, g): (usize, usize)| {
            garble::walk_to(&walk, &named, g, &left.garbled[k], x, &labels[5 * k..5 * k + 5]).unwrap()
        };
        let keys: Vec<_> = members(left.garblers).into_iter().enumerate().map(key).collect();
        let seeds = garble::uncover(&named, left, walk.arcs[walk.end(x)], &keys, 0);
        let accept = garble::keys_of(&p, &named, left, &seeds, 1);
        Some(all.iter().map(|&j| accept[j].to_vec()).collect()).filter(&opens)
    })
}

/// All signers are copied and nobody cheats. The first run releases the attempt, or the test refuses it. Two controls
/// ask whether accept keys show for a refused attempt. In one the last signer is good, and its first body stands in
/// for a second one. In the other the reply to Mask is not lowered, or in two rounds the first bodies serve twice.
fn all_hit(p: &Profile, runs: usize) -> Vec<String> {
    let mut w = world(p, Guards::None, "lists");
    let (signers, mut good, mut plain, mut tried) = (w.signers(0), 0, 0, 0);
    let mut play = |released: bool| {
        let one = |_| {
            let (r, first) = until(&mut w, signers, released);
            let old = first_bodies(&w, &first);
            if !released {
                let same = if three(p) { all_again(&w, (&r, &first), 0, &first.told).2 } else { old.clone() };
                plain += accept_keys(&w, &first, &same).is_some() as usize;
            }
            let tries = |number: &u64| {
                let told = if three(p) && !released { lowered(&first, *number) } else { first.told.clone() };
                let (list, c, bodies) = all_again(&w, (&r, &first), *number, &told);
                let shown = &first.play.opened[0].0[1];
                let keys = if released { Some(shown.clone()) } else { accept_keys(&w, &first, &bodies) };
                if !released {
                    let beside = [&bodies[..p.t - 1], &old[p.t - 1..]].concat();
                    good += accept_keys(&w, &first, &beside).is_some() as usize;
                    tried += 1;
                }
                let open =
                    |keys: Vec<_>| under(&w, &first.play, &old, &keys).zip(under(&w, &list, &bodies, &keys));
                keys.and_then(open).is_some_and(|(z, other)| divides(&w, (&z, &first.c), (&other, &c)))
            };
            (1..7).find(tries).unwrap_or(0)
        };
        (0..runs).map(one).collect::<Vec<_>>()
    };
    let (released, refused) = (play(true), play(false));
    let (_, first) = until(&mut w, signers, false);
    let mut list = again(&w, &first);
    let used = (0..p.t).filter(|&rank| list.hand(&mut w, rank) == Err(Abort::Used)).count();
    vec![
        format!(
            "{}: resumptions of each signer, on a new approval each, up to the key (0 for none in six)",
            title(p)
        ),
        format!("  after a release {released:?}, with no release of the attempt {refused:?}"),
        format!(
            "  accept keys beside a good signer in {good} of {tried} tries, with no new value in {plain} of {runs}"
        ),
        format!("  no copy: {used} signers refuse the List (Used)"),
    ]
}

#[test]
fn copies_of_all_signers() {
    outcome("lists-all-hit", &each(&rows(&SMALL[1..]), |p| all_hit(p, 2)).concat());
}

#[test]
#[ignore = "some minutes"]
fn in_more_runs_all_signers_copied() {
    let all = rows(&[(3, 3, 1), (3, 4, 1), (5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 13, 4)]);
    outcome("lists-all-hit-more", &each(&all, |p| all_hit(p, 10)).concat());
}

/// Holders and an honest coordinator run a batch, and sign until it is used up.
fn signatures(
    w: &mut World,
    (attempts, message): (usize, &str),
    new_noise: Set,
    recorded: Option<(&Record, Set)>,
) -> (Record, Vec<Vec<u8>>) {
    let (order, signers, mut m) = (w.coordinator.order(attempts, true), w.signers(0), Meter::new(w.p.n));
    let r = batch(w, &order, new_noise, recorded);
    w.last = r.number;
    let sign = |i| {
        let end = w.sign(&mut m, signers, b"", format!("{message} {i}").as_bytes());
        end.inspect_err(|why| assert_eq!(*why, Fail::Stop)).ok()
    };
    (r, (0..).map_while(sign).collect())
}

/// The response and the challenge of a signature.
fn parts(sig: &[u8]) -> (Vec<f64>, Vec<f64>) {
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(mldsa::encode::sig_decode(MlDsa65, sig, &mut z, &mut h));
    let real = |x: &[u32]| x.iter().map(|&x| ring::centre(x) as f64).collect();
    (real(z.as_flattened()), real(&mldsa::sample::challenge(MlDsa65, &sig[..48])))
}

/// Solves g x = h for a positive matrix of 256 rows.
fn solve_real(mut g: Vec<[f64; 256]>, mut h: [f64; 256]) -> Option<[f64; 256]> {
    for col in 0..256 {
        let (top, rest) = g.split_at_mut(col + 1);
        let pivot = &top[col];
        if pivot[col] < 1e-6 {
            return None;
        }
        for (k, row) in rest.iter_mut().enumerate() {
            let by = row[col] / pivot[col];
            (col..256).for_each(|c| row[c] -= by * pivot[c]);
            h[col + 1 + k] -= by * h[col];
        }
    }
    for r in (0..256).rev() {
        h[r] = (h[r] - (r + 1..256).map(|c| g[r][c] * h[c]).sum::<f64>()) / g[r][r];
    }
    Some(h)
}

/// What anyone finds from the group, which is public, and two lists of signatures: the number of pairs on one nonce,
/// the number that gave the key, and the last guess. Responses on one nonce are correlated. A piece of Commit is quiet
/// if both responses are close on all its places. Least squares read the quiet pieces, or all if none is quiet.
fn observe(group: &Group, a: &[Vec<u8>], b: &[Vec<u8>]) -> (usize, Option<usize>, Vec<u32>) {
    let (p, dot) = (group.profile, |x: &[f64], y: &[f64]| x.iter().zip(y).map(|v| v.0 * v.1).sum::<f64>());
    let (a, b): (Vec<_>, Vec<_>) =
        (a.iter().map(|x| parts(x)).collect(), b.iter().map(|x| parts(x)).collect());
    let near = |x: &[f64], y: &[f64]| dot(x, y) > 0.13 * (dot(x, x) * dot(y, y)).sqrt();
    let pairs: Vec<_> = a.iter().filter_map(|x| Some((x, b.iter().find(|y| near(&x.0, &y.0))?))).collect();
    let (mut g, mut h, mut guess) = (vec![vec![[0.0; 256]; 256]; 5], [[0.0; 256]; 5], vec![0; 1280]);
    for (used, (x, y)) in pairs.iter().enumerate() {
        let pieces = (0..p.n).map(|k| p.piece(0, k));
        let quiet = pieces.filter(|k| (k.0..k.1).all(|i| (x.0[i] - y.0[i]).abs() < 400.0));
        let places: Vec<_> = quiet.flat_map(|k| k.0..k.1).collect();
        let taps: Vec<_> = (0..256).map(|i| (i, x.1[i] - y.1[i])).filter(|t| t.1 != 0.0).collect();
        for at in if places.is_empty() { (0..1280).collect() } else { places } {
            let (l, r) = (at / 256, at % 256);
            let place = |&(i, c): &(usize, f64)| if i <= r { (r - i, c) } else { (256 + r - i, -c) };
            let row: Vec<_> = taps.iter().map(place).collect();
            for &(i, c) in &row {
                row.iter().for_each(|&(k, d)| g[l][i][k] += c * d);
                h[l][i] += c * (x.0[at] - y.0[at]);
            }
        }
        let solved: Option<Vec<_>> = (0..5).map(|l| solve_real(g[l].clone(), h[l])).collect();
        let Some(solved) = solved else { continue };
        guess = solved
            .as_flattened()
            .iter()
            .map(|x| ring::from_signed(x.round().clamp(-4.0, 4.0) as i32))
            .collect();
        if forges(group.pk(), group.t(), &guess) {
            return (pairs.len(), Some(used + 1), guess);
        }
    }
    (pairs.len(), None, guess)
}

/// Two runs from a snapshot inside a batch sign other messages, and each coordinator follows the protocol. On a plain
/// key all holders run twice, with other bytes for Commit at no holder, at one and at all. On a sealed key the signers
/// alone run twice, on other bytes, and the recorded messages of the other holders are replayed to the coordinator.
fn anyone(&(p, label, guards, attempts): &(Profile, &'static str, Guards, usize)) -> Vec<String> {
    let new = || world(&p, guards, label).small(attempts);
    let (w, (first, a)) = (new(), signatures(&mut new(), (attempts, "first"), 0, None));
    let twice = if guards == Guards::None { p.all() } else { w.signers(0) };
    let line = |new_noise: Set| {
        let (second, b) = signatures(&mut new(), (attempts, "second"), new_noise, Some((&first, !twice)));
        let (pairs, used, guess) = observe(w.parties[0].group(), &a, &b);
        // The judge reads the records, and the key from the shares.
        assert!(first.replies == second.replies);
        let commits = (first.sent.last().unwrap(), second.sent.last().unwrap());
        let same = members(twice).into_iter().filter(|&j| commits.0[j] == commits.1[j]).count();
        let nodes: Vec<_> = (1..=p.f as u32 + 1).collect();
        let part = |j: usize| (lagrange(&nodes, j, Q - 1), &w.parties[j].secrets().0.points().0[0]);
        let parts: Vec<_> = (0..=p.f).map(part).collect();
        let key = |i: usize| parts.iter().map(|x| ring::mul(x.0, x.1[i])).fold(0, ring::add);
        format!(
            "  new bytes at {}, the same Commit at {same}: {} and {} signatures, {pairs} pairs, {}, {} wrong coefficients",
            new_noise.count_ones(),
            a.len(),
            b.len(),
            count(used, "pairs"),
            (0..1280).filter(|&i| guess[i] != key(i)).count()
        )
    };
    let sides = format!("{:?} run twice, {:?} replayed", members(twice), members(p.all() & !twice));
    let (kind, sets) = match guards {
        Guards::None => ("plain", vec![0, 1, twice]),
        Guards::All => ("sealed", vec![twice]),
        Guards::Signers(_) => ("sealed and named", vec![twice]),
    };
    let head = format!("{}, {kind} key {label}, {attempts} attempts, {sides}", title(&p));
    [head].into_iter().chain(sets.into_iter().map(line)).collect()
}

#[test]
fn anyone_from_pairs_of_signatures() {
    let two = rows(&[(3, 4, 1)])[1];
    outcome(
        "lists-anyone",
        &each(&[(two, "lists", Guards::None, 48), (two, "lists", Guards::Signers(0), 36)], anyone).concat(),
    );
}

#[test]
#[ignore = "ten minutes"]
fn on_more_keys_pairs_of_signatures() {
    let on = |labels: &'static [&'static str], guards, attempts| {
        rows(&SMALL).into_iter().flat_map(move |p| labels.iter().map(move |&x| (p, x, guards, attempts)))
    };
    let all = on(&["a"], Guards::None, 96).chain(on(&["a", "b"], Guards::All, 72));
    let named = on(&["c", "d"], Guards::Signers(0), 36).filter(|x| x.0.t < x.0.n);
    let all: Vec<_> = all.chain(on(&["a", "b", "c"], Guards::All, 36)).chain(named).collect();
    outcome("lists-anyone-more", &each(&all, anyone).concat());
}
