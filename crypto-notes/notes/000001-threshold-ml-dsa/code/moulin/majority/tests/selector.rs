//! The choice of parties: signing goes on, and failures stay within their bound.
#![allow(clippy::result_large_err)]
mod common;
use common::*;
use harness::{Meter, Phase};
use moulin_core::clear::Rng;
use moulin_core::field::Fp;
use moulin_majority::decode::{Column, Misfit};
use moulin_majority::select::{Findings, Selector};

/// The bound on failed sets when k parties misbehave and e = N - T can be spared.
fn most(f: usize, e: usize, k: usize) -> usize {
    let small = f.min(e) / 2;
    if k <= small {
        k
    } else {
        small + 1 + if 2 * k <= e { k } else { e - k + (2 * k - e + 2) * (2 * k - e + 1) / 2 - 1 }
    }
}

/// Serves two batches while these machines flip the first or last bit of their message at one step of one phase.
fn served(t: usize, n: usize, cheats: &'static [(usize, Phase, usize, isize)], packs: bool) -> Selector {
    let ((mut world, shared), mut meter) = (keyed("selector", t, n), Meter::new(2 * n));
    meter.tamper(move |hop, mut message| {
        for cheat in cheats
            .iter()
            .filter(|c| (c.0, c.1, c.2, true) == (hop.party, hop.phase, hop.step, hop.from_party))
        {
            let at = cheat.3.rem_euclid(message.len().max(1) as isize) as usize;
            message.get_mut(at).into_iter().for_each(|byte| *byte ^= 1);
        }
        Some(message)
    });
    let mut selector = Selector::new(n, t, 4);
    let (signed, failures) =
        world.serve(&mut meter, &shared, 0, &mut selector, packs, 2).expect("a set is left");
    assert!(
        signed > 0 && 0 < failures && failures <= most((t - 1) / 2, n - t, cheats.len()),
        "{failures} failures"
    );
    assert!(selector.named().iter().all(|&i| cheats.iter().any(|c| c.0 + 1 == i as usize)));
    selector
}

#[test]
fn one_cheater_among_three_of_five_is_left_out() {
    assert_eq!(served(3, 5, &[(1, Phase::Offline, 6, 0)], false).named(), [2]);
    assert_eq!(served(3, 5, &[(1, Phase::Offline, 16, -1)], false).pairs(), [(2, 3)]);
    // False points after the commit point fit no line among three parties, and a set of five decodes them.
    assert_eq!(served(3, 5, &[(1, Phase::Offline, 17, 0)], false).named(), [2]);
    assert_eq!(served(3, 5, &[(2, Phase::Online, 3, 0)], false).named(), [3]);
}

#[test]
fn two_cheaters_among_five_of_eight_are_left_out() {
    let selector = served(5, 8, &[(0, Phase::Online, 1, 0), (3, Phase::Offline, 2, 0)], false);
    assert!(selector.named().contains(&4));
}

#[test]
fn a_cheater_in_packed_batches_is_left_out() {
    assert_eq!(served(7, 10, &[(8, Phase::Offline, 5, 0)], true).named(), [9]);
}

#[test]
fn false_shares_are_decoded() {
    for mod_q in [false, true] {
        let (mut world, shared) = keyed("selector", 3, 5);
        shift_share(&mut world, 0, mod_q);
        let mut selector = Selector::new(5, 3, 4);
        assert!(world.serve(&mut Meter::new(10), &shared, 0, &mut selector, false, 2).unwrap().0 > 0);
        assert_eq!(selector.named(), [1]);
    }
}

#[test]
fn packing_follows_the_room_in_the_committee() {
    for (t, n, size, k) in [
        (3, 5, 3, 0),
        (5, 9, 5, 0),
        (7, 8, 7, 0),
        (7, 10, 9, 2),
        (9, 25, 25, 9),
        (17, 25, 25, 5),
        (67, 100, 97, 16),
    ] {
        let mut selector = Selector::new(n, t, 4);
        let pick = selector.pick(&Vec::from_iter(1..=n as u8)).unwrap();
        let (set, packed, holders) = selector.widen(&pick);
        assert_eq!((set.len(), packed, holders), (size, k, if k > 0 { t } else { 0 }), "{t} of {n}");
    }
}

/// A random true finding that these cheaters can cause in a set, if one of them is in it.
fn finding(rng: &mut Rng, set: &[u8], f: usize, cheaters: &[u8]) -> Option<Findings> {
    let inside = Vec::from_iter(set.iter().copied().filter(|i| cheaters.contains(i)));
    let any = |rng: &mut Rng, list: &[u8]| list[rng.bits(16) as usize % list.len()];
    let (cheater, mut found) =
        (*inside.get(rng.bits(16) as usize % inside.len().max(1))?, Findings::default());
    match rng.bits(3) {
        0 => found.cheaters.push(cheater),
        1 => found.silent.push(cheater),
        2..5 => found
            .disputes
            .push((cheater, any(rng, &Vec::from_iter(set.iter().copied().filter(|&i| i != cheater))))),
        _ => {
            // The true values are 0, and some cheaters move to one false line.
            let off = |i: &u8| *i == cheater || inside.contains(i) && rng.bits(1) == 1;
            let points =
                set.iter().map(off).zip(set).map(|(off, &i)| Fp::from_i64(off as i64 * (i as i64 + 200)));
            found.misfit =
                Some(Misfit { parties: set.to_vec(), degree: f, values: vec![Column::P(points.collect())] });
        }
    }
    Some(found)
}

#[test]
fn failures_stay_within_the_bound_against_random_cheaters() {
    let mut rng = Rng::new(7);
    for (t, n) in [(3, 4), (3, 5), (5, 6), (5, 7), (5, 8), (5, 9), (7, 10), (9, 16), (17, 25)] {
        let (f, everyone, mut worst) = ((t - 1) / 2, Vec::from_iter(1..=n as u8), 0);
        let k = f.min(n - t);
        for _ in 0..400 {
            let (mut cheaters, mut selector, mut failures) = (Vec::new(), Selector::new(n, t, 8), 0);
            while cheaters.len() < k {
                cheaters.push(1 + (rng.bits(16) % n as u64) as u8);
                cheaters.sort();
                cheaters.dedup();
            }
            while let Some(found) =
                finding(&mut rng, &selector.pick(&everyone).expect("a set is left").parties, f, &cheaters)
            {
                selector.note(&found);
                failures += 1;
                assert!(
                    failures <= most(f, n - t, k) && selector.named().iter().all(|i| cheaters.contains(i)),
                    "{t} of {n}"
                );
            }
            assert_eq!(selector.pick(&everyone).unwrap().attempts, if failures > 0 { 4 } else { 8 });
            selector.signed();
            assert_eq!(selector.pick(&everyone).unwrap().attempts, 8);
            worst = worst.max(failures);
        }
        assert!(worst >= k, "the cheaters do cause failures");
    }
}

/// Party 1 disputes with 4 and 5. Parties 2 and 3 lie on a polynomial that meets the true one, zero, at 6, 7 and 8.
#[test]
fn pairs_that_share_an_end_count_once() {
    let named = |n: usize, disputes: &[(u8, u8)], six: bool| {
        let mut selector = Selector::new(n, 7, 4);
        let (cheaters, silent) = (Vec::new, Vec::new);
        selector.note(&Findings {
            cheaters: cheaters(),
            disputes: disputes.to_vec(),
            silent: silent(),
            misfit: None,
        });
        let picked = selector.pick(&Vec::from_iter(1..=n as u8)).unwrap().parties;
        let parties = if six { vec![2, 3, 6, 7, 8, 9] } else { picked };
        let point = |i: i64| Fp::from_i64((i == 2 || i == 3) as i64 * (i - 6) * (i - 7) * (i - 8));
        let values = vec![Column::P(parties.iter().map(|&i| point(i as i64)).collect())];
        let misfit = Some(Misfit { parties, degree: 3, values });
        selector.note(&Findings { cheaters: cheaters(), disputes: Vec::new(), silent: silent(), misfit });
        selector.named().to_vec()
    };
    assert!(
        [(8, false), (10, false), (11, true)].iter().all(|c| named(c.0, &[(1, 4), (1, 5)], c.1).is_empty())
    );
    // Two pairs apart hold two cheaters, so five points decide.
    assert_eq!(named(11, &[(1, 4), (2, 5)], false), [3]);
}

#[test]
fn more_cheaters_than_spare_parties_leave_no_set() {
    let mut selector = Selector::new(4, 3, 4);
    selector.note(&Findings { cheaters: vec![1], ..Findings::default() });
    assert_eq!(selector.pick(&[1, 2, 3, 4]).unwrap().parties, [2, 3, 4]);
    selector.note(&Findings { cheaters: vec![2], ..Findings::default() });
    assert!(selector.pick(&[1, 2, 3, 4]).is_none());
    assert_eq!(
        Selector::new(4, 3, 4).pick(&[1, 3, 4]).unwrap().parties,
        [1, 3, 4],
        "a party out of reach is left out"
    );
}

#[test]
fn points_that_no_wide_set_can_decode_leave_no_set() {
    // Two points off among five are more than one cheater can cause at degree 1.
    let misfit = |set: &[u8]| {
        let points = set.iter().map(|&i| Fp::from_i64(if i < 3 { 100 * i as i64 * i as i64 } else { 0 }));
        let misfit = Misfit { parties: set.to_vec(), degree: 1, values: vec![Column::P(points.collect())] };
        Findings { misfit: Some(misfit), ..Findings::default() }
    };
    let (mut selector, everyone) = (Selector::new(5, 3, 4), [1, 2, 3, 4, 5]);
    selector.note(&misfit(&[1, 2, 3]));
    assert!(selector.wide() && selector.pick(&everyone).unwrap().parties == everyone);
    selector.note(&misfit(&everyone));
    assert!(selector.pick(&everyone).is_none() && selector.named().is_empty());
    // With a silent party in the queue, that party returns first.
    let mut selector = Selector::new(5, 3, 4);
    selector.note(&Findings { silent: vec![5], ..misfit(&[1, 2, 3]) });
    assert_eq!(selector.pick(&everyone).unwrap().parties, [1, 2, 3, 4]);
    selector.note(&misfit(&[1, 2, 3, 4]));
    assert_eq!(selector.pick(&everyone).unwrap().parties, everyone);
}

#[test]
fn a_search_that_reaches_its_bound_gives_no_set() {
    // Each of 128 parties lies in twelve random disputes. Sets of about 33 parties with no dispute are the hardest to find.
    let pick = |t: usize| {
        let (mut rng, mut selector, mut disputes) = (Rng::new(9), Selector::with(128, t, 63, 4), Vec::new());
        for _ in 0..12 {
            let mut order = Vec::from_iter(1..=128u8);
            order.sort_by_cached_key(|_| rng.bits(32));
            disputes.extend(order.chunks(2).map(|pair| (pair[0], pair[1])));
        }
        selector.note(&Findings { disputes, ..Findings::default() });
        (selector.pick(&Vec::from_iter(1..=128)).is_some(), selector.bounded())
    };
    assert_eq!([pick(24), pick(33), pick(48)], [(true, false), (false, true), (false, false)]);
}
