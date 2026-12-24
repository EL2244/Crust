//! Holders that are absent from batches: signing, refusals and moves.
mod common;
#[path = "support/forms.rs"]
mod forms;

use common::{World, hand::*};
use forms::{ABSENT, Form, moved};
use frazil_large::Abort::{self, Malformed, Order, Test, Used};
use frazil_large::coordinator::{Turn, entry, polynomial, xor};
use frazil_large::items::{LOAD, Order as Body, Seat};
use frazil_large::key::Share;
use frazil_large::profile::Profile;
use frazil_large::view::{self, DROP, Name, RELEASE};
use frazil_large::{Approval, rule};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Base, Q};
use large_engine::keys::Request;
use large_engine::points;

fn row(t: usize, n: usize, f: usize) -> Profile {
    Profile::row(t, n, f).unwrap().with_absent()
}

/// Signs with all present, and then with ever more holders away.
fn stages(w: &mut World, m: &mut Meter, away: &[usize]) {
    for k in away {
        let members: Vec<_> = (*k..w.p.terms.n).collect();
        w.seat(&members);
        for i in 0..2u8 {
            w.sign(m, &members[members.len() - w.p.t..], b"", &[i]).unwrap();
        }
        w.discard();
    }
}

#[test]
fn generated_keys_sign_on_real_batches_with_holders_away() {
    let mut m = Meter::new(7);
    stages(&mut World::made(&mut m, &row(5, 7, 2), Seeds::Run(1)).small(4, 8), &mut m, &[0, 2]);
    let (p, mut m) = (row(9, 13, 4).chained().on_groups(), Meter::new(13));
    stages(&mut World::made(&mut m, &p, Seeds::Run(2)).small(8, 12), &mut m, &[0, 1, 4]);
}

#[test]
fn each_row_signs_on_ideal_batches() {
    for (p, away) in [(row(17, 25, 8), [0, 3, 8]), (row(67, 100, 33).chained(), [0, 4, 33])] {
        stages(&mut World::ideal(&p, Seeds::Run(3), (0, 0)).small(6, 8), &mut Meter::new(p.terms.n), &away);
    }
}

/// Items on other slots and among other holders share a chain, and a signer that lacks an item is not listed on it.
#[test]
fn pools_of_several_seats_serve_their_holders() {
    [(5, 1), (2, 3)].into_iter().for_each(pools);
}

fn pools((seed, tested): (u64, u64)) {
    let (mut w, mut m) =
        (World::ideal(&row(5, 7, 2).chained(), Seeds::Run(seed), (0, 0)).small(2, 6), Meter::new(7));
    for members in [&[0, 1, 2, 3, 4, 5, 6][..], &[0, 1, 2, 3, 4]] {
        w.seat(members);
        [false, true].iter().for_each(|kits| w.batch(&mut m, *kits).unwrap());
    }
    w.last = w.made;
    w.coordinator.reschedule(4, 4).unwrap();
    assert!(w.sign(&mut m, &S, b"", b"m").is_ok() && w.coordinator.counts.tested == tested);
    w.discard();
    w.last = u64::MAX;
    [false, true].iter().for_each(|kits| w.batch(&mut m, *kits).unwrap());
    w.seat(&[2, 3, 4, 5, 6]);
    assert!(matches!(w.coordinator.begin(&[2, 3, 4, 5, 6], b"", b"m"), Ok(Turn::Empty(false))));
}

fn join(w: &mut World, j: usize, order: Body, seat: Seat) -> Result<(), Abort> {
    w.batches += 1;
    let salt = w.parties[j].salt(&w.seeds.get("by hand", j, w.batches), &[]).unwrap().try_into().unwrap();
    let (group, n) = (w.parties[j].group().encode(), seat.profile.terms.n);
    let [setup, kid] = [5, 69].map(|at| group[at..at + 64].try_into().unwrap());
    let request = Request { kid, setup, body: seat.body(&w.p, &order), salts: vec![salt; n] };
    let end = w.parties[j].join(&[1; 32], &request.encode()).map(drop);
    w.parties[j].abandon();
    end
}

#[test]
fn requests_name_preparers_slots_and_a_held_load() {
    let (p, mut m) = (row(9, 13, 4), Meter::new(13));
    let all: Vec<_> = (0..13).collect();
    assert!(
        p.among(&all[..8], 1).is_none() && p.among(&all[..10], 2).is_none() && p.among(&all, 4).is_none()
    );
    assert!(p.among(&[0, 0, 1, 2, 3, 4, 5, 6, 7], 1).is_none() && p.among(&all[..11], 2).is_some());
    for rules in [0, rule::LOAD_SLOTS] {
        let mut w = World::ideal(&p, Seeds::Run(5), (rules, 0));
        w.seat(&all[..11]);
        w.load(&mut m).unwrap();
        let (load, one) = (w.coordinator.load().unwrap(), Body { kits: false, count: 1, short: true });
        let seat = |members: &[usize], slots, load| Seat { profile: p.among(members, slots).unwrap(), load };
        assert_eq!(join(&mut w, 2, one, seat(&all[..11], 2, load)), Ok(()));
        assert_eq!(join(&mut w, 2, one, seat(&all[..11], 2, [1; 64])), Err(Used));
        assert_eq!(join(&mut w, 2, one, seat(&all[1..12], 2, load)), Err(Order));
        assert_eq!(join(&mut w, 12, LOAD, seat(&all[..11], 2, load)), Err(Order));
        assert_eq!(join(&mut w, 2, one, seat(&all[..11], 1, load)).is_ok(), rules != 0);
        for (from, to) in [(2, 3), (3, 2)] {
            let mut w = World::ideal(&p, Seeds::Run(5), (rules, 0));
            w.seat(&all);
            w.coordinator.seat(&all, from).unwrap();
            w.here = p.among(&all, from).unwrap();
            w.load(&mut m).unwrap();
            let load = w.coordinator.load().unwrap();
            assert_eq!(join(&mut w, 2, one, seat(&all, to, load)).is_ok(), rules != 0);
        }
        w.parties[2].salt(&[1; 64], &entry(DROP, &Name { batch: load, index: 0 }, &[])).unwrap();
        assert_eq!(join(&mut w, 2, one, seat(&all[..11], 2, load)), Err(Used));
    }
    let plain = Profile::row(9, 13, 4).unwrap();
    assert_eq!(Seat::read(&plain, &LOAD.encode()), Err(Order));
    assert_eq!(Seat::read(&p, &LOAD.encode()), Err(Malformed));
    let w = World::ideal(&p, Seeds::Run(5), (0, 0));
    let stored = w.parties[0].secrets().0.encode();
    assert!(Share::decode(&stored).is_ok() && stored.len() == 4581 + 97 + 23_840);
}

fn keys(run: &Run) -> Vec<u8> {
    xor(&run.sent, 0, 160)
}

/// Release on a polynomial for each signer.
fn release(
    h: &mut Hand,
    x: &Items,
    run: &mut Run,
    values: &dyn Fn(usize) -> Vec<u8>,
) -> Vec<Result<Vec<u8>, Abort>> {
    let keys = keys(run);
    let each = |j: usize| entry(RELEASE, &x.names[0], &[&keys[32 * j..32 * (j + 1)], &values(j)]);
    (0..5).map(|j| h.w.parties[run.signers[j]].sign(None, &each(j))).collect()
}

fn twins(rule: u64, play: impl Fn(&mut Hand) -> bool) {
    for form in ABSENT {
        assert_eq!([0, rule].map(|rules| play(&mut form.hand(rules, 6))), [false, true], "{form:?}");
    }
}

#[test]
fn a_signer_tests_its_own_point() {
    twins(rule::OWN_POINT, |h| {
        let (x, mut run, told, other) = h.refused();
        let values =
            polynomial(&h.w.p, &S, &moved(&h.w.p, &S, &run.points, [0, 1], other.wrapping_sub(told)));
        let answers: Result<Vec<_>, _> = release(h, &x, &mut run, &|_| values.clone()).into_iter().collect();
        run.d = view::release(&run.d, 1, &values);
        answers.is_ok_and(|a| h.is_response(&x, &run, h.unlock(&x, &run, &a, None)))
    });
}

/// Each honest signer is shown a polynomial of its own through its own point, all with one false trace.
#[test]
fn terms_of_release_read_the_polynomial() {
    // The reader takes each signer's own digest, or one with no polynomial.
    let play = |form: Form, rules: u64, own: bool| {
        let h = &mut form.hand(rules, 6);
        let (x, mut run, told, other) = h.refused();
        let shown: Vec<_> = (0..5)
            .map(|j| {
                polynomial(
                    &h.w.p,
                    &S,
                    &moved(&h.w.p, &S, &run.points, [j, (j + 1) % 5], other.wrapping_sub(told)),
                )
            })
            .collect();
        let answers: Vec<_> = release(h, &x, &mut run, &|j| shown[j].clone()).into_iter().flatten().collect();
        if own {
            run.split = shown.iter().map(|v| Some(view::release(&run.d, 1, v))).collect();
        }
        run.d = view::release(&run.d, 1, &[]);
        h.is_response(&x, &run, h.unlock(&x, &run, &answers, None))
    };
    for form in ABSENT {
        let all = [0, rule::DIGEST, rule::TOLD].map(|rules| [true, false].map(|own| play(form, rules, own)));
        assert_eq!(all, [[false, false], [true, false], [false, true]], "{form:?}");
    }
}

/// A polynomial has f + 1 values, so one of higher degree through all honest points has no form.
#[test]
fn a_release_with_a_value_more_or_less_is_refused() {
    for form in ABSENT {
        let h = &mut form.hand(0, 6);
        let (x, mut run, ..) = h.refused();
        let values = polynomial(&h.w.p, &S, &run.points);
        let more = [&values[..], &view::put_point(&run.points[2])].concat();
        let each = |j: usize| [&values[..], &more, &values[..values.len() - view::POINT]][j % 3].to_vec();
        let ends: Vec<_> = release(h, &x, &mut run, &each).into_iter().map(Result::err).collect();
        assert_eq!(ends, [None, Some(Malformed), Some(Malformed), None, Some(Malformed)]);
    }
}

/// A signer whose wrap has not opened answers no guess on its point.
#[test]
fn a_signer_tests_the_key_that_it_is_shown() {
    twins(rule::OWN_KEY, |h| {
        let x = h.draw();
        let mut run = h.list(&x, &S, &[b"m"]).unwrap();
        let coin = run.coin.clone();
        h.number(&x, &mut run, &[&coin]).unwrap();
        let values = polynomial(&h.w.p, &S, &run.points);
        let end = h.w.parties[3].sign(None, &entry(RELEASE, &x.names[0], &[&[0; 32], &values]));
        assert!(end.is_ok() || end == Err(Test));
        end.is_ok()
    });
}

#[test]
fn an_unloaded_key_takes_its_attempts_along_and_absent_holders_are_owed_nothing() {
    let (mut w, mut m) = (World::ideal(&row(5, 7, 2), Seeds::Run(9), (0, 0)).small(2, 2), Meter::new(7));
    w.seat(&[0, 1, 2, 3, 4]);
    w.batch(&mut m, false).unwrap();
    let load = w.coordinator.load().unwrap();
    w.coordinator.unload(&load);
    w.seat(&[0, 1, 2, 3, 4, 5, 6]);
    let owed = w.coordinator.ask();
    assert!(w.coordinator.free() == [0, 0] && owed[0].len() == 22 && owed[5].is_empty());
    assert!(w.parties[0].salt(&[1; 64], &owed[0]).is_ok() && w.parties[0].held() == [0; 3]);
}

#[test]
fn a_response_reads_the_load_of_its_attempt_and_lost_holders_are_pruned() {
    let (mut w, mut m) = (World::ideal(&row(5, 7, 2), Seeds::Run(10), (0, 0)).small(6, 6), Meter::new(7));
    w.seat(&[0, 1, 2, 3, 4, 5, 6]);
    w.load(&mut m).unwrap();
    w.seat(&S);
    w.last = 1;
    assert!(w.sign(&mut m, &S, b"", b"m").is_ok() && w.coordinator.free()[1] > 0);
    w.coordinator.prune(&[0, 1, 2, 3, 4, 5]);
    assert!(w.coordinator.free()[1] > 0);
    w.coordinator.prune(&[1, 2, 3, 4, 5, 6]);
    w.seat(&S);
    w.coordinator.prune(&[0, 1, 2, 3]);
    assert!(w.coordinator.free() == [0, 0] && w.coordinator.load().is_none());
}

#[test]
fn loads_lists_and_seats_keep_their_bounds() {
    let (p, mut m, all) = (row(5, 7, 2), Meter::new(7), [0, 1, 2, 3, 4, 5, 6]);
    let wide = row(34, 50, 16);
    let first = |n| wide.among(&(0..n).collect::<Vec<_>>(), 1).is_some();
    assert!(first(34) && !first(33));
    let mut w = World::ideal(&p, Seeds::Run(11), (0, 0)).small(2, 2);
    (0..7).for_each(|_| w.load(&mut m).unwrap());
    let seat = Seat { profile: p, load: [0; 64] };
    assert_eq!(join(&mut w, 1, LOAD, seat), Ok(()));
    w.load(&mut m).unwrap();
    assert_eq!(join(&mut w, 1, LOAD, seat), Err(Order));
    w.discard();
    assert_eq!(join(&mut w, 1, LOAD, seat), Ok(()));
    w.seat(&S);
    w.load(&mut m).unwrap();
    assert!(matches!(w.coordinator.begin(&[2, 3, 4, 5, 6], b"", b"m"), Err(Order)));
    w.seat(&[0, 1, 2, 3, 5]);
    assert!(w.coordinator.load().is_none());
    let mut plain = World::ideal(&Profile::row(5, 7, 2).unwrap(), Seeds::Run(11), (0, 0));
    assert_eq!(plain.coordinator.seat(&all, 2), Err(Order));
    let mut h = Form::All.hand(0, 7);
    let (x, y) = (h.draw(), h.draw());
    h.list(&x, &S, &[b"m"]).unwrap();
    assert_eq!(h.w.parties[0].sign(None, &entry(RELEASE, &x.names[0], &[&[0; 32 + 192]])), Err(Malformed));
    let load = Name { batch: h.w.coordinator.load().unwrap(), index: 0 };
    h.w.parties[0].sign(None, &entry(DROP, &load, &[])).unwrap();
    assert_eq!(h.list(&y, &S, &[b"n"]).err(), Some(Used));
}

/// A changed byte of the key, or of the first, second or sixteenth polynomial.
#[test]
fn each_byte_and_each_position_of_release_is_tested() {
    for (rules, n, back, passes) in [
        (0, 2, 385, false),
        (0, 2, 193, false),
        (0, 16, 1, false),
        (0, 2, 8, false),
        (0, 2, 64, false),
        (rule::EACH_TRACE, 2, 1, true),
    ] {
        let (mut w, mut m) =
            (World::ideal(&row(5, 7, 2).chained(), Seeds::Run(12), (rules, 0)).small(n, n), Meter::new(7));
        [false, true].iter().for_each(|kits| w.batch(&mut m, *kits).unwrap());
        w.coordinator.reschedule(n, 1).unwrap();
        let (group, mut turn) = (w.parties[0].group().clone(), w.coordinator.begin(&S, b"", b"m").unwrap());
        for _ in 0..2 {
            let (Turn::List(out) | Turn::Step(out)) = &turn else { panic!() };
            let answer = |j: usize| w.parties[j].sign(Approval::new(&group, &S, b"", b"m"), &out[j]).unwrap();
            let answers: Vec<_> = (0..5).map(answer).collect();
            turn = w.coordinator.round(&answers).unwrap();
        }
        let Turn::Step(mut out) = turn else { panic!() };
        let (at, again) = (out[2].len() - back, out[1].clone());
        assert!(w.parties[1].sign(None, &again).is_ok() && w.parties[1].sign(None, &again) == Err(Malformed));
        assert_eq!(out[2][11], 1);
        out[2][at] ^= 1;
        assert_eq!(w.parties[2].sign(None, &out[2]).is_ok(), passes);
    }
}

/// On three slots the turns of a real load fill two, and vanish in the third.
#[test]
fn turns_vanish_in_the_other_slots() {
    let (p, mut m) = (row(9, 13, 4), Meter::new(13));
    let mut w = World::dealt(&mut m, &p, Seeds::Run(13));
    w.load(&mut m).unwrap();
    let nodes = view::nodes::<Q>(&p, &(0..7).collect::<Vec<_>>());
    let by = points::lagrange::<Q>(&nodes, &[0, 2].map(|s| p.terms.slot::<Q>(s)));
    let at = |s: usize, i: usize| {
        (0..7).fold(0, |x, j| Q::add(x, Q::mul(by[7 * s + j][0], w.parties[j].turns()[i] as u64)))
    };
    let count = w.parties[0].turns().len();
    assert!((0..count).all(|i| at(1, i) == 0) && (0..count).any(|i| at(0, i) != 0));
}

#[test]
fn real_batches_read_the_named_load_of_two() {
    let (p, mut m, all) = (row(5, 7, 2), Meter::new(7), [0, 1, 2, 3, 4, 5, 6]);
    for (sets, at) in [([&S[..], &all], 0), ([&S[..], &all], 1), ([&all, &S[..]], 0), ([&all, &S[..]], 1)] {
        let mut w = World::dealt(&mut m, &p, Seeds::Run(14)).small(4, 8);
        for set in sets {
            w.seat(set);
            w.load(&mut m).unwrap();
        }
        w.seat(sets[at]);
        w.short = true;
        w.sign(&mut m, &S, b"", b"m").unwrap();
    }
}

/// After unload or prune, the coordinator and holder 0 have no attempt or list left, and after prune no kit.
#[test]
fn unload_and_prune_leave_nothing_behind() {
    for (prune, rounds) in [(false, 0), (false, 2), (true, 2)] {
        let (mut w, mut m) =
            (World::ideal(&row(5, 7, 2).chained(), Seeds::Run(15), (0, 0)).small(4, 4), Meter::new(7));
        w.seat(&S);
        [false, true].iter().for_each(|kits| w.batch(&mut m, *kits).unwrap());
        let (group, load) = (w.parties[0].group().clone(), w.coordinator.load().unwrap());
        let mut turn = w.coordinator.begin(&S, b"", b"m").unwrap();
        w.coordinator.unload(&[0; 64]);
        for _ in 0..rounds {
            let (Turn::List(out) | Turn::Step(out)) = &turn else { panic!() };
            let answer = |j: usize| w.parties[j].sign(Approval::new(&group, &S, b"", b"m"), &out[j]).unwrap();
            let answers: Vec<_> = (0..5).map(answer).collect();
            turn = w.coordinator.round(&answers).unwrap();
        }
        if prune {
            w.coordinator.prune(&[0, 1, 2, 3])
        } else {
            w.coordinator.unload(&load)
        }
        assert_eq!(w.coordinator.round(&[]).err(), Some(Order));
        if let (Turn::Step(out), false) = (&turn, prune) {
            w.parties[1].sign(None, &entry(DROP, &Name { batch: load, index: 0 }, &[])).unwrap();
            assert_eq!(w.parties[1].sign(None, &out[1]), Err(Used));
        }
        let owed = w.coordinator.ask();
        w.parties[0].salt(&[1; 64], &owed[0]).unwrap();
        let (free, held) = (w.coordinator.free(), w.parties[0].held());
        assert!(free[0] == 0 && held[0] == 0 && held[2] == 0 && (!prune || held[1] + free[1] == 0));
    }
}

#[test]
fn unload_gives_up_a_batch_on_the_load() {
    let (mut w, mut m) = (World::dealt(&mut Meter::new(7), &row(5, 7, 2), Seeds::Run(16)), Meter::new(7));
    w.load(&mut m).unwrap();
    let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[2; 64], &[]).unwrap()).collect();
    w.coordinator.request(&Body { kits: false, count: 1, short: true }, &salts).unwrap();
    w.coordinator.unload(&w.coordinator.load().unwrap());
    assert_eq!(w.coordinator.batch(&[]).err(), Some(Order));
}
