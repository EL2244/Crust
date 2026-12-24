//! Tests of the relay, of the record of pools, of a plan and of claims at late places, each beside a twin that passes.
#[path = "common/claims.rs"]
mod claims;
#[allow(dead_code)]
mod common;

use claims::{claim, stocked};
use common::keys::keygen;
use common::pools::pool;
use harness::Meter;
use harness::seed::Seeds;
use ogive::Form::{Pairs, Three};
use ogive::{Abort, Coordinator, Made, Name, Next, Plan, PoolRelay};

const REFUSED: Result<Name, Abort> = Err(Abort::Refused);

#[test]
fn the_relay_refuses_a_reply_of_another_length_in_each_round() {
    for (form, row, t, n, team, kits) in [(Three, 1, 2, 3, 0, 16), (Pairs, 13, 3, 4, 3, 0)] {
        let seeds = Seeds::Fixed("relay");
        let w = keygen(&mut Meter::new(n), form, row, t, n, team, seeds).unwrap();
        let (mut relay, request) = PoolRelay::begin(&w.group, (1 << n) - 1, 16, kits).unwrap();
        let places = relay.places().to_vec();
        let signer = |a: usize| &w.signers[usize::from(places[a]) - 1];
        let toss = |a: usize| signer(a).toss(&request, &seeds.get("pool", a, 0)).unwrap();
        let (mut states, mut replies): (Vec<_>, Vec<_>) = (0..places.len()).map(toss).unzip();
        let mut rounds = 0;
        while !relay.finished() {
            for a in 0..places.len() {
                let (mut longer, mut shorter) = (replies.clone(), replies.clone());
                longer[a].push(0);
                shorter[a].pop();
                assert_eq!(relay.round(&longer), Err(Abort::Malformed), "round {rounds}");
                assert_eq!(relay.round(&shorter), Err(Abort::Malformed), "round {rounds}");
            }
            let requests = relay.round(&replies).unwrap();
            let steps = states.into_iter().enumerate().map(|(a, m)| m.step(signer(a), &requests[a]).unwrap());
            let next = steps.filter_map(|made| match made {
                Made::Round(m, message) => Some((*m, message)),
                Made::Kept(_) => None,
            });
            (states, replies) = next.unzip();
            rounds += 1;
        }
        assert!(states.is_empty() && rounds >= if form == Three { 30 } else { 1 });
    }
}

#[test]
fn a_list_needs_places_in_each_stage_and_a_short_context() {
    let mut run = stocked(Pairs, 13, Seeds::Fixed("plan"), 16);
    let (pool, plan, free) = (run.pools[0], Plan { places: 4, first: 2, later: 2, slots: 0 }, run.c.free());
    for (plan, ctx) in [(Plan { first: 0, ..plan }, 0), (Plan { later: 0, ..plan }, 0), (plan, 256)] {
        let refused = run.c.list(&pool, run.approvers, plan, &vec![1; ctx], b"m").err();
        assert_eq!((refused, run.c.free()), (Some(Abort::Refused), free));
    }
    assert!(run.c.list(&pool, run.approvers, plan, &[1; 255], b"m").is_ok());
}

#[test]
fn the_coordinator_records_a_pool_once() {
    for (form, row, t, n, team, kits) in [(Three, 1, 2, 3, 0, 16), (Pairs, 13, 3, 4, 3, 0)] {
        let (seeds, set) = (Seeds::Fixed("once"), (1 << n) - 1);
        let w = keygen(&mut Meter::new(n), form, row, t, n, team, seeds).unwrap();
        let signers: Vec<_> = w.signers.iter().collect();
        let seen = |k| pool(&mut Meter::new(n), &w.group, &signers, set, (16, kits), seeds, k).unwrap().1;
        // A run on the same bytes gives the same record again.
        let ([first, again, late], new) = ([(); 3].map(|()| [seen(0), seen(1)]), seen(2));
        let mut c = Coordinator::new(w.group, set).unwrap();
        let names = first.map(|x| c.keep(x).unwrap());
        assert_eq!(again.map(|x| c.keep(x)), [REFUSED; 2]);
        names.iter().for_each(|name| c.forget(name));
        assert_eq!(late.map(|x| c.keep(x)), [REFUSED; 2]);
        assert!(names.iter().all(|name| c.left(name).is_err()));
        // The twin: a new pool is recorded.
        assert_eq!(Ok(new.name()), c.keep(new));
    }
}

#[test]
fn a_false_claim_past_the_eighth_place_opens_no_seal() {
    let seeds = Seeds::Fixed("late 19");
    let (passed, _, opens) = claim(seeds, 16, |k| k);
    assert!(passed > 9 && opens == [true; 3], "the twin: a true claim at place {passed}");
    assert_eq!(claim(seeds, 16, |_| 9).2, [false; 3]);
}

#[test]
fn two_changes_of_a_showing_do_not_cancel() {
    for changed in [false, true] {
        let mut run = stocked(Pairs, 13, Seeds::Fixed("showing"), 64);
        let (plan, g) = (Plan { places: 64, first: 64, later: 1, slots: 0 }, run.c.group());
        let (did, gid) = (*g.description_id(), *g.gid());
        let (s, ask) = run.c.list(&run.pools[0], run.approvers, plan, b"", b"m").unwrap();
        let list = |(i, k): (usize, &mut ogive::Keeper)| match run.approvers >> i & 1 {
            1 => k.list(&ask, &did, &gid, i as u16 + 1, run.set, b"", b"m").unwrap(),
            _ => k.help(&ask).unwrap(),
        };
        let r: Vec<_> = run.ks.iter_mut().enumerate().map(list).collect();
        let Next::Test(s, x) = s.step(&mut run.c, &r).unwrap() else { panic!("a stage") };
        let r: Vec<_> = run.ks.iter_mut().zip(&x).map(|(k, x)| k.flags(x).unwrap()).collect();
        let Next::Call(_, mut x) = s.step(&mut run.c, &r).unwrap() else { panic!("a pass") };
        (17..19).for_each(|at| x[0][at] ^= u8::from(changed));
        assert_eq!(run.ks[0].call(&x[0]).err(), changed.then_some(Abort::Nobody));
    }
}

#[test]
fn the_coordinator_refuses_a_block_out_of_range_and_missing_replies() {
    let mut run = stocked(Pairs, 13, Seeds::Fixed("range"), 16);
    run.pool(&mut Meter::new(4), 80, 0).unwrap();
    let pool = run.pools[1];
    for (count, fine) in [(0, false), (65, false), (64, true), (17, false), (16, true)] {
        let block = run.c.commit(&pool, count).map(|x| x.0);
        assert_eq!(block.as_ref().err(), (!fine).then_some(&Abort::Refused), "{count}");
        assert!(block.is_err() || block.unwrap().committed(&run.c, &[]).err() == Some(Abort::Refused));
    }
}

#[test]
fn a_list_names_no_attempt_twice_at_any_two_places() {
    for (form, row) in [(Three, 1), (Pairs, 13)] {
        let mut run = stocked(form, row, Seeds::Fixed("twice"), 16);
        let plan = Plan { places: 3, first: 2, later: 1, slots: 0 };
        let (did, gid) = (*run.c.group().description_id(), *run.c.group().gid());
        let (_, ask) = run.c.list(&run.pools[0], run.approvers, plan, b"", b"m").unwrap();
        let k = &mut run.ks[run.approvers.trailing_zeros() as usize];
        let i = k.signer().party();
        // The attempts start at byte 23, in three bytes each.
        for (from, to) in [(0, 1), (1, 2), (0, 2)] {
            let mut twice = ask.clone();
            twice.copy_within(23 + 3 * from..26 + 3 * from, 23 + 3 * to);
            assert_eq!(k.list(&twice, &did, &gid, i, run.set, b"", b"m"), Err(Abort::Refused));
        }
        assert!(k.list(&ask, &did, &gid, i, run.set, b"", b"m").is_ok());
    }
}
