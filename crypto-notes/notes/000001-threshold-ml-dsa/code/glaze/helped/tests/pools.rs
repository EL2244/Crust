//! Table 5 of the specification up to Ready: each test refuses a changed message or a step out of order, beside a
//! twin that passes.
#![allow(clippy::type_complexity)]
#[allow(dead_code)]
mod common;
use common::rig::{ACTIVE, LAYOUT, World, ramp, second, teams, triangle};
use common::{Fail, Source};
use glaze_helped::Abort::{self, Malformed, Refused, Test};
use glaze_helped::Layout;
use glaze_helped::coordinator::{After, Coordinator};
use glaze_helped::names;
use glaze_helped::session::Pool;
use harness::Meter;
use harness::seed::Seeds;
use pingo::engine::{self, Coins};
use pingo::hash;

/// A pool in which the coordinator's message of one step to one place is changed. It gives the step that refused,
/// the first place that did and why.
fn refused(
    w: &World,
    step: usize,
    place: usize,
    change: impl Fn(&mut Vec<u8>) + 'static,
) -> Option<(&'static str, usize, String)> {
    let (mut meter, party) = (Meter::new(w.n()), w.keys[place].party());
    meter.tamper(move |hop, mut m| {
        if (hop.step, hop.party, hop.from_party) == (step, party, false) {
            change(&mut m);
        }
        Some(m)
    });
    match common::pool(&mut meter, &w.keys, LAYOUT, Source::Middle(0), Seeds::Fixed("rig"), 0, &|_, _| {}) {
        Ok(_) => None,
        Err(Fail::Party(step, place, why)) => Some((step, place, why)),
        Err(other) => panic!("{other:?}"),
    }
}

fn at(step: &'static str, place: usize, why: Abort) -> Option<(&'static str, usize, String)> {
    Some((step, place, format!("Aborted({why:?})")))
}

#[test]
fn the_twins_pass() {
    for w in [ramp(), triangle(), teams()] {
        assert_eq!(refused(w, 0, 0, |_| {}), None);
        let mut run = w.passing();
        assert!(run.whole(0).signs() && run.whole(1).signs());
    }
}

/// (C1).
#[test]
fn name_refuses_another_set_or_size() {
    for w in [ramp(), triangle()] {
        assert_eq!(refused(w, 0, 1, |m| m[8] = 5), at("name", 1, Refused));
        assert_eq!(refused(w, 0, 1, |m| m.swap(0, 2)), at("name", 1, Refused));
        assert_eq!(refused(w, 0, 2, |m| m[10] = 0), at("name", 2, Refused));
        assert_eq!(refused(w, 0, 2, |m| m[12] = 0), at("name", 2, Refused));
        assert_eq!(refused(w, 0, 2, |m| m[10] = 3), at("name", 2, Refused));
        assert_eq!(refused(w, 0, 2, |m| m[12] = 3), at("name", 2, Refused));
        assert_eq!(refused(w, 0, 3, |m| m.push(0)), at("name", 3, Malformed));
        assert_eq!(refused(w, 0, 3, |m| m.truncate(m.len() - 1)), at("name", 3, Malformed));
        let key = &w.keys[0];
        let name = |layout| {
            Pool::name(key.clone(), &names::request(key.set(), layout, key.active()), layout, &[1; 64])
        };
        assert!(name(Layout { blocks: 256, attempts: 256 }).is_ok_and(|x| x.1 != [1; 32]));
        assert_eq!(name(Layout { blocks: 256, attempts: 257 }).err(), Some(Refused));
    }
}

/// (C1) on A: another set that can be active, a set that misses a team, another order, no set, and a set on a ramp.
#[test]
fn name_refuses_another_named_set() {
    for place in [0, 4] {
        assert_eq!(refused(triangle(), 0, place, |m| m[18] = 2), at("name", place, Refused));
        assert_eq!(refused(triangle(), 0, place, |m| m.swap(14, 16)), at("name", place, Refused));
        assert_eq!(refused(triangle(), 0, place, |m| m.truncate(14)), at("name", place, Malformed));
        assert_eq!(refused(ramp(), 0, place, |m| m.extend([0, 0, 1, 0, 2, 0])), at("name", place, Malformed));
    }
    for place in [1, 6] {
        assert_eq!(refused(teams(), 0, place, |m| m[22] = 0), at("name", place, Refused));
        assert_eq!(refused(teams(), 0, place, |m| m[24] = 0), at("name", place, Refused));
        assert_eq!(refused(teams(), 0, place, |m| m[32] = 24), at("name", place, Refused));
    }
}

/// (A1): a signer loads no key for a set that misses a team, a pair or a corner, or that lies outside the signer set.
#[test]
fn a_named_set_must_be_one_that_can_be_active() {
    let on = |w: &World, i: usize, active: &[usize]| w.stores[i].key(w.keys[0].set(), active).err();
    assert_eq!([on(teams(), 1, &[1, 5, 9, 13, 17, 24]), on(triangle(), 0, &[0, 1, 2])], [None; 2]);
    for active in
        [&[0, 1, 9, 13, 17, 21][..], &[1, 5, 9, 13, 17, 22], &[1, 5, 9, 13, 17], &[1, 5, 9, 13, 21, 17], &[]]
    {
        assert_eq!(on(teams(), 1, active), Some(Refused));
    }
    for active in [&[0, 2, 4][..], &[0, 1, 3], &[0, 1, 2, 4], &[0, 1, 5]] {
        assert_eq!(on(triangle(), 0, active), Some(Refused));
    }
    assert_eq!(
        [on(ramp(), 0, &[]), on(ramp(), 0, &[0, 1, 2]), on(teams(), 3, &ACTIVE)],
        [None, Some(Refused), Some(Refused)]
    );
}

/// pid hashes the named set: two pools on one list of fresh bytes and two sets have two names.
#[test]
fn the_name_hashes_the_named_set() {
    let (w, list) = (triangle(), [[7; 32]; 5].map(|x| x.to_vec()));
    let pid = |active: &[usize]| {
        let mut c = Coordinator::new(w.keys[0].group().clone(), w.keys[0].set(), active, LAYOUT).unwrap().0;
        c.named(&list).unwrap();
        *c.names()[0]
    };
    assert!(pid(&[0, 3, 4]) == pid(&[0, 3, 4]) && pid(&[0, 3, 4]) != pid(&[0, 1, 4]));
    let key = &w.keys[0];
    let request = names::request(key.set(), LAYOUT, key.active());
    let (mut pool, fresh) = Pool::name(key.clone(), &request, LAYOUT, &[1; 64]).unwrap();
    let list = [fresh, vec![7; 128]].concat();
    let named = pingo::names::pool(&key.group().kid, &request, &list);
    assert_eq!(pool.start_dealt(&list), Ok(named));
}

/// (C2), on places that follow the named set.
#[test]
fn a_list_must_hold_the_own_bytes() {
    for w in [ramp(), triangle()] {
        assert_eq!(refused(w, 1, 2, |m| m[64] ^= 1), at("start", 2, Refused));
        assert_eq!(refused(w, 1, 2, |m| m[95] ^= 1), at("start", 2, Refused));
        assert_eq!(refused(w, 1, 2, |m| m[64..128].rotate_left(32)), at("start", 2, Refused));
        assert_eq!(refused(w, 1, 2, |m| m.truncate(128)), at("start", 2, Malformed));
        assert_eq!(refused(w, 1, 2, |m| m.push(0)), at("start", 2, Malformed));
        let sent = |i| hash::bytes::<32>("pingo/fresh", &[&Seeds::Fixed("rig").get::<64>("name", i, 1)]);
        let earlier: Vec<u8> = w.keys[0].order().iter().flat_map(|&i| sent(i)).collect();
        assert_eq!(refused(w, 1, 0, move |m| m.clone_from(&earlier)), at("start", 0, Refused));
        // Another signer's bytes give another name, and so another toss.
        assert_eq!(refused(w, 1, 4, |m| m[0] ^= 1), at("ready", 4, Test));
    }
}

/// (C4) and lst.
#[test]
fn the_toss_binds_all_roots() {
    for w in [ramp(), triangle()] {
        assert_eq!(refused(w, 3, 4, |m| *m.last_mut().unwrap() ^= 1), at("ready", 4, Test));
        assert_eq!(refused(w, 3, 4, |m| m[5] ^= 1), at("ready", 4, Test));
        // The polynomial passes through the first three points, so a false list there shows at the others.
        assert_eq!(refused(w, 3, 0, |m| m[5] ^= 1), at("ready", 3, Test));
        assert_eq!(refused(w, 3, 1, |m| m.truncate(m.len() - 1)), at("toss", 1, Malformed));
        assert_eq!(refused(w, 3, 1, |m| m.push(0)), at("toss", 1, Malformed));
    }
}

/// (C5).
#[test]
fn the_polynomial_is_tested_and_has_one_form() {
    for (w, place) in [(ramp(), 2), (triangle(), 4)] {
        for c in 0..3 {
            assert_eq!(refused(w, 4, place, move |m| m[32 * c] ^= 1), at("ready", place, Test));
            let other = move |m: &mut Vec<u8>| second(&mut m[32 * c..32 * c + 32]);
            assert_eq!(refused(w, 4, place, other), at("ready", place, Malformed));
        }
        assert_eq!(refused(w, 4, place, |m| m.extend([0; 32])), at("ready", place, Malformed));
        assert_eq!(refused(w, 4, place, |m| m.truncate(64)), at("ready", place, Malformed));
    }
}

/// A signer with another coin or another digest of the engine holds another tr. Then no block gets past Score, whether
/// it approves or helps.
#[test]
fn unequal_coins_release_nothing() {
    let cases: [(fn(&mut Coins), bool); 3] =
        [(|_| {}, true), (|c| c.masked[3] ^= 1, false), (|c| c.digest[0] ^= 1, false)];
    for (change, same) in cases {
        let with = |place: usize| {
            let at = |p: usize, c: &mut Coins| _ = (p == place).then(|| change(c));
            let (mut c, mut pools, tossed) = ramp().tossed(&at);
            let toss = c.tossed(&tossed.points).unwrap();
            pools.iter_mut().for_each(|p| p.ready(&toss).unwrap());
            ramp().with(c, pools)
        };
        for place in [3, 4] {
            let mut run = with(place);
            let request = run.before_score(0).1;
            assert_eq!(run.scores(0, &request).err(), (!same).then_some(Test));
        }
    }
}

#[test]
fn steps_of_a_pool_run_once_and_in_order() {
    for w in [ramp(), triangle()] {
        let (mut c, mut pools, tossed) = w.tossed(&|_, _| {});
        let (toss, list) = (c.tossed(&tossed.points).unwrap(), &tossed.list);
        // A step of a block on a pool that is not ready changes nothing.
        assert_eq!(pools[1].commit(&[0, 0], &[1; 32]).err(), Some(Refused));
        assert_eq!(pools[1].help(&[0, 0]).err(), Some(Refused));
        assert_eq!(pools[1].answer(&[0, 0]).err(), Some(Refused));
        assert_eq!(pools[1].ahead(0).err(), Some(Refused));
        pools[1].close(0);
        assert!(pools[1].ready(&toss).is_ok() && pools[1].commit(&[0, 0], &[1; 32]).is_ok());
        // A repeated step ends the pool.
        assert_eq!(pools[0].toss(&tossed.lists[0]).err(), Some(Refused));
        assert_eq!(pools[0].ready(&toss).err(), Some(Refused));
        assert_eq!(pools[2].start(list).err(), Some(Refused));
        assert_eq!(pools[2].ready(&toss).err(), Some(Refused));
        assert!(pools[1].ready(&toss).err() == Some(Refused) && pools[1].stored() == 0);
        assert_eq!(pools[1].commit(&[1, 0], &[1; 32]).err(), Some(Refused));
        // A failed test ends it too.
        assert_eq!((pools[4].ready(&[0; 96]).err(), pools[4].stored()), (Some(Test), 0));
        assert_eq!(pools[4].ready(&toss).err(), Some(Refused));
    }
}

/// The signers that pass the engine, where place 1 takes a further call on the list or the reply of each round, and
/// the last reply to place 1 may change.
fn engine(
    w: &World,
    further: &dyn Fn(usize, &mut Pool, &[u8], &[u8]),
    last: &dyn Fn(&mut Pool, &mut Vec<u8>),
) -> usize {
    let keys = &w.keys;
    let (mut c, request) =
        Coordinator::new(keys[0].group().clone(), keys[0].set(), keys[0].active(), LAYOUT).unwrap();
    let name = |p: usize| Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..keys.len()).map(name).unzip();
    let list = c.named(&fresh).unwrap();
    let mut sent: Vec<_> = pools.iter_mut().map(|p| p.start(&list).unwrap()).collect();
    for round in 1.. {
        match c.coins(&sent) {
            Ok(After::Coins(reply)) => {
                assert!(!pools[0].roots_due());
                further(round, &mut pools[1], &list, &reply);
                let Ok(next) = pools.iter_mut().map(|p| p.coins(&reply)).collect() else { break };
                sent = next;
            }
            Ok(After::Roots(mut each)) => {
                assert!(pools[0].roots_due());
                last(&mut pools[1], &mut each[1]);
                return pools.iter_mut().zip(each).filter_map(|(p, m)| p.roots(&m, &[9; 32]).ok()).count();
            }
            Err(_) => break,
        }
    }
    0
}

#[test]
fn the_engine_takes_one_list_and_each_reply_once() {
    for w in [ramp(), triangle()] {
        let rounds = std::cell::Cell::new(0);
        assert_eq!(engine(w, &|r, _, _, _| rounds.set(r), &|_, _| {}), 5);
        for at in 1..=rounds.get() {
            let list =
                |r, p: &mut Pool, list: &[u8], _: &[u8]| assert!(r != at || p.start(list) == Err(Refused));
            let reply = |r, p: &mut Pool, _: &[u8], reply: &[u8]| _ = (r == at).then(|| p.coins(reply));
            let early = |r, p: &mut Pool, _: &[u8], m: &[u8]| {
                assert!(r != at || p.roots(m, &[9; 32]) == Err(Refused))
            };
            let ends = [&list as &dyn Fn(usize, &mut Pool, &[u8], &[u8]), &reply, &early];
            assert_eq!(ends.map(|x| engine(w, x, &|_, _| {})), [0; 3], "round {at}");
        }
        // A call in the wrong step reads no reply.
        assert_eq!(
            engine(w, &|r, p, _, _| assert!(r != 1 || p.roots(&[], &[9; 32]) == Err(Refused)), &|_, _| {}),
            0
        );
        assert_eq!(engine(w, &|_, _, _, _| {}, &|p, _| assert_eq!(p.coins(&[0; 32]), Err(Refused))), 4);
        // (N3), and the last reply at the step Coins.
        assert_eq!(engine(w, &|_, _, _, _| {}, &|_, m| m[0] ^= 1), 4);
        assert_eq!(engine(w, &|_, _, _, _| {}, &|p, m| assert_eq!(p.coins(m), Err(Refused))), 4);
    }
}

/// The signers that pass the engine if the reply of one round is changed, for place 1 or for all places, and the first
/// refusal at Coins, or else the refusal of place 1 at Roots.
fn lied(w: &World, at: usize, all: bool, lie: &dyn Fn(&mut Vec<u8>)) -> (usize, Option<Abort>) {
    let keys = &w.keys;
    let (mut c, request) =
        Coordinator::new(keys[0].group().clone(), keys[0].set(), keys[0].active(), LAYOUT).unwrap();
    let name = |p: usize| Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..keys.len()).map(name).unzip();
    let list = c.named(&fresh).unwrap();
    let mut sent: Vec<_> = pools.iter_mut().map(|p| p.start(&list).unwrap()).collect();
    for round in 1.. {
        let (mut each, last) = match c.coins(&sent).unwrap() {
            After::Coins(reply) => (vec![reply; keys.len()], false),
            After::Roots(each) => (each, true),
        };
        each.iter_mut()
            .enumerate()
            .filter(|(p, _)| round == at && (all || *p == 1))
            .for_each(|(_, m)| lie(m));
        if last {
            let ends: Vec<_> = pools.iter_mut().zip(each).map(|(p, m)| p.roots(&m, &[9; 32]).err()).collect();
            return (ends.iter().filter(|x| x.is_none()).count(), ends[1]);
        }
        match pools.iter_mut().zip(&each).map(|(p, m)| p.coins(m)).collect() {
            Ok(next) => sent = next,
            Err(why) => return (0, Some(why)),
        }
    }
    unreachable!()
}

/// (N1), and a flipped bit in each round, also on named sets. A lie before Verdict leaves no signer passing, and a lie
/// in Verdict stops its target. (N2) rests on the tests of pingo.
#[test]
fn each_round_of_the_engine_finds_a_lie() {
    for w in [ramp(), triangle(), teams()] {
        let (row, t) = (w.keys[0].group().d.row, w.keys.len());
        let (last, mut filled) = (27 + engine::levels(&row, LAYOUT).len(), 0);
        assert_eq!(lied(w, 0, true, &|_| {}), (t, None));
        for at in 1..=last {
            let left = if at == last { t - 1 } else { 0 };
            assert_eq!(lied(w, at, false, &|m| m[0] ^= 1), (left, Some(Test)), "round {at}");
            assert_eq!(lied(w, at, true, &|m| m[0] ^= 2), (0, Some(Test)), "round {at}");
            if t == 5 {
                assert_eq!(lied(w, at, false, &|m| m.push(0)), (left, Some(Malformed)));
                assert_eq!(lied(w, at, false, &|m| m.truncate(m.len() - 1)), (left, Some(Malformed)));
            }
            if !engine::message_bits(&row, LAYOUT, at).is_multiple_of(8) {
                filled += 1;
                assert_eq!(lied(w, at, false, &|m| *m.last_mut().unwrap() |= 128), (0, Some(Malformed)));
            }
        }
        assert!(filled > 0);
    }
}

/// The engine on a named set masks each coin with the bits of the named signers: pools on the engine sign.
#[test]
fn coins_of_the_engine_fit_the_named_set() {
    for w in [triangle(), teams()] {
        let mut run = w.ready(Layout { blocks: 3, attempts: 12 }, Source::Engine, &|_, _| {});
        let called = (0..3).find_map(|b| Some((b, run.before_prove(b, 0)?)));
        let (b, (mut s, _, request)) = called.expect("an attempt passes");
        let proofs = run.proofs(b, &request).unwrap();
        let each = run.coordinator.proved(&mut s, &proofs).unwrap();
        let replies = run.answers(&each).unwrap();
        assert!(run.end(b, s, &replies).all());
    }
}

/// (C3). The long kappa comes from module lab.
#[cfg(feature = "lab")]
#[test]
fn a_long_kappa_is_not_sent() {
    use glaze_helped::lab::Cheat;
    let long = |p: usize, x: &mut Pool| x.cheat(Cheat { long_kappa: p == 1, ..Cheat::default() });
    let (meter, seeds) = (&mut Meter::new(5), Seeds::Fixed("rig"));
    let pool = common::pool(meter, &ramp().keys, LAYOUT, Source::Middle(0), seeds, 0, &long);
    assert!(matches!(pool, Err(Fail::Party("roots", 1, why)) if why == "Aborted(Own)"));
}

/// Lists that are short or long, sets that are no pool and steps out of order give the coordinator a refusal.
#[test]
fn the_coordinator_tests_sets_and_counts() {
    let (w, key) = (triangle(), &triangle().keys[0]);
    let new = |set: &[usize], active: &[usize], blocks, attempts| {
        Coordinator::new(key.group().clone(), set, active, Layout { blocks, attempts }).err()
    };
    let all = [0, 1, 2, 3, 4];
    assert_eq!(new(&all, &[0, 3, 4], 256, 256), None);
    for (blocks, attempts) in [(0, 1), (1, 0), (256, 257), (1 << 16, 1), (1, 1 << 16)] {
        assert_eq!(new(&all, &[0, 3, 4], blocks, attempts), Some(Refused));
    }
    assert_eq!(
        [new(&all, &[0, 2, 4], 1, 1), new(&all, &[], 1, 1), new(&all[..4], &[0, 2, 3], 1, 1)],
        [Some(Refused); 3]
    );
    let changed = |list: &Vec<Vec<u8>>, at: usize| {
        let mut out = [list.clone(), list.clone(), list.clone(), list.clone()];
        out[0].pop();
        out[1][at].push(0);
        out[2][at].pop();
        out[3].push(list[at].clone());
        out
    };
    let (mut c, request) = Coordinator::new(key.group().clone(), key.set(), key.active(), LAYOUT).unwrap();
    let name = |p: usize| Pool::name(w.keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(name).unzip();
    assert!(changed(&fresh, 4).iter().all(|x| c.named(x).err() == Some(Malformed)));
    let list = c.named(&fresh).unwrap();
    let pid = pools.iter_mut().map(|p| p.start_dealt(&list).unwrap()).last().unwrap();
    let masked = common::deal_coins(&w.keys, &pid, LAYOUT, Source::Middle(0), &[0; 32]);
    let coins = || Coins { masked: masked.clone(), digest: [0; 64] };
    let roots: Vec<_> = pools.iter_mut().map(|x| x.coins_dealt(coins(), &[9; 32]).unwrap()).collect();
    assert!(roots[3].is_empty() && roots[4].is_empty(), "idle signers of a named set send an empty message");
    assert_eq!(c.rooted(&roots).err(), Some(Refused));
    assert_eq!(c.committed(0, &[]).err(), Some(Refused));
    c.coins_dealt(coins());
    assert!(changed(&roots, 2).iter().all(|x| c.rooted(x).err() == Some(Malformed)));
    let lists = c.rooted(&roots).unwrap();
    let points: Vec<_> = pools.iter_mut().zip(&lists).map(|(p, m)| p.toss(m).unwrap()).collect();
    assert!(changed(&points, 4).iter().all(|x| c.tossed(x).err() == Some(Malformed)));
    assert!(c.tossed(&points).is_ok());
}
