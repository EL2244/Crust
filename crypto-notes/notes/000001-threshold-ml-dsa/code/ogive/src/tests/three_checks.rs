//! Each check of blocks, lists and stages refuses, beside a twin that passes.
use super::World;
use super::three::{ask_list, ask_score, counter, fresh, list, second_pool, world};
use crate::block::put_head;
use crate::pack::join;
use crate::switch::{Rule, without};
use crate::{Abort, Form::Three, Keeper, Next, Plan, lab};

fn flip(b: &[u8], at: usize) -> Vec<u8> {
    let mut out = b.to_vec();
    out[at] ^= 1;
    out
}

#[test]
fn commit_tests_the_pool_the_counter_and_the_size() {
    let mut w = world("commit");
    let (k, pool) = (&mut w.ks[0], w.pool);
    assert!(k.commit(&put_head(&pool, 2, 2)).is_ok());
    for (first, count) in [(2, 2), (3, 1), (0, 1), (4, 0), (4, 65), (4095, 2)] {
        assert_eq!(k.commit(&put_head(&pool, first, count)), Err(Abort::Refused));
    }
    assert_eq!(k.commit(&put_head(&[0; 16], 4, 1)), Err(Abort::Refused));
    assert_eq!(k.commit(&join(&put_head(&pool, 4, 1), &[0])), Err(Abort::Malformed));
    assert!(k.commit(&put_head(&pool, 4, 1)).is_ok() && k.commit(&put_head(&pool, 4095, 1)).is_ok());
}

/// Runs a block in which change alters the Open and the Take request of place 0. It gives both results, and whether a
/// true request still passes right after its step.
fn block(change: impl Fn(usize, &[u8]) -> Vec<u8>) -> (Result<(), Abort>, Result<(), Abort>, bool) {
    let mut w = world("block");
    let (b, ask) = w.c.commit(&w.pool, 2).unwrap();
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
    let (b, asks) = b.committed(&w.c, &r).unwrap();
    let twin = || {
        let mut x = world("block");
        x.ks.iter_mut().for_each(|k| drop(k.commit(&ask)));
        x
    };
    let r = twin().each(&asks, Keeper::open);
    let take = b.opened(&mut w.c, &r).unwrap();
    let k = &mut w.ks[0];
    let (one, two) = (k.open(&change(0, &asks[0])).map(drop), k.take(&change(1, &take)));
    assert_eq!(k.free(), 2 * usize::from(two.is_ok()));
    let mut other = twin();
    drop(other.ks[0].open(&change(0, &asks[0])));
    (one, two, k.take(&take).is_ok() || other.ks[0].open(&asks[0]).is_ok())
}
#[test]
fn open_and_take_test_lengths_digests_and_seeds_once() {
    let only =
        |step: usize, f: fn(&[u8]) -> Vec<u8>| block(move |s, b| if s == step { f(b) } else { b.to_vec() });
    let gone = Err(Abort::Refused);
    assert_eq!(block(|_, b| b.to_vec()), (Ok(()), Ok(()), false));
    assert_eq!(only(0, |b| flip(b, 19)), (Err(Abort::Coordinator), gone, false));
    assert_eq!(only(0, |b| flip(b, 18)), (gone, gone, false));
    assert_eq!(only(0, |b| join(b, &[0])), (Err(Abort::Malformed), gone, false));
    assert_eq!(only(0, |b| flip(b, 19 + 64)), (Ok(()), Err(Abort::Coordinator), false));
    assert_eq!(only(1, |b| flip(b, 19)), (Ok(()), Err(Abort::Coordinator), false));
    assert_eq!(only(1, |b| flip(b, 19 + 96)), (Ok(()), Err(Abort::Coordinator), false));
    assert_eq!(only(1, |b| flip(b, 18)), (Ok(()), gone, false));
    assert_eq!(only(1, |b| b[..b.len() - 1].to_vec()), (Ok(()), Err(Abort::Malformed), false));
    assert_eq!(without(Rule::OwnSeed, || only(1, |b| flip(b, 19))), (Ok(()), Ok(()), false));
}
#[test]
fn a_second_open_and_an_early_take_spend_the_block() {
    for early in [true, false] {
        let mut w = world("order");
        let (b, ask) = w.c.commit(&w.pool, 1).unwrap();
        let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
        let (b, asks) = b.committed(&w.c, &r).unwrap();
        if early {
            assert_eq!(w.ks[0].take(&join(&ask, &[0; 144])), Err(Abort::Refused));
            assert_eq!(w.ks[0].open(&asks[0]), Err(Abort::Refused));
        } else {
            let r = w.each(&asks, Keeper::open);
            let take = b.opened(&mut w.c, &r).unwrap();
            assert_eq!(w.ks[0].open(&asks[0]), Err(Abort::Refused));
            assert_eq!((w.ks[0].take(&take), w.ks[1].take(&take)), (Err(Abort::Refused), Ok(())));
        }
    }
}
#[test]
fn two_sums_keep_the_seeds_shut() {
    let mut w = world("sums");
    let (b, ask) = w.c.commit(&w.pool, 1).unwrap();
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
    let (b, mut asks) = b.committed(&w.c, &r).unwrap();
    asks[0] = flip(&asks[0], 19 + 192);
    let r = w.each(&asks, Keeper::open);
    assert_eq!(b.opened(&mut w.c, &r), Err(Abort::Nobody));
}

#[test]
fn list_tests_pool_set_approvers_attempts_and_approval() {
    let mut w = world("list");
    w.stock(4);
    let (pool, k) = (w.pool, &mut w.ks[0]);
    let good = ask_list(&[pool], 7, &[(0, 0), (0, 1)], b"m");
    let refused = [
        ask_list(&[[0; 16], pool], 7, &[(1, 0)], b"m"),
        ask_list(&[pool], 3, &[(0, 0)], b"m"),
        ask_list(&[pool], 11, &[(0, 0)], b"m"),
        ask_list(&[pool], 7, &[(0, 0), (0, 0)], b"m"),
        ask_list(&[pool, pool], 7, &[(0, 0), (1, 0)], b"m"),
        ask_list(&[pool], 7, &[(0, 4)], b"m"),
        ask_list(&[pool, [0; 16]], 7, &[(1, 0)], b"m"),
        ask_list(&[pool], 7, &[(0, 0)], b"other"),
        flip(&good, 20),
    ];
    refused.iter().for_each(|x| assert_eq!(k.approve(x, 7, b"", b"m"), Err(Abort::Refused)));
    assert_eq!(k.approve(&flip(&good, 16), 6, b"", b"m"), Err(Abort::Refused));
    assert_eq!(k.approve(&good, 6, b"", b"m"), Err(Abort::Refused));
    assert_eq!(k.approve(&good, 7, b"c", b"m"), Err(Abort::Refused));
    assert_eq!(k.help(&good), Err(Abort::Refused));
    for at in [vec![], vec![(0, 0); 65], vec![(1, 0)]] {
        assert_eq!(k.approve(&ask_list(&[pool], 7, &at, b"m"), 7, b"", b"m"), Err(Abort::Malformed));
    }
    assert!(k.free() == 4 && k.approve(&good, 7, b"", b"m").is_ok() && k.free() == 2);
    assert_eq!(k.approve(&good, 7, b"", b"m"), Err(Abort::Refused));
    assert_eq!(k.approve(&ask_list(&[pool], 7, &[(0, 2), (0, 1)], b"m"), 7, b"", b"m"), Err(Abort::Refused));
}

#[test]
fn score_tests_coin_places_and_kits_and_a_refusal_closes_the_list() {
    type Change = fn(&[u8; 16], u16, &[u8]) -> Vec<u8>;
    let cases: [(Change, Result<(), Abort>); 10] = [
        (|n, kit, c| ask_score(n, 3, kit, c), Ok(())),
        (|n, kit, c| ask_score(n, 3, kit, &flip(c, 32)), Ok(())),
        (|n, kit, c| ask_score(n, 3, kit, &flip(c, 0)), Err(Abort::Nobody)),
        (|n, kit, c| ask_score(n, 3, kit, &flip(c, 64)), Err(Abort::Nobody)),
        (|n, kit, c| ask_score(n, 3, kit, &c[..95]), Err(Abort::Malformed)),
        (|n, kit, c| ask_score(n, 0, kit, c), Err(Abort::Refused)),
        (|n, kit, c| ask_score(n, 4, kit, c), Err(Abort::Refused)),
        (|n, kit, c| ask_score(n, 3, kit - 1, c), Err(Abort::Refused)),
        (|n, _, c| ask_score(n, 3, 4094, c), Err(Abort::Refused)),
        (|n, _, _| n.to_vec(), Err(Abort::Malformed)),
    ];
    let mut w = world("score");
    for (change, result) in cases {
        let ((name, coin), kit) = (fresh(&mut w, 3), counter(&w));
        assert_eq!(w.ks[0].score(&change(&name, kit, &coin)).map(drop), result);
        assert_eq!(w.ks[0].lists.len(), usize::from(result.is_ok()));
        let again = ask_score(&name, 3, counter(&w), &coin);
        assert!(w.ks[0].score(&again).is_err());
        assert!(w.ks[0].lists.is_empty() && w.ks[0].free() == 0);
        w.ks.iter_mut().for_each(|k| k.close(&name));
    }
}

#[test]
fn steps_out_of_order_close_the_list() {
    let mut w = world("steps");
    for case in 0..9 {
        let ((name, coin), kit) = (fresh(&mut w, 3), counter(&w));
        let k = &mut w.ks[0];
        if case >= 3 {
            k.score(&ask_score(&name, 2, kit, &coin)).unwrap();
        }
        let s = k.lists[0].stage.places.len();
        let call = |at: usize, len: usize| [&name[..], &[at as u8], &vec![0; len]].concat();
        let told = (6 * s).div_ceil(8);
        let result = match case {
            0 => k.release(&call(1, 0)).map(drop),
            1 | 3 => k.reclaim(&join(&name, &[0; 32])),
            2 => k.flags(&join(&call(1, 0), &coin[..64])).map(drop),
            4 => k.release(&call(0, told)).map(drop),
            5 => k.release(&call(s + 1, told)).map(drop),
            6 => k.call(&call(0, 32)).map(drop),
            7 => k.release(&call(1, told)).and_then(|_| k.release(&call(1, told))).map(drop),
            _ => k
                .release(&call(1, told))
                .and_then(|_| k.score(&ask_score(&name, 1, kit + 2, &vec![0; told])))
                .map(drop),
        };
        assert_eq!(result, Err(Abort::Refused), "case {case}");
        assert!(k.lists.is_empty() && k.free() == 0);
        w.ks.iter_mut().for_each(|k| k.close(&name));
    }
    let ((name, coin), kit) = (fresh(&mut w, 3), counter(&w));
    w.ks[0].score(&ask_score(&name, 3, kit, &coin)).unwrap();
    assert_eq!(w.ks[0].release(&join(&name, &[1; 9])), Err(Abort::Malformed));
}

/// Runs one list of 32 places, which must release, and gives the Reclaim requests.
fn released(w: &mut World) -> Vec<Vec<u8>> {
    w.stock(32);
    let (plan, set) = (Plan { places: 32, first: 16, later: 16, slots: 0 }, w.set);
    let (mut s, ask) = w.c.list(&w.pool, set, plan, b"", b"m").unwrap();
    let mut r: Vec<_> = w.ks.iter_mut().map(|k| k.approve(&ask, set, b"", b"m").unwrap()).collect();
    loop {
        (s, r) = match s.step(&mut w.c, &r).unwrap() {
            Next::Test(s, x) => (s, w.each(&x, Keeper::score)),
            Next::Call(s, x) => (s, w.each(&x, Keeper::release)),
            Next::Released(_, x) => return x,
            Next::Spent(_) => panic!("no pass in 32 places"),
        };
    }
}
#[test]
fn reclaim_frees_on_the_own_seal_once() {
    let mut w = world("reclaim");
    let x = released(&mut w);
    assert_eq!(w.ks[0].reclaim(&x[1]), Err(Abort::Nobody));
    assert_eq!(w.ks[0].reclaim(&x[0]), Err(Abort::Refused));
    assert_eq!(w.ks[1].reclaim(&join(&x[1], &[0])), Err(Abort::Malformed));
    assert_eq!((w.ks[2].reclaim(&x[2]), w.ks[2].reclaim(&x[2])), (Ok(()), Err(Abort::Refused)));
    assert_eq!([0, 1, 2].map(|i| w.ks[i].free()), [0, 0, w.c.free()]);
    assert!(w.c.free() > 0);
}

#[test]
fn a_process_keeps_pools_of_its_key_and_party_once() {
    let mut w = world("keep");
    let pools = |key: &str, pool: &str| {
        let (_, signers) = lab::deal(&lab::description(Three, 1, 3, 3, 0), key);
        lab::ideal(&signers, 7, 16, 16, pool).0
    };
    for (key, pool, at) in [("another key", "p", 0), ("keep", "p", 1), ("keep", "keep", 0)] {
        assert_eq!(w.ks[0].keep(pools(key, pool).remove(at)), Err(Abort::Refused));
    }
    assert_eq!(w.ks[0].keep(pools("keep", "p").remove(0)), Ok(()));
    let mut other = world("another key");
    other.stock(1);
    w.stock(1);
    let foreign = ask_list(&[w.pool, other.pool], 7, &[(1, 0)], b"m");
    assert_eq!(w.ks[0].approve(&foreign, 7, b"", b"m"), Err(Abort::Refused));
}
#[test]
fn a_list_takes_attempts_of_its_own_set() {
    let mut w = World::new(Three, 2, 4, 7, "sets");
    w.stock(1);
    let (_, signers) = lab::deal(&lab::description(Three, 2, 3, 4, 0), "sets");
    let (mut pools, seen) = lab::ideal(&signers, 11, 16, 16, "other set");
    w.ks[0].keep(pools.remove(0)).unwrap();
    let mut ask = ask_list(&[seen.name(), w.pool], 11, &[(1, 0)], b"m");
    ask[16] = 11;
    assert_eq!(w.ks[0].approve(&ask, 11, b"", b"m"), Err(Abort::Refused));
    let named = ask_list(&[seen.name(), w.pool], 7, &[(1, 0)], b"m");
    assert_eq!(w.ks[0].approve(&named, 7, b"", b"m"), Err(Abort::Refused));
    assert!(w.ks[0].approve(&ask_list(&[w.pool], 7, &[(0, 0)], b"m"), 7, b"", b"m").is_ok());
    let open = w.ks[0].lists();
    assert_eq!(open.len(), 1);
    w.ks[0].close(&open[0]);
    assert!(w.ks[0].lists().is_empty());
}

#[test]
fn approvers_lie_in_the_set_and_a_name_serves_once() {
    let mut w = World::new(Three, 2, 4, 7, "outside");
    w.stock(1);
    assert_eq!(w.ks[0].help(&ask_list(&[w.pool], 14, &[(0, 0)], b"m")), Err(Abort::Refused));
    assert_eq!(w.ks[0].approve(&ask_list(&[w.pool], 11, &[(0, 0)], b"m"), 7, b"", b"m"), Err(Abort::Refused));
    let (did, gid) = (w.ks[0].s.g.did, w.ks[0].s.g.gid);
    for (did, gid, i) in [(did, [0; 64], 1), ([0; 64], gid, 1), (gid, did, 1), (did, gid, 2)] {
        let ask = ask_list(&[w.pool], 7, &[(0, 0)], b"m");
        assert_eq!(w.ks[0].list(&ask, &did, &gid, i, 7, b"", b"m"), Err(Abort::Refused));
    }
    assert!(w.ks[0].approve(&ask_list(&[w.pool], 7, &[(0, 0)], b"m"), 7, b"", b"m").is_ok());
    let (_, signers) = lab::deal(&lab::description(Three, 2, 3, 4, 0), "outside");
    let again = |label| lab::ideal(&signers, 7, 16, 16, label).0.remove(0);
    w.ks[0].forget(&w.pool);
    assert_eq!(w.ks[0].keep(again("outside")), Err(Abort::Refused));
    assert_eq!(w.ks[0].keep(again("another")), Ok(()));
}

#[test]
fn the_coordinator_tests_its_plan_its_key_and_the_parts() {
    let (mut w, plan) = (world("plan"), Plan { places: 8, first: 8, later: 4, slots: 0 });
    w.stock(40);
    for (approvers, slots) in [(3, 0), (14, 0), (7, 1)] {
        assert!(w.c.list(&w.pool, approvers, Plan { slots, ..plan }, b"", b"m").is_err());
    }
    assert_eq!(w.c.free(), 40);
    let mut other = World::new(Three, 7, 3, 7, "other");
    let (_, signers) = lab::deal(&lab::description(Three, 1, 3, 3, 0), "third");
    assert_eq!(w.c.keep(lab::ideal(&signers, 7, 16, 16, "third").1), Err(Abort::Refused));
    let (b, ask) = other.c.commit(&other.pool, 1).unwrap();
    let r: Vec<_> = other.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
    assert!(matches!(b.committed(&w.c, &r), Err(Abort::Refused)));
    // A false key of a seal spends the list, and a true one releases it.
    for lie in [1, 0] {
        loop {
            let (s, ask) = w.c.list(&w.pool, 7, plan, b"", b"m").unwrap();
            let r: Vec<_> = w.ks.iter_mut().map(|k| k.approve(&ask, 7, b"", b"m").unwrap()).collect();
            let Next::Test(s, x) = s.step(&mut w.c, &r).unwrap() else { panic!() };
            let (name, r) = (s.name(), w.each(&x, Keeper::score));
            if let Next::Call(s, x) = s.step(&mut w.c, &r).unwrap() {
                let mut r = w.each(&x, Keeper::release);
                r[2][1600] ^= lie;
                assert_eq!(matches!(s.step(&mut w.c, &r).unwrap(), Next::Spent(_)), lie == 1);
                break;
            }
            w.ks.iter_mut().for_each(|k| k.close(&name));
        }
    }
}

#[test]
fn a_declined_list_leaves_the_stocks_in_step() {
    let (mut w, plan) = (world("decline"), Plan { places: 8, first: 8, later: 4, slots: 0 });
    w.stock(24);
    let (s, ask) = w.c.list(&w.pool, 7, plan, b"", b"m").unwrap();
    assert!(w.ks[0].approve(&ask, 7, b"", b"m").is_ok() && w.ks[2].approve(&ask, 7, b"", b"m").is_ok());
    assert_eq!(w.ks[1].free(), 24);
    w.ks[1].decline(&ask).unwrap();
    w.ks.iter_mut().for_each(|k| k.close(&s.name()));
    assert!(w.ks.iter().all(|k| k.free() == 16) && w.c.free() == 16);
    w.sign(plan, b"m");
}

#[test]
fn a_block_ends_under_the_coordinator_of_its_pool_and_a_list_within_the_kits() {
    for case in 0..3 {
        let (mut w, mut other) = (World::new(Three, 7, 3, 7, "ends"), world("other"));
        let (b, ask) = w.c.commit(&w.pool, 1).unwrap();
        let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
        let (b, asks) = b.committed(&w.c, &r).unwrap();
        let r = w.each(&asks, Keeper::open);
        if case == 1 {
            w.c.forget(&w.pool);
        }
        let ended = b.opened(if case == 2 { &mut other.c } else { &mut w.c }, &r);
        assert_eq!(ended.err(), (case > 0).then_some(Abort::Refused));
    }
    let mut w = world("kits");
    w.stock(8);
    w.c.pools[0].counter = 4093;
    let (_, ask) = w.c.list(&w.pool, 7, Plan { places: 8, first: 8, later: 4, slots: 0 }, b"", b"m").unwrap();
    assert_eq!((crate::read_list(&ask).unwrap().places(), w.c.free()), (3, 5));
}

#[test]
fn lists_run_over_two_pools() {
    let mut w = world("two");
    let names = [w.pool, second_pool(&mut w, "two")];
    for m in 0..8u8 {
        w.pool = names[usize::from(m % 2)];
        w.stock(3);
        let (sig, _) = w.sign(Plan { places: 16, first: 6, later: 4, slots: 0 }, &[m]);
        harness::stock::assert_verifies(w.c.group().public_key(), b"", &[m], &sig);
    }
    assert!(names.iter().all(|x| w.c.left(x).unwrap().1 < 4096));
}

#[test]
fn forget_and_close_spend_what_they_reach() {
    let mut w = world("forget");
    let (one, two) = (w.pool, second_pool(&mut w, "forget"));
    w.stock(3);
    w.pool = two;
    w.stock(2);
    let (named, _) = list(&mut w, &ask_list(&[one, two], 7, &[(1, 0)], b"m"), b"m");
    let (holds, coin) = list(&mut w, &ask_list(&[two, one], 7, &[(1, 0)], b"m"), b"m");
    w.ks[0].commit(&put_head(&one, 3, 1)).unwrap();
    w.ks[0].forget(&one);
    let k = &w.ks[0];
    assert_eq!((k.pools.len(), k.blocks.len(), k.free(), k.lists.len()), (1, 0, 1, 0));
    w.ks[1].close(&named);
    assert!(w.ks[1].free() == 3 && w.ks[1].score(&ask_score(&holds, 1, 0, &coin)).is_ok());
}

#[test]
fn a_helper_answers_with_no_approval_at_two_of_three() {
    let (g, signers) = lab::deal(&lab::description(Three, 1, 2, 3, 0), "helper");
    let (pools, seen) = lab::ideal(&signers, 7, 64, 64, "helper");
    let (mut c, mut ks) = (crate::Coordinator::new(g, 7).unwrap(), Vec::new());
    for (s, p) in signers.into_iter().zip(pools) {
        ks.push(Keeper::new(s));
        ks.last_mut().unwrap().keep(p).unwrap();
    }
    let mut w = World { pool: c.keep(seen).unwrap(), c, ks, set: 7 };
    w.stock(32);
    let (mut s, ask) =
        w.c.list(&w.pool, 5, Plan { places: 32, first: 16, later: 16, slots: 0 }, b"", b"m").unwrap();
    assert_eq!(w.ks[0].help(&ask), Err(Abort::Refused));
    let step = |(i, k): (usize, &mut Keeper)| {
        if i == 1 { k.help(&ask) } else { k.approve(&ask, 7, b"", b"m") }.unwrap()
    };
    let mut r: Vec<_> = w.ks.iter_mut().enumerate().map(step).collect();
    loop {
        (s, r) = match s.step(&mut w.c, &r).unwrap() {
            Next::Test(s, x) => (s, w.each(&x, Keeper::score)),
            Next::Call(s, x) => (s, w.each(&x, Keeper::release)),
            Next::Released(sig, _) => break assert!(sig.is_some()),
            Next::Spent(_) => panic!("no pass in 32 places"),
        };
    }
}

#[test]
fn a_process_bounds_its_states() {
    let mut w = world("caps");
    (0..16).for_each(|a| drop(w.ks[0].commit(&put_head(&w.pool, a, 1)).unwrap()));
    assert_eq!(w.ks[0].commit(&put_head(&w.pool, 16, 1)), Err(Abort::Refused));
    w.ks[0].drop_blocks();
    assert!(w.ks[0].commit(&put_head(&w.pool, 16, 1)).is_ok());
}
