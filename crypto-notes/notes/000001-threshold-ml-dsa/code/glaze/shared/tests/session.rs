//! Whole signatures on dealt keys, with and without turns.
#[allow(dead_code)]
mod common;
use common::{Fail, Source, rig};
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort::{Malformed, Refused, Test};
use pingo::coordinator::{After, Coordinator};
use pingo::engine::Layout;
use pingo::params;
use pingo::session::Pool;

/// Signs until the pool is used up, and gives the number of signatures.
fn signs(t: usize, n: usize, active: usize, set: &[usize], layout: Layout, source: Source) -> usize {
    let (seeds, mut meter) = (Seeds::Fixed("session"), Meter::new(n));
    let (group, keys) = common::dealt(&params::row(t, n, active).unwrap(), set, seeds);
    let mut run = common::pool(&mut meter, &keys, layout, source, seeds, 0, &|_, _| {}).expect("a pool");
    for count in 0.. {
        let msg = format!("message {count}");
        match run.sign(&mut meter, b"a context", msg.as_bytes()) {
            Ok(sig) => {
                let verifies =
                    |ctx: &[u8], msg: &[u8]| harness::stock::verifies(&group.public.pk, ctx, msg, &sig);
                assert!(!verifies(b"", msg.as_bytes()) && !verifies(b"a context", b"another message"));
            }
            Err(Fail::Exhausted) => return count,
            Err(why) => panic!("{why:?}"),
        }
    }
    unreachable!()
}

#[test]
fn each_turn_of_five_signers_signs() {
    // Each turn has three of the fifteen blocks, so a turn that never signs leaves twelve signatures at most.
    let layout = Layout { blocks: 15, attempts: 2 };
    assert!(signs(5, 7, 3, &[1, 2, 4, 5, 6], layout, Source::Middle(0)) >= 13);
    assert!(signs(5, 5, 3, &[0, 1, 2, 3, 4], Layout { blocks: 5, attempts: 1 }, Source::Middle(0)) >= 3);
}

#[test]
fn all_signers_active() {
    assert!(signs(5, 7, 5, &[0, 1, 3, 4, 6], Layout { blocks: 6, attempts: 4 }, Source::Engine) >= 3);
}

#[test]
fn seven_of_ten_with_four_active() {
    assert!(signs(7, 10, 4, &[0, 2, 3, 4, 6, 8, 9], Layout { blocks: 7, attempts: 6 }, Source::Engine) >= 2);
}

#[test]
fn nine_of_thirteen_with_seven_active() {
    let set = [0, 1, 2, 4, 6, 8, 9, 11, 12];
    assert!(signs(9, 13, 7, &set, Layout { blocks: 3, attempts: 1 }, Source::Middle(0)) >= 1);
}

#[test]
fn on_the_engine() {
    assert!(signs(5, 7, 3, &[0, 1, 3, 5, 6], Layout { blocks: 5, attempts: 4 }, Source::Engine) >= 2);
}

/// Five pools with the coordinator's next replies: after a count of rounds of the engine, or at its last replies.
fn at_round(rounds: usize) -> (Vec<Pool>, Vec<Vec<u8>>) {
    let (keys, layout) = (rig::small(), Layout { blocks: 1, attempts: 2 });
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), layout).unwrap();
    let name = |p: usize| Pool::name(keys[p].clone(), &request, layout, &[p as u8; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..5).map(name).unzip();
    let list = c.named(&fresh).unwrap();
    assert!(pools.iter().all(|p| !p.roots_due()));
    let mut sent: Vec<_> = pools.iter_mut().map(|p| p.start(&list).unwrap()).collect();
    for r in 1.. {
        match c.coins(&sent).unwrap() {
            After::Coins(m) if r == rounds => return (pools, vec![m; 5]),
            After::Coins(m) => sent = pools.iter_mut().map(|p| p.coins(&m).unwrap()).collect(),
            After::Roots(each) => return (pools, each),
        }
    }
    unreachable!()
}

/// The last reply of the engine goes to roots and each other one to coins. A reply to the other call, a false reply and a
/// malformed one end the pool, so that no second reply is tested.
#[test]
fn the_engine_takes_each_reply_once_and_in_turn() {
    let (mut pools, last) = at_round(0);
    assert!(pools.iter().all(Pool::roots_due));
    assert!(pools[0].roots(&last[0], &[1; 32]).is_ok() && !pools[0].roots_due());
    assert_eq!(pools[0].roots(&last[0], &[1; 32]).err(), Some(Refused));
    assert_eq!(pools[1].coins(&last[1]).err(), Some(Refused));
    assert_eq!(pools[2].roots(&last[1], &[1; 32]).err(), Some(Test));
    assert_eq!(pools[3].roots(&[0; 32], &[1; 32]).err(), Some(Test));
    assert_eq!(pools[4].roots(&last[4][..31], &[1; 32]).err(), Some(Malformed));
    for p in 1..5 {
        assert!(!pools[p].roots_due());
        assert_eq!(pools[p].roots(&last[p], &[1; 32]).err(), Some(Refused));
    }
    // In the circuit, at a level and at Open, whose reply also has 32 bytes.
    for rounds in [1, 26, 29] {
        let (mut pools, reply) = at_round(rounds);
        assert!(pools.iter().all(|p| !p.roots_due()) && (reply[0].len() == 32) == (rounds == 29));
        assert!(pools[0].coins(&reply[0]).is_ok());
        assert_eq!(pools[1].roots(&reply[1], &[1; 32]).err(), Some(Refused));
        assert_eq!(pools[2].coins(&reply[2][1..]).err(), Some(Malformed));
        assert_eq!(pools[3].toss(&[]).err(), Some(Refused));
        for p in 1..4 {
            assert_eq!(pools[p].coins(&reply[p]).err(), Some(Refused));
        }
    }
}

#[test]
fn the_coordinator_refuses_a_false_set_or_size() {
    let g = rig::small()[0].group();
    let new =
        |set: &[usize], blocks, attempts| Coordinator::new(g.clone(), set, Layout { blocks, attempts }).err();
    assert_eq!(new(&[0, 1, 2, 3, 6], 256, 256), None);
    for (blocks, attempts) in [(0, 1), (1, 0), (256, 257), (1, 1 << 16), (1 << 16, 1)] {
        assert_eq!(new(&[0, 1, 2, 3, 6], blocks, attempts), Some(Refused));
    }
    for set in [&[0, 1, 2, 3][..], &[0, 1, 2, 3, 7], &[0, 1, 3, 2, 4]] {
        assert_eq!(new(set, 1, 1), Some(Refused));
    }
}

/// On equal fresh bytes, the roots and the cm of a signer follow its own seed: equal for an equal seed, and other for
/// another one, with which the pool still signs.
#[test]
fn private_draws_read_the_own_seed() {
    let (row, set, seeds) = (params::row(5, 7, 3).unwrap(), [0, 2, 3, 5, 6], Seeds::Fixed("own"));
    let dealt = common::keys::pieces(&row, &[], &[2; 64]).unwrap();
    let run = |flip: u8| {
        let key = |p: usize| {
            let mut key = dealt.store(set[p]).key(&set).unwrap();
            key.pairs[p][0] ^= if p == 0 { flip } else { 0 };
            std::sync::Arc::new(key)
        };
        let (keys, layout): (Vec<_>, _) = ((0..5).map(key).collect(), Layout { blocks: 6, attempts: 4 });
        let mut meter = Meter::new(7);
        let mut run = common::pool(&mut meter, &keys, layout, Source::Engine, seeds, 0, &|_, _| {}).unwrap();
        let (names, cm) = (run.coordinator.names().map(|x| *x), run.commits(5)[0][..64].to_vec());
        run.sign(&mut meter, rig::CTX, rig::MSG).expect("a signature");
        (names[0], names[1], cm)
    };
    let (one, same, other) = (run(0), run(0), run(1));
    assert!(one == same && one.0 == other.0 && one.1 != other.1 && one.2 != other.2);
}

/// The control: with coins far from the window no attempt is called.
#[test]
fn coins_outside_the_window_give_nothing() {
    assert_eq!(signs(5, 7, 3, &[0, 1, 2, 3, 4], Layout { blocks: 2, attempts: 2 }, Source::Middle(-1500)), 0);
}
