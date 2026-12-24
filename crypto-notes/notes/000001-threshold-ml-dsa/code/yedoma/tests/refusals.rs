//! Refusals on requests, items and keys, each beside a twin that passes.
mod common;

use common::hand::{Ask, Replies};
use common::keys::Record;
use common::standard::End;
use common::{Fail, OWNER, World};
use harness::{Meter, Silence};
use mldsa::Set::MlDsa65;
use mldsa::encode::{sk_decode, sk_encode};
use seed_engine::keys::{Keys, Long, Origin as Made, Terms};
use seed_engine::relay::Relay;
use yedoma::batch::Watch;
use yedoma::coordinator::Turn;
use yedoma::ideal::Twist;
use yedoma::import::{keep, split, take};
use yedoma::items::{self, Name, Named, New, Order};
use yedoma::key::{GROUP_BYTES, Share};
use yedoma::party::{CLOSE, HEAD, REPLY};
use yedoma::profile::{GAMMA1, Profile};
use yedoma::rule::{self, Limits};
use yedoma::sign::{Request, Script, Stage};
use yedoma::{Abort, Approval, Coordinator, Party};

const ALL: Limits = Limits::ALL;

fn honest(_: &Script, _: &Relay, _: &mut Replies) {}

fn world() -> World {
    World::ready(&Profile::least(1), 0, ALL)
}

fn start(w: &mut World, j: usize, ask: &Ask, change: impl Fn(&mut Vec<u8>)) -> Result<Vec<u8>, Abort> {
    let (mut bytes, approval) =
        (ask.encode(w), Approval::new(w.parties[j].group(), b"", &ask.message).unwrap());
    change(&mut bytes);
    w.parties[j].sign(Some(&approval), &bytes)
}

fn short(name: &Name) -> Vec<u8> {
    [&name.batch[..8], &(name.index as u16).to_le_bytes()].concat()
}

#[test]
fn a_start_is_tested_before_it_changes_anything() {
    let mut w = World::ready(&Profile { n: 5, m: 4, t: 3, fixed: false, ..Profile::least(1) }, 0, ALL);
    let (ask, held) = (w.ask(0, 0), w.parties[1].held());
    type Change = (Abort, fn(&mut Vec<u8>));
    let changes: [Change; 15] = [
        (Abort::Malformed, |b| b.clear()),
        (Abort::Malformed, |b| b[0] = 3),
        (Abort::Malformed, |b| b.truncate(HEAD - 1)),
        (Abort::Malformed, |b| b.push(0)),
        (Abort::Malformed, |b| b[9] = 2),
        (Abort::Malformed, |b| (b[138], b[139]) = (2, 0)),
        (Abort::Malformed, |b| (b[138], b[139]) = (0, 2)),
        (Abort::Order, |b| b[9] = 1),
        (Abort::Order, |b| b[1] = 0b1111),
        (Abort::Order, |b| (b[1], b[5]) = (0b1101, 0b1100)),
        (Abort::Order, |b| b[5] = 0b10),
        (Abort::Order, |b| b[10] ^= 1),
        (Abort::Order, |b| b[74] ^= 1),
        (Abort::Used, |b| b[HEAD + 18] ^= 64),
        (Abort::Used, |b| b[1] = 0b10110),
    ];
    for (why, change) in changes {
        assert_eq!(start(&mut w, 1, &ask, change), Err(why));
        assert_eq!(w.parties[1].held(), held);
    }
    let attempts = w.coordinator.ready().0[..17].to_vec();
    let (many, held) = (Ask { attempts, ..ask.clone() }, w.parties[1].held());
    assert_eq!(start(&mut w, 1, &many, |_| {}), Err(Abort::Malformed));
    assert!(start(&mut w, 2, &Ask { attempts: many.attempts[..16].to_vec(), ..many }, |_| {}).is_ok());
    let twice =
        Ask { attempts: w.coordinator.ready().0[..2].to_vec(), gates: vec![ask.gates[0]; 2], ..ask.clone() };
    assert_eq!(start(&mut w, 1, &twice, |_| {}), Err(Abort::Malformed));
    let other = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(9));
    let (bytes, approval) = (ask.encode(&w), Approval::new(other.parties[0].group(), b"", b"").unwrap());
    assert_eq!(w.parties[1].sign(Some(&approval), &bytes), Err(Abort::Order));
    assert_eq!(w.parties[1].sign(None, &bytes), Err(Abort::Order));
    assert!(w.parties[0].sign(None, &bytes).is_ok() && start(&mut w, 1, &ask, |_| {}).is_ok());
    // A second start closes the run, and the attempt is gone.
    assert_eq!(start(&mut w, 1, &ask, |_| {}), Err(Abort::Used));
    assert_eq!(w.parties[1].held(), [held[0], held[1], held[2] - 1]);
}

/// In each list the first fault counts, also at a place before the last.
#[test]
fn the_first_fault_of_a_list_gives_the_refusal() {
    let mut w = World::ready(&Profile { approval: true, ..Profile::least(1) }, 0, ALL);
    let (ready, gates) = (w.coordinator.ready().0, w.coordinator.ready().1.to_vec());
    let (ask, held) = (w.ask(0, 0), w.parties[1].held());
    let ([a, b], [g, h], none) =
        ([ready[0], ready[1]], [gates[0], gates[1]], Name { index: 255, ..ready[0] });
    for (why, attempts, gates) in [
        (Abort::Used, vec![none, a, b], vec![g, h]),
        (Abort::Used, vec![none, a, a], vec![g, g]),
        (Abort::Malformed, vec![a, a, none], vec![none, h]),
        (Abort::Malformed, vec![a, a, b], vec![g, h]),
        (Abort::Used, vec![a, b], vec![none, h]),
        (Abort::Malformed, vec![a, b, ready[2]], vec![g, g, none]),
        (Abort::Malformed, vec![a, b, a], vec![g, h]),
        (Abort::Malformed, vec![a, b, ready[2]], vec![g, h, g]),
    ] {
        assert_eq!(start(&mut w, 1, &Ask { attempts, gates, ..ask.clone() }, |_| {}), Err(why));
        assert_eq!(w.parties[1].held(), held);
    }
    assert!(start(&mut w, 1, &Ask { attempts: vec![a, b], gates: vec![g, h], ..ask }, |_| {}).is_ok());
    // The coordinator's lists of MACs and of salts.
    for (cut, why) in [(0, None), (1, Some(Abort::Malformed))] {
        let Ok(Turn::Send(_)) = w.coordinator.begin(b"", b"") else { panic!("a Start") };
        let (online, approvers) = w.coordinator.sets();
        let mut answers: Vec<_> =
            (0..3).map(|j| vec![0; 64 * (approvers >> j & online >> j & 1) as usize]).collect();
        let first = answers.iter().position(|x| !x.is_empty()).unwrap();
        answers[first].truncate(64 - cut);
        assert!(first < 2 && w.coordinator.round(&answers).err() == why);
        w.coordinator.abandon();
        let salts = [vec![0; 64 - cut], vec![1; 64], vec![2; 64]];
        assert_eq!(w.coordinator.request(64, &salts).err(), why);
        w.coordinator.fail();
    }
}

#[test]
fn replies_come_in_turn_and_under_the_approval() {
    let mut w = world();
    let ask = w.ask(0, 0);
    let (top, approval) =
        ([vec![REPLY], vec![0; 768]].concat(), Approval::new(w.parties[0].group(), b"", b"").unwrap());
    assert_eq!(w.parties[1].sign(Some(&approval), &top), Err(Abort::Order));
    for j in 0..3 {
        start(&mut w, j, &ask, |_| {}).unwrap();
    }
    assert!(w.parties[0].sign(None, &top).is_ok());
    assert_eq!(w.parties[0].sign(None, &top), Err(Abort::Malformed));
    assert_eq!(w.parties[0].sign(None, &top), Err(Abort::Order));
    assert_eq!(w.parties[1].sign(None, &top), Err(Abort::Order));
    assert_eq!(w.parties[1].sign(Some(&approval), &top), Err(Abort::Order));
    assert_eq!(w.parties[2].sign(None, &[CLOSE, 0]), Err(Abort::Malformed));
    assert_eq!(w.parties[2].sign(None, &[CLOSE]), Ok(Vec::new()));
    assert_eq!(w.parties[2].sign(Some(&approval), &top), Err(Abort::Order));
}

/// A mark on w frees K and gate, one on z spends K (and the gate if flat, not fixed), a release spends all.
#[test]
fn a_run_spends_what_it_reads() {
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) };
    let free = Profile { n: 5, m: 5, fixed: false, ..flat };
    for (p, at_z) in [(Profile::least(1), 0), (flat, 0), (free, 1)] {
        let mut w = World::ready(&p, 1, ALL);
        let ends: [fn(&End) -> bool; 3] =
            [|e| *e == End::Low, |e| *e == End::Z, |e| matches!(e, End::Signed(_))];
        let mut a = 0;
        for (g, gone) in [[0, 0, 1], [1, at_z, 1], [1, 1, 1]].into_iter().enumerate() {
            let ((at, ask), held) = (w.pick(a, g, 55, ends[g]), w.parties[0].held());
            let seen = w.run(&ask, ALL, &mut honest);
            w.parties[0].withdraw();
            assert_eq!((seen.refused, w.parties[0].held()), (None, [0, 1, 2].map(|i| held[i] - gone[i])));
            a = at + 1;
        }
    }
}

/// A run that stops after some rounds has spent K and the gate from the rounds of the specification on.
#[test]
fn items_are_spent_with_their_rounds() {
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) };
    let free = Profile { n: 5, m: 5, fixed: false, ..flat };
    for (p, kept, gate) in [(Profile::least(1), 5, 12), (flat, 4, 6), (free, 4, 5)] {
        for rounds in [kept - 1, kept, gate - 1, gate] {
            let mut w = World::ready(&p, 2, ALL);
            let (ask, held) = (w.pick(0, 0, 55, |e| matches!(e, End::Signed(_))).1, w.parties[1].held());
            w.run(&Ask { rounds, ..ask }, ALL, &mut honest);
            w.parties[1].withdraw();
            let gone = [rounds >= kept, rounds >= gate, true];
            assert_eq!(w.parties[1].held(), [0, 1, 2].map(|i| held[i] - gone[i] as usize));
        }
    }
}

/// In a run of two attempts with no mark on w, both parts K are spent.
#[test]
fn each_living_attempt_spends_its_k() {
    for (p, kept) in
        [(Profile::least(1), 5), (Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) }, 4)]
    {
        for rounds in [kept - 1, kept] {
            let mut w = World::ready(&p, 2, ALL);
            let pair = |a: usize| {
                let attempts = vec![w.ask(a, 0).attempts[0], w.ask(a + 1, 0).attempts[0]];
                Some(Ask {
                    message: w.message(&attempts, 0, 55, |e| *e != End::Low)?,
                    attempts,
                    rounds,
                    ..w.ask(0, 0)
                })
            };
            let (ask, held) = ((0..39).find_map(pair).unwrap(), w.parties[1].held());
            w.run(&ask, ALL, &mut honest);
            w.parties[1].withdraw();
            assert_eq!(w.parties[1].held(), [held[0] - 2 * (rounds == kept) as usize, held[1], held[2] - 2]);
        }
    }
}

/// Join and Fail on the calls that ship: party 0 gets a false reply, and no caller gives the batch up.
#[test]
fn a_real_batch_locks_counts_and_drops() {
    for at_verdict in [false, true] {
        let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
        w.batch(&mut Meter::new(3), 2).unwrap();
        let ask = Ask { rounds: 1, ..w.ask(0, 0) };
        let kept = w.parties[0].attempt(&ask.attempts[0]).unwrap().1;
        let known = w.parties[0].part(&kept).map(|x| (x.origin, x.new)).unwrap();
        w.run(&ask, ALL, &mut honest);
        let salts = w.salts(&mut Meter::new(3)).unwrap().into_iter().map(|s| s.try_into().unwrap()).collect();
        let (order, group) = (World::again(kept, known.1), w.parties[0].group().clone());
        let (kid, setup, body) = (group.kid, w.setup, order.encode());
        let request = seed_engine::name::Request { kid, setup, preparers: 7, outsiders: 0, body, salts };
        let mut watch = Watch::new(&group, &w.terms, &request, &order, &[known]).unwrap();
        assert!(w.parties[0].flight().is_some());
        let mut sent: Vec<_> = w.parties.iter_mut().map(|x| x.join(&request.encode()).unwrap()).collect();
        assert!(w.parties[0].flight().is_none() && w.parties[0].joined() == [2, 3]);
        loop {
            let mut replies = watch.round(&sent).unwrap();
            if w.parties[0].waits_for_verdict() {
                replies[0][0] ^= 1;
                assert!(
                    w.parties[0].verdict(&replies[0]).is_err() && w.parties[1].verdict(&replies[1]).is_ok()
                );
                break;
            } else if !at_verdict {
                assert!(
                    w.parties[0].step(&replies[0][1..]).is_err() && w.parties[1].step(&replies[1]).is_ok()
                );
                break;
            }
            sent = w.parties.iter_mut().zip(&replies).map(|(x, r)| x.step(r).unwrap()).collect();
        }
        assert!(w.parties[0].part(&kept).is_none() && w.parties[1].part(&kept).is_some());
    }
}

#[test]
fn the_coordinator_tests_its_sets_and_closes_runs() {
    let p = Profile { n: 5, m: 4, t: 3, approval: true, ..Profile::least(1) };
    let mut w = World::ready(&p, 0, ALL);
    let new = |online, approvers| {
        Coordinator::new(w.parties[0].group(), &w.terms, &w.setup, 15, online, approvers).is_ok()
    };
    assert!(new(0b1110, 0b110) && !new(0b11, 0b11) && !new(0b10011, 0b11) && !new(7, 1) && !new(7, 0b1001));
    assert!(w.coordinator.choose(7, 0b11).is_ok() && w.coordinator.choose(7, 1).is_err());
    assert!(w.coordinator.choose(0b1110, 0b110).is_err());
    w.coordinator.begin(b"", b"").unwrap();
    assert!(w.coordinator.choose(7, 0b110).is_err());
    w.discard();
    assert!(w.coordinator.choose(0b1110, 0b110).is_ok());
    w.sign(&mut Meter::new(5), b"", b"m", 8).unwrap();
    // A run that closes with nothing ready ends at the parties too, and the approval stays.
    let (mut closed, mut m) = (0, Meter::new(5));
    for message in 0..8u8 {
        w.discard();
        w.batch(&mut m, 1).unwrap();
        let turn = w.coordinator.begin(b"", &[message]).unwrap();
        if w.go_on(&mut m, turn, b"", &[message]) == Err(Fail::Empty) {
            assert!(w.parties[1].flight().is_none() && w.parties[1].held()[2] == 0);
            w.batch(&mut m, 1).unwrap();
            let Ok(Turn::Send(starts)) = w.coordinator.resume() else { panic!("a Start") };
            assert!(starts[0][9] == 1 && w.parties[3].sign(None, &starts[2]).is_ok());
            // With nothing ready, begin ends the run with Close. A choose that passes drops the approval.
            let Ok(Turn::Empty(close)) = w.coordinator.begin(b"", &[message]) else {
                panic!("nothing is ready")
            };
            assert_eq!(close, [[CLOSE]; 3]);
            closed += 1;
        }
    }
    assert!(closed > 0);
    for other in [0b110, 0b1010] {
        w.discard();
        let turn = (0..40u8).find_map(|message| {
            w.batch(&mut m, 1).unwrap();
            let turn = w.coordinator.begin(b"", &[message]).unwrap();
            (w.go_on(&mut m, turn, b"", &[message]) == Err(Fail::Empty)).then_some(())
        });
        assert!(turn.is_some() && w.coordinator.choose(0b1110, other).is_ok());
        w.batch(&mut m, 1).unwrap();
        let Ok(Turn::Send(starts)) = w.coordinator.resume() else { panic!("a Start") };
        assert_eq!(starts[0][9], 0);
    }
    w.discard();
    let salts = w.salts(&mut m).unwrap();
    w.coordinator.request(1, &salts).unwrap();
    assert!(w.coordinator.choose(0b1110, 0b110).is_err());
    w.discard();
    w.coordinator.at_once = 0;
    w.sign(&mut m, b"", b"m", 8).unwrap();
}

#[test]
fn a_kept_approval_ends_with_release_or_withdrawal() {
    for case in 0..3 {
        let mut w = World::ready(&Profile { approval: true, ..Profile::least(1) }, 3, ALL);
        let (a, ask) = w.pick(0, 0, 55, |e| matches!(e, End::Signed(_)));
        let rounds = if case == 0 { usize::MAX } else { 1 };
        let approved = Some(w.run(&Ask { rounds, ..ask.clone() }, ALL, &mut honest).name);
        if case == 1 {
            w.parties[0].withdraw();
        }
        let next = Ask { approved, message: ask.message, rounds: 1, ..w.ask(a + 1, 1) };
        assert_eq!(w.run(&next, ALL, &mut honest).refused, (case < 2).then_some((0, Abort::Order)));
    }
    let mut w = World::ready(&Profile { approval: true, ..Profile::least(1) }, 3, ALL);
    let ask = w.ask(0, 0);
    start(&mut w, 0, &ask, |_| {}).unwrap();
    assert_eq!(w.parties[0].sign(None, &[REPLY; 32]), Err(Abort::Malformed));
}

/// If the first of two attempts closes at the count, the second one needs a gate of its own.
#[test]
fn a_run_closes_when_its_gates_are_used_up() {
    for gates in [1, 2] {
        let mut w = world();
        let signs = |e: &End| matches!(e, End::Signed(_));
        let pair = |a: usize| {
            let attempts = vec![w.ask(a / 20 * 2, 0).attempts[0], w.ask(a % 20 * 2 + 1, 0).attempts[0]];
            let (message, gates) =
                (w.message(&attempts, 0, 55, signs)?, w.coordinator.ready().1[..gates].to_vec());
            Some(Ask { attempts, gates, message, rounds: 14, ..w.ask(0, 0) })
        };
        let (ask, mut reply) = ((0..400).find_map(pair).unwrap(), vec![REPLY; 1 + 4416]);
        assert!(w.run(&ask, ALL, &mut honest).first(Stage::Low).is_some());
        reply[1..4].fill(0);
        assert_eq!(w.parties[0].sign(None, &reply).err(), (gates == 1).then_some(Abort::Test));
    }
}

#[test]
fn items_keep_their_preparers() {
    let mut w = World::ready(&Profile { n: 5, m: 4, t: 3, fixed: false, ..Profile::least(1) }, 0, ALL);
    let ask = Ask { rounds: 1, ..w.ask(0, 0) };
    let kept = w.parties[0].attempt(&ask.attempts[0]).unwrap().1;
    let again = World::again(kept, w.parties[0].part(&kept).unwrap().new);
    w.preparers = vec![0, 1, 2, 4];
    assert_eq!(w.order(&again), Err(Fail::Party(0, Silence::Aborted(Abort::Used))));
    let batch = w.order(&Order { fresh: vec![], attempts: vec![], gates: 1, ..again }).unwrap();
    let mixed = Ask { gates: vec![Name { batch, index: 0 }], ..ask.clone() };
    assert_eq!(w.run(&mixed, ALL, &mut honest).refused, Some((0, Abort::Used)));
    assert_eq!(w.run(&ask, ALL, &mut honest).refused, None);
    for (len, end) in [(9, Some(Abort::Malformed)), (40970, Some(Abort::Malformed)), (40960, None)] {
        assert_eq!(w.parties[0].salt(&[0; 64], &vec![0; len]).err(), end);
    }
}

#[test]
fn names_read_all_that_a_request_lists() {
    let item = |b, index| Name { batch: [b; 64], index };
    let (mu, message, approved, attempts, gates) =
        ([1; 64], [2; 64], Some([0; 64]), vec![item(3, 0)], vec![item(4, 0)]);
    let r = Request { online: 7, approvers: 3, mu, message, approved, attempts, gates };
    let mut all = vec![r.name(&[5; 64], &[6; 64]), r.name(&[7; 64], &[6; 64]), r.name(&[5; 64], &[7; 64])];
    all.extend(
        [
            Request { online: 11, ..r.clone() },
            Request { approvers: 5, ..r.clone() },
            Request { mu: [7; 64], ..r.clone() },
            Request { message: [7; 64], ..r.clone() },
            Request { approved: None, ..r.clone() },
            Request { approved: Some([7; 64]), ..r.clone() },
            Request { attempts: vec![item(7, 0)], ..r.clone() },
            Request { gates: vec![item(4, 256)], ..r.clone() },
            Request { attempts: vec![item(3, 0), item(4, 0)], gates: vec![], ..r.clone() },
        ]
        .map(|r| r.name(&[5; 64], &[6; 64])),
    );
    all.sort();
    all.dedup();
    assert_eq!(all.len(), 12);
    let (order, new) = (World::again(item(1, 0), New { turn: 0, slot: 0 }), |turn, slot| New { turn, slot });
    let held =
        |rid, new| order.held(&[(items::Origin { rid: [rid; 64], index: 0, preparers: 7, online: 0 }, new)]);
    assert!(
        [held(2, new(0, 0)), held(1, new(1, 0)), held(1, new(0, 1))].iter().all(|x| *x != held(1, new(0, 0)))
    );
}

/// Sums of another run and a party's own MAC do not serve, and a kept approval serves its own sets and message alone.
#[test]
fn approvals_name_run_ends_sets_and_message() {
    let p = Profile { n: 4, m: 4, t: 3, approval: true, ..Profile::least(1) };
    let mut w = World::ready(&p, 0, ALL);
    let (ask, next) = (w.ask(0, 0), w.ask(1, 0));
    let macs = |w: &mut World, ask| [0, 1, 2].map(|j| start(w, j, ask, |_| {}).unwrap());
    let (old, new) = (macs(&mut w, &ask), macs(&mut w, &next));
    let approval = Approval::new(w.parties[0].group(), b"", b"").unwrap();
    let mut reply =
        |j: usize, sum: &[u8]| w.parties[j].sign(Some(&approval), &[&[REPLY], sum].concat()).err();
    assert_eq!(reply(1, &new[1][32..]), Some(Abort::Test));
    assert_eq!(reply(2, &old[1][32..]), Some(Abort::Test));
    assert_eq!(reply(0, &(0..32).map(|b| new[1][b] ^ new[2][b]).collect::<Vec<_>>()), None);
    let kept = Ask { approved: Some([0; 64]), ..w.ask(2, 0) };
    let changes: [fn(&mut Vec<u8>); 3] = [|b| b[5] = 0b11, |b| b[10] ^= 1, |b| b[74] ^= 1];
    for change in changes {
        assert_eq!(start(&mut w, 0, &kept, change), Err(Abort::Order));
    }
    let batch =
        w.order(&Order { online: 0b1101, kept: vec![], fresh: vec![], attempts: vec![], gates: 1 }).unwrap();
    assert!(start(&mut w, 0, &kept, |_| {}).is_ok());
    w.run(&Ask { approvers: 0b101, rounds: 1, ..w.ask(4, 0) }, ALL, &mut honest);
    let moved = Ask { online: 0b1101, approvers: 0b101, gates: vec![Name { batch, index: 0 }], ..kept };
    assert_eq!(start(&mut w, 0, &moved, |_| {}), Err(Abort::Order));
    // The same key under another split has another kid.
    let record = Record::dealt(p.n, w.seeds);
    let keys = record.deal(&w.terms, &w.seeds.get("set-up", 0, 0));
    let other = common::deal(&p, (&keys, &record), &w.seeds.get("key", 0, 0), &[9; 64]).unwrap();
    let (bytes, foreign) = (w.ask(3, 1).encode(&w), Approval::new(other[0].group(), b"", b"").unwrap());
    assert_eq!(w.parties[1].sign(Some(&foreign), &bytes), Err(Abort::Order));
    // The true kid beside another tr, with the mu that this tr gives.
    let mut group = w.parties[0].group().clone();
    group.tr[0] ^= 1;
    let mut moved = bytes.clone();
    moved[10..74].copy_from_slice(&mldsa::hash::mu(&group.tr, b"", b"").unwrap());
    let foreign = Approval::new(&group, b"", b"").unwrap();
    assert_eq!(w.parties[1].sign(Some(&foreign), &moved), Err(Abort::Order));
    assert!(w.parties[1].sign(Some(&approval), &bytes).is_ok());
}

#[test]
fn a_failed_verify_lists_what_the_run_named() {
    let mut w = World::ready(&Profile::least(1), 5, ALL);
    w.coordinator.choose(7, 3).unwrap();
    w.coordinator.at_once = 16;
    for message in 0..40u8 {
        let approval = Approval::new(w.parties[0].group(), b"", &[message]).unwrap();
        let mut turn = w.coordinator.begin(b"", &[message]).unwrap();
        while let Turn::Send(messages) = turn {
            let sign = |(p, b): (&mut Party, &Vec<u8>)| p.sign(Some(&approval), b).unwrap();
            let mut answers: Vec<_> = w.parties.iter_mut().zip(&messages).map(sign).collect();
            let (request, script, _) = w.coordinator.live().unwrap();
            if script.stage == Stage::Release {
                let named = 2 * request.attempts.len() + request.gates.len();
                answers[0][0] ^= 1;
                assert_eq!(w.coordinator.round(&answers).err(), Some(Abort::Test));
                assert!(w.coordinator.ask().iter().all(|list| list.len() == 10 * named));
                return;
            }
            turn = w.coordinator.round(&answers).unwrap();
        }
        w.batch(&mut Meter::new(3), 40).unwrap();
    }
    panic!("no Release");
}

#[test]
fn a_spent_k_joins_no_batch_while_its_run_is_in_work() {
    let mut w = world();
    let ask = Ask { rounds: 5, ..w.pick(0, 0, 55, |e| *e != End::Low).1 };
    let kept = w.parties[0].attempt(&ask.attempts[0]).unwrap().1;
    let again = World::again(kept, w.parties[0].part(&kept).unwrap().new);
    w.run(&ask, ALL, &mut honest);
    assert_eq!(w.order(&again), Err(Fail::Party(0, Silence::Aborted(Abort::Used))));
    assert!(w.parties[0].flight().is_some());
    w.parties[0].salt(&[1; 64], &short(&kept)).unwrap();
    assert!(w.parties[0].flight().is_none());
}

#[test]
fn a_true_band_with_too_many_hints_closes() {
    let limits = Limits { hints: 38, ..ALL };
    let one = |run| {
        let mut w = World::ready(&Profile::least(1), run, limits);
        let seen = w.run(&w.pick(0, 0, 38, |e| *e == End::Hints).1, limits, &mut honest);
        assert!(seen.first(Stage::Release).is_none() && seen.refused.is_none());
        seen.first(Stage::Band).is_some()
    };
    assert!((0..20).any(one));
}

/// A party that is told a mark, a V out of range or a false Verdict closes.
#[test]
fn public_tests_close_the_run() {
    for stage in [Stage::Mark(0), Stage::Mark(1), Stage::Check(1), Stage::Low, Stage::Check(2)] {
        let mut w = world();
        let (ask, mut last) = (w.pick(0, 0, 55, |e| matches!(e, End::Signed(_))).1, Vec::new());
        let mut read = |s: &Script, _: &Relay, r: &mut Replies| {
            if s.stage == stage {
                last.push((s.done() + 1, r.bytes[0].clone()));
            }
        };
        assert!(world().run(&ask, ALL, &mut read).first(Stage::Release).is_some());
        let (rounds, mut reply) = last.pop().unwrap();
        w.run(&Ask { rounds, ..ask }, ALL, &mut honest);
        if stage == Stage::Low {
            reply[..3].fill(0);
        } else {
            reply[0] ^= 1;
        }
        assert_eq!(w.parties[0].sign(None, &[vec![REPLY], reply].concat()), Err(Abort::Test));
        assert!(w.parties[0].flight().is_none());
    }
}

#[test]
fn a_batch_or_a_list_closes_the_run_whose_items_it_takes() {
    for case in 0..4 {
        let mut w = world();
        let ask = Ask { rounds: 1, ..w.ask(0, 0) };
        let kept = w.parties[0].attempt(&ask.attempts[0]).unwrap().1;
        w.run(&ask, ALL, &mut honest);
        let name = [kept, ask.gates[0], ask.attempts[0], w.ask(1, 1).gates[0]][case];
        w.parties[0].salt(&[1; 64], &short(&name)).unwrap();
        assert_eq!(w.parties[0].flight().is_some(), case == 3);
    }
    for (limits, end) in [(ALL, Some((0, Abort::Used))), (Limits { without: rule::LOCK, ..ALL }, None)] {
        let mut w = World::ready(&Profile::least(1), 0, limits);
        let (ask, flying) = (Ask { rounds: 1, ..w.ask(0, 0) }, Ask { rounds: 1, ..w.ask(1, 0) });
        let kept = [&ask, &flying].map(|a| w.parties[0].attempt(&a.attempts[0]).unwrap().1);
        let new = kept.map(|k| w.parties[0].part(&k).unwrap().new);
        w.run(&flying, limits, &mut honest);
        w.order(&World::again(kept[0], new[0])).unwrap();
        assert!(w.parties[0].flight().is_some());
        w.order(&World::again(kept[1], new[1])).unwrap();
        assert_eq!(w.parties[0].flight().is_none(), end.is_some());
        assert_eq!(w.run(&ask, limits, &mut honest).refused, end);
    }
}

#[test]
fn carried_parts_are_tested() {
    let p = Profile { n: 5, m: 4, t: 3, ..Profile::least(1) };
    let mut w = World::ready(&p, 0, ALL);
    let kept = w.parties[0].attempt(&w.ask(0, 0).attempts[0]).unwrap().1;
    let new = w.parties[0].part(&kept).unwrap().new;
    let good = Order { online: 0b111, ..World::again(kept, new) };
    let refused = |why| Err(Fail::Party(0, Silence::Aborted(why)));
    let as_fresh = vec![[Named::New(0), Named::Carried(kept)]];
    let unknown = vec![[Named::Carried(Name { index: 200, ..kept }), Named::New(0)]];
    let turned = vec![New { turn: (new.turn + 1) % 4, slot: 0 }];
    for (order, why) in [
        (Order { online: 0b1110, ..good.clone() }, Abort::Used),
        (Order { online: 0, ..good.clone() }, Abort::Order),
        (Order { online: 0b10011, ..good.clone() }, Abort::Order),
        (Order { kept: vec![new], fresh: vec![], attempts: as_fresh, ..good.clone() }, Abort::Used),
        (Order { attempts: unknown, ..good.clone() }, Abort::Used),
        (Order { fresh: turned, ..good.clone() }, Abort::Order),
        (Order { fresh: vec![New { turn: new.turn, slot: 1 }], ..good.clone() }, Abort::Order),
        (Order { kept: vec![New { turn: 4, slot: 0 }], ..good.clone() }, Abort::Order),
        (Order { attempts: vec![good.attempts[0]; 2], ..good.clone() }, Abort::Malformed),
    ] {
        assert_eq!(w.order(&order), refused(why));
    }
    assert!(w.order(&good).is_ok());
    // A failed batch drops the part.
    for (without, held) in [(0, false), (rule::DROP_AT_FAIL, true)] {
        let mut w = World::ready(&p, 0, Limits { without, ..ALL });
        let salts = w.salts(&mut Meter::new(5)).unwrap().into_iter().map(|s| s.try_into().unwrap()).collect();
        let (kid, setup, body) = (w.parties[0].group().kid, w.setup, good.encode());
        let request = seed_engine::name::Request { kid, setup, preparers: 15, outsiders: 0, body, salts };
        let mut wider = seed_engine::name::Request { outsiders: 16, ..request.clone() };
        wider.salts.push([0; 64]);
        assert_eq!(w.parties[0].join_ideal(&wider.encode()), Err(Abort::Order));
        w.parties[0].join_ideal(&request.encode()).unwrap();
        assert_eq!(w.parties[0].salt(&[0; 64], &[]), Err(Abort::Order));
        w.parties[0].abandon();
        assert_eq!(w.parties[0].part(&kept).is_some(), held);
    }
}

#[test]
fn an_order_has_one_form() {
    let (p, name) = (Profile::packed(4), |b, index| Named::Carried(Name { batch: [b; 64], index }));
    let new = |slot| New { turn: 0, slot };
    let attempts = vec![[name(1, 3), Named::New(1)], [Named::New(0), name(2, 3)]];
    let order = Order { online: 0, kept: vec![new(1)], fresh: vec![new(4), new(0)], attempts, gates: 1 };
    let (body, all) = (order.encode(), (1 << 13) - 1);
    assert_eq!(Order::decode(&p, all, &body), Ok(order.clone()));
    assert_eq!(Order::decode(&p, all >> 1, &body), Err(Abort::Order));
    assert!(order.fits(&p, &[new(0), new(1)]).is_ok());
    assert!(order.fits(&p, &[new(0), new(2)]).is_err() && order.fits(&p, &[new(0)]).is_err());
    assert!(order.fits(&p, &[new(1), new(1)]).is_err());
    for part in [New { turn: 1, slot: 4 }, new(5)] {
        assert!(Order { fresh: vec![part, new(0)], ..order.clone() }.fits(&p, &[new(0), new(1)]).is_err());
    }
    let (len, mut swapped) = (body.len(), body.clone());
    swapped[9..137].rotate_left(64);
    (swapped[len - 12], swapped[len - 3]) = (2, 1);
    assert_eq!(Order::decode(&p, all, &swapped), Err(Abort::Malformed));
    for (at, value) in [(7, 65), (8, 3), (len - 12, 3), (len - 10, 1), (len - 8, 2), (len - 3, 1)] {
        let mut changed = body.clone();
        changed[at] = value;
        assert_eq!(Order::decode(&p, all, &changed), Err(Abort::Malformed));
    }
    assert_eq!(Order::decode(&p, all, &[0; 9]), Err(Abort::Malformed));
    // A part of attempt 0 that comes again in attempt 2: carried, carried on the other side, and new.
    let again = |first: [Named; 2], last: [Named; 2]| {
        let attempts = vec![first, [name(1, 1), name(2, 1)], last];
        let order = Order { online: 0, kept: vec![new(0); 2], fresh: vec![new(0); 2], attempts, gates: 0 };
        Order::decode(&p, all, &order.encode()).err()
    };
    let ([k, f], [x, y], n) = ([name(1, 0), name(2, 0)], [name(1, 2), name(2, 2)], Named::New);
    assert_eq!([again([k, f], [x, y]), again([n(0), n(0)], [n(1), n(1)])], [None; 2]);
    for (first, last) in
        [([k, f], [k, y]), ([k, f], [x, f]), ([k, f], [x, k]), ([n(0), f], [n(0), y]), ([k, n(0)], [x, n(0)])]
    {
        assert_eq!(again(first, last), Some(Abort::Malformed));
    }
    // The caps, at true lengths, and an online set that the profile does not ask for.
    let sized = |kept: usize, fresh: usize, count: usize, online| {
        let attempts = (0..count).map(|i| [name(1, i), name(2, i)]).collect();
        let order =
            Order { online, kept: vec![new(0); kept], fresh: vec![new(0); fresh], attempts, gates: 0 };
        Order::decode(&p, all, &order.encode()).err()
    };
    assert_eq!(sized(64, 64, 64, 0), None);
    for (kept, fresh, count) in [(65, 0, 0), (0, 65, 0), (0, 0, 65)] {
        assert_eq!(sized(kept, fresh, count, 0), Some(Abort::Malformed));
    }
    assert_eq!(sized(1, 0, 0, all), Some(Abort::Order));
    let free = Profile { n: 4, m: 4, t: 3, fixed: false, ..Profile::least(1) };
    let gate = |online| Order { online, kept: vec![], fresh: vec![], attempts: vec![], gates: 1 }.encode();
    assert!(
        Order::decode(&free, 15, &gate(0)).is_ok() && Order::decode(&free, 15, &gate(7)) == Err(Abort::Order)
    );
}

/// Under a fixed profile with spare preparers a batch names T of its preparers.
#[test]
fn a_fixed_profile_asks_for_its_online_set() {
    let p = Profile { n: 6, m: 5, t: 3, ..Profile::least(1) };
    let gate = |online| Order { online, kept: vec![], fresh: vec![], attempts: vec![], gates: 1 }.encode();
    assert!(Order::decode(&p, 31, &gate(0b10101)).is_ok());
    for (preparers, online) in [(31, 0), (31, 0b101), (31, 0b1111), (31, 0b100101), (15, 7), (63, 7)] {
        assert_eq!(Order::decode(&p, preparers, &gate(online)), Err(Abort::Order));
    }
}

/// At 4,096 parts, gates and attempts a party joins no batch, until a list or its caller drops some.
#[test]
fn a_full_party_joins_no_batch() {
    let new = |count| vec![New { turn: 0, slot: 0 }; count];
    let parts = |count| Order { online: 0, kept: new(count), fresh: vec![], attempts: vec![], gates: 0 };
    let gates = |count| Order { online: 0, kept: vec![], fresh: vec![], attempts: vec![], gates: count };
    let attempts = |count: usize| {
        let attempts = (0..count / 2).map(|i| [Named::New(i), Named::New(i)]).collect();
        Order { fresh: new(count / 2), attempts, gates: count % 2, ..parts(count / 2) }
    };
    for order in [&parts as &dyn Fn(usize) -> Order, &gates, &attempts] {
        let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
        let state = |w: &World| (w.parties[0].held(), w.parties[0].joined());
        let held = |w: &World| state(w).0.iter().sum::<usize>();
        while held(&w) < 4095 {
            w.order(&order((4095 - held(&w)).min(64))).unwrap();
        }
        let (batch, full) = (w.order(&gates(1)).unwrap(), state(&w));
        let refused = Err(Fail::Party(0, Silence::Aborted(Abort::Order)));
        assert_eq!((held(&w), w.order(&gates(1)), state(&w)), (4096, refused, full));
        let listed = short(&Name { batch, index: 0 });
        w.parties.iter_mut().for_each(|x| drop(x.salt(&[1; 64], &listed).unwrap()));
        assert!(w.order(&order(64)).is_ok() && w.order(&gates(1)).is_err());
        w.discard();
        assert!(w.order(&gates(1)).is_ok());
    }
}

#[test]
fn the_coordinator_keeps_at_most_1024_attempts_ready() {
    let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
    w.ideal = Some(Twist::default());
    let refused = Err(Fail::Coordinator(Abort::Order));
    (1..16).for_each(|i| w.batch(&mut Meter::new(3), 64 * i).unwrap());
    w.batch(&mut Meter::new(3), 1000).unwrap();
    assert_eq!(w.batch(&mut Meter::new(3), 1025), refused);
    w.batch(&mut Meter::new(3), 1024).unwrap();
    assert_eq!((w.batch(&mut Meter::new(3), 1), w.coordinator.ready().0.len()), (refused, 1024));
}

/// A new message cuts runs whose replies have spent a K and never arrive. The parties still drop these parts.
#[test]
fn runs_that_a_new_message_cuts_leave_nothing() {
    let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
    (w.ideal, w.coordinator.at_once) = (Some(Default::default()), 16);
    for i in 0..60u8 {
        let (ready, gates) = (w.coordinator.ready().0.len(), w.coordinator.ready().1.len());
        if ready < 16 || gates < 2 {
            w.batch(&mut Meter::new(3), ready + 64).unwrap();
            assert!(w.parties[0].held()[0] < 128, "{i}");
        }
        let (approval, kept) =
            (Approval::new(w.parties[0].group(), b"", &[i]).unwrap(), w.coordinator.counts.kept);
        let mut turn = w.coordinator.begin(b"", &[i]).unwrap();
        while let (Turn::Send(out), true) = (&turn, w.coordinator.counts.kept == kept) {
            let answers: Vec<_> =
                (0..3).map(|j| w.parties[j].sign(Some(&approval), &out[j]).unwrap()).collect();
            turn = w.coordinator.round(&answers).unwrap();
        }
    }
}

/// The bytes of the last salt give no salt, whether or not a batch has used it.
#[test]
fn bytes_for_a_salt_serve_once_in_a_row() {
    let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
    w.ideal = Some(Twist::default());
    w.batch(&mut Meter::new(3), 1).unwrap();
    w.batches = 0;
    assert_eq!(w.batch(&mut Meter::new(3), 2), Err(Fail::Party(0, Silence::Aborted(Abort::Used))));
    w.discard();
    let x = &mut w.parties[0];
    assert_eq!(x.salt(&w.seeds.get("salt", 0, 0), &[]), Err(Abort::Used));
    let mut other = [1; 64];
    assert!(x.salt(&other, &[]).is_ok() && x.salt(&other, &[]) == Err(Abort::Used));
    other[63] = 2;
    assert!(x.salt(&other, &[]).is_ok());
}

#[test]
fn void_attempts_free_their_k() {
    let mut w = world();
    w.discard();
    w.ideal = Some(Twist { void: Some(1), ..Twist::default() });
    w.batch(&mut Meter::new(3), 4).unwrap();
    assert_eq!((w.parties[0].held(), w.coordinator.counts.void), ([4, 1, 3], 1));
    w.batch(&mut Meter::new(3), 1).unwrap();
    assert_eq!(w.parties[0].held(), [4, 1, 4]);
}

/// An overflow gives a mark where the standard signs. Gates at both ends of their range and second names change nothing.
#[test]
fn edges_end_as_the_standard_ends() {
    let mut w = world();
    let crowd = |y: &Vec<u32>, count| [vec![GAMMA1 - 400; count], y[count..].to_vec()].concat();
    let nonces = |count| w.clear.nonces.iter().map(|x| crowd(&x.1, count)).collect::<Vec<_>>();
    for (twist, marked) in [
        (Twist { nonces: nonces(8), ..Twist::default() }, true),
        (Twist { nonces: nonces(7), gate: Some(0), second: true, ..Twist::default() }, false),
        (Twist { nonces: nonces(0), gate: Some(2046), ..Twist::default() }, false),
    ] {
        w.discard();
        w.ideal = Some(twist);
        w.batch(&mut Meter::new(3), 16).unwrap();
        let signs = |a: &Ask| matches!(w.pass(&a.attempts[0], &a.message, 55).end, End::Signed(_));
        let all = (0..800).map(|i| Ask { message: vec![i as u8], ..w.ask(i / 50, 0) });
        let ask = all.filter(|a| w.whole(&a.attempts[0]) != marked).find(signs).unwrap();
        let z = w.pass(&ask.attempts[0], &ask.message, 55).z;
        let seen = w.run(&ask, ALL, &mut honest);
        assert_eq!(seen.first(Stage::Release), (!marked).then_some(z.as_flattened()));
    }
}

#[test]
fn import_refuses_keys_and_strings_that_do_not_fit() {
    let (p, (pk, sk)) = (Profile::packed(1), common::stock_key(&[1; 32]));
    let among = |n, label| Record::dealt(n, harness::seed::Seeds::Fixed(label));
    let record = among(4, "holders");
    let set_up = |seed, j| record.deal(&common::terms(&p, Long::Aes), &[seed; 64]).remove(j);
    let (own, name, kems) = (set_up(1, 1), set_up(1, 1).name, &record.kems[..]);
    let names = (kems, OWNER, &name);
    let dealt = split(&p, &own.terms, names, &keep(&sk), &[2; 64]).unwrap();
    let share = take(&p, (OWNER, &[]), record.with(&own), &pk, &dealt[1]).unwrap();
    let stored = || Share::decode(&share.encode()).unwrap();
    assert!(stored().encode() == share.encode() && share.fits(&own) && !share.fits(&set_up(1, 2)));
    assert!(Party::new(stored(), set_up(2, 1)).is_err() && Party::new(stored(), set_up(1, 1)).is_ok());
    assert_eq!(
        take(&p, (OWNER, &[[1; 64], share.group().kid]), record.with(&own), &pk, &dealt[1]).err(),
        Some(Abort::Used)
    );
    for list in [[share.group().kid, [1; 64]], [share.group().kid; 2]] {
        assert_eq!(take(&p, (OWNER, &list), record.with(&own), &pk, &dealt[1]).err(), Some(Abort::Used));
    }
    assert!(take(&p, (OWNER, &[[1; 64]]), record.with(&own), &pk, &dealt[1]).is_ok());
    // The report, and a torn group, vector or origin.
    let (report, g) = (share.report(&own).unwrap(), share.group());
    assert!((report.kid, report.tr, report.holders, report.setup) == (g.kid, g.tr, g.holders, own.name));
    assert!(report.profile == g.profile.encode() && report.keys == Made::of(&[5; 32]));
    assert_eq!(report.shares, Made::of(&[9; 32]));
    let whole = share.encode();
    for at in [140, GROUP_BYTES + 1, whole.len() - 200, whole.len() - 65] {
        let mut torn = whole.to_vec();
        torn[at] ^= 1;
        assert!(!Share::decode(&torn).is_ok_and(|s| s.report(&own).is_some()));
    }
    for dealer in [None, Some(&[6; 32][..]), Some(&record.digest()[..])] {
        assert_eq!(take(&p, (OWNER, &[]), (&own, dealer, kems), &pk, &dealt[1]).err(), Some(Abort::Order));
    }
    // The same fresh bytes give other points for another set-up or owner.
    for other in [(kems, OWNER, &[5; 64]), (kems, &[5; 32], &name)] {
        let at = GROUP_BYTES + 65;
        assert!(
            split(&p, &own.terms, other, &keep(&sk), &[2; 64]).unwrap()[1][at..at + 64]
                != dealt[1][at..at + 64]
        );
    }
    // Other terms under the named set-up.
    let renamed = |p: &Profile, n, f, slots, label| {
        let (known, terms) = (among(p.n, "holders"), Terms { n, f, slots, ..own.terms });
        let terms = among(p.n, label).named(&terms);
        let mut b = seed_engine::keys::deal(&terms, &known.digest(), &[1; 64]).unwrap()[1].encode().to_vec();
        b[68..132].copy_from_slice(&name);
        // Keys whose dealt name does not fit read as keys of a run.
        let dealer = known.dealer.filter(|_| terms == own.terms);
        let terms = known.named(&common::terms(p, Long::Aes));
        let dealt = split(p, &terms, (&known.kems, OWNER, &name), &keep(&sk), &[2; 64]).unwrap();
        take(p, (OWNER, &[]), (&Keys::forged(&b), dealer, &known.kems), &pk, &dealt[1]).err()
    };
    let (five, refused) = (Profile { n: 5, ..Profile::least(1) }, Some(Abort::Order));
    assert_eq!([renamed(&p, 4, 1, 2, "holders"), renamed(&five, 5, 1, 1, "holders")], [None; 2]);
    let others =
        [(4, 2, "strangers"), (5, 2, "holders"), (4, 1, "holders")].map(|x| renamed(&p, x.0, 1, x.1, x.2));
    assert!(others == [refused; 3] && renamed(&five, 5, 2, 1, "holders") == refused);
    // A run among the holders, and one among strangers.
    let run =
        |label| common::keys::set_up(&mut Meter::new(4), &own.terms, harness::seed::Seeds::Fixed(label));
    let (named, strangers) = (run("holders").unwrap(), run("strangers").unwrap());
    let string =
        split(&p, &named[1].terms, (kems, OWNER, &named[1].name), &keep(&sk), &[3; 64]).unwrap().remove(1);
    assert!(take(&p, (OWNER, &[]), (&named[1], None, kems), &pk, &string).is_ok());
    assert_eq!(take(&p, (OWNER, &[]), (&strangers[1], None, kems), &pk, &string).err(), refused);
    // Other keys under the name of the admitted ones.
    let mut copied = set_up(2, 1).encode().to_vec();
    copied[68..132].copy_from_slice(&set_up(1, 1).name);
    assert!(Party::new(stored(), Keys::forged(&copied)).is_err());
    for (range, value) in [(GROUP_BYTES..GROUP_BYTES + 1, 4), (GROUP_BYTES + 1..GROUP_BYTES + 4, 0xff)] {
        let mut bad = share.encode().to_vec();
        bad[range].fill(value);
        assert_eq!(Share::decode(&bad).err(), Some(Abort::Malformed));
    }
    // A whole key with one coefficient at -4 or -5.
    for (value, end) in [(4, None), (5, Some(Abort::Malformed))] {
        let (mut parts, mut t, mut pk) = (sk_decode(MlDsa65, &sk), [[0; 256]; 6], pk.clone());
        parts.s2[0][0] = mldsa::Q - value;
        mldsa::sample::expand_a(MlDsa65, &parts.rho).times(&parts.s1[..5], &mut t);
        (0..6).for_each(|i| mldsa::ring::add_assign(&mut t[i], &parts.s2[i]));
        mldsa::sign::split_public(MlDsa65, &parts.rho, &mut t, &mut pk);
        parts.t0[..6].copy_from_slice(&t);
        parts.tr = mldsa::hash::tr(&pk);
        let mut made = sk.to_vec();
        sk_encode(MlDsa65, &parts, &mut made);
        assert_eq!(split(&p, &own.terms, names, &keep(&made), &[2; 64]).err(), end);
    }
    for at in [64, 4000] {
        let mut bad = sk.to_vec();
        bad[at] ^= 0xf;
        assert_eq!(split(&p, &own.terms, names, &keep(&bad), &[2; 64]).err(), Some(Abort::Malformed));
    }
    assert_eq!(split(&p, &own.terms, names, &keep(&sk[1..]), &[2; 64]).err(), Some(Abort::Malformed));
    assert_eq!(
        split(&Profile { t: 2, ..p }, &own.terms, names, &keep(&sk), &[2; 64]).err(),
        Some(Abort::Order)
    );
    // The owner deals only on the sizes and holders that were reported.
    let (t, wide) = (own.terms, among(5, "holders").named(&Terms { n: 5, slots: 1, ..own.terms }));
    let on = |p: &Profile, t: Terms| {
        split(p, &t, (&among(p.n, "holders").kems, OWNER, &name), &keep(&sk), &[2; 64]).err()
    };
    assert_eq!([on(&five, wide), on(&five, Terms { f: 2, ..wide })], [None, refused]);
    let others = [Terms { n: 5, ..t }, Terms { slots: 1, ..t }, Terms { holders: [8; 64], ..t }];
    assert_eq!(others.map(|t| on(&p, t)), [refused; 3]);
    let other = common::stock_key(&[3; 32]).0;
    assert_eq!(take(&p, (OWNER, &[]), record.with(&set_up(1, 0)), &pk, &dealt[1]).err(), Some(Abort::Order));
    let stranger = [&OWNER[..31], &[8]].concat();
    assert_eq!(take(&p, (&stranger, &[]), record.with(&own), &pk, &dealt[1]).err(), Some(Abort::Order));
    assert_eq!(take(&p, (OWNER, &[]), record.with(&set_up(2, 1)), &pk, &dealt[1]).err(), Some(Abort::Order));
    assert_eq!(take(&p, (OWNER, &[]), record.with(&own), &other, &dealt[1]).err(), Some(Abort::Order));
    assert_eq!(
        take(&Profile { approvers: 3, ..p }, (OWNER, &[]), record.with(&own), &pk, &dealt[1]).err(),
        Some(Abort::Order)
    );
    let len = dealt[1].len();
    let (name, last) = (GROUP_BYTES + 1..GROUP_BYTES + 2, len - 66..len - 64);
    for (range, why) in [(name, Abort::Order), (last, Abort::Malformed)] {
        let mut bad = dealt[1].to_vec();
        bad[range].fill(0xff);
        let body = bad.len() - 64;
        bad.truncate(body);
        seed_engine::hash::end("yedoma/string", &mut bad);
        assert_eq!(take(&p, (OWNER, &[]), record.with(&own), &pk, &bad).err(), Some(why));
    }
    // A torn string fails at its digest, and passes under a digest that fits.
    let mut torn = dealt[1].to_vec();
    torn[len - 600..].fill(0);
    for bad in [&dealt[1][..len - 1], &torn[..]] {
        assert_eq!(take(&p, (OWNER, &[]), record.with(&own), &pk, bad).err(), Some(Abort::Malformed));
    }
    torn.truncate(len - 64);
    seed_engine::hash::end("yedoma/string", &mut torn);
    assert!(take(&p, (OWNER, &[]), record.with(&own), &pk, &torn).is_ok());
}

#[test]
fn profiles_keep_their_bounds() {
    let p = Profile::packed(2);
    assert_eq!(Profile::decode(&p.encode()), Ok(p));
    assert_eq!(Profile::decode(&[&p.encode()[..7], &[0]].concat()), Err(Abort::Order));
    assert_eq!(Profile::decode(&[&p.encode()[..6], &[15, 1]].concat()), Err(Abort::Order));
    let free = Profile { n: 4, m: 4, t: 3, fixed: false, ..Profile::least(1) };
    assert!(free.valid() && Profile { n: 31, ..free }.valid());
    assert!(Profile { fixed: true, approval: true, ..free }.valid());
    for bad in [
        Profile::least(9),
        Profile { approvers: 2, ..p },
        Profile { approvers: 8, ..p },
        Profile { slots: 4, ..p },
        Profile { slots: 0, ..p },
        Profile { approval: false, ..p },
        Profile { flat: false, ..p },
        Profile { n: 8, ..p },
        Profile { approval: true, ..free },
        Profile { t: 5, fixed: true, ..free },
        Profile { m: 5, fixed: true, ..free },
        Profile { n: 32, ..free },
        Profile { m: 5, n: 5, ..free },
        Profile { flat: true, ..Profile::least(2) },
        Profile { fixed: false, ..Profile::least(2) },
        Profile { t: 4, ..Profile::least(2) },
    ] {
        assert_eq!(Profile::decode(&bad.encode()), Err(Abort::Order));
    }
}

#[test]
fn a_pass_beside_a_run_keeps_k_spent() {
    for rounds in [4, 6] {
        let mut w = World::ready(&Profile::least(1), 0, Limits::ALL);
        let ask = w.pick(0, 0, 55, |e| *e == End::Z).1;
        let kept = w.parties[0].attempt(&ask.attempts[0]).unwrap().1;
        let new = w.parties[0].part(&kept).unwrap().new;
        w.run(&Ask { rounds, ..ask }, Limits::ALL, &mut honest);
        w.order(&Order { online: 0, kept: vec![], fresh: vec![], attempts: vec![], gates: 1 }).unwrap();
        w.parties.iter_mut().for_each(|x| x.withdraw());
        assert_eq!(w.order(&World::again(kept, new)).is_ok(), rounds == 4);
    }
}

#[test]
fn an_f_that_an_attempt_has_taken_joins_no_batch() {
    let (mut w, new) = (world(), New { turn: 0, slot: 0 });
    let attempts = vec![[Named::New(0), Named::New(0)]];
    let batch =
        w.order(&Order { online: 0, kept: vec![new], fresh: vec![new; 2], attempts, gates: 0 }).unwrap();
    for (index, end) in [(1, Some(Fail::Party(0, Silence::Aborted(Abort::Used)))), (2, None)] {
        let attempts = vec![[Named::New(0), Named::Carried(Name { batch, index })]];
        assert_eq!(
            w.order(&Order { online: 0, kept: vec![new], fresh: vec![], attempts, gates: 0 }).err(),
            end
        );
    }
}

#[test]
fn each_attempt_and_gate_of_a_start_keeps_its_online_set() {
    let (p, new) = (Profile { n: 4, m: 4, t: 3, ..Profile::least(1) }, New { turn: 0, slot: 0 });
    for (online, end) in [(0b111, None), (0b1110, Some(Abort::Used))] {
        let mut w = World::ready(&p, 0, ALL);
        let attempts = vec![[Named::New(0), Named::New(0)]];
        let batch =
            w.order(&Order { online, kept: vec![new], fresh: vec![new], attempts, gates: 1 }).unwrap();
        let ask = w.ask(0, 0);
        let second = Ask { attempts: vec![ask.attempts[0], Name { batch, index: 2 }], ..ask.clone() };
        assert_eq!(start(&mut w, 1, &second, |_| {}).err(), end);
        assert_eq!(
            start(&mut w, 2, &Ask { gates: vec![Name { batch, index: 3 }], ..ask }, |_| {}).err(),
            end
        );
    }
}

/// The first attempt of a start keeps its online set too.
#[test]
fn the_first_attempt_keeps_its_online_set() {
    let (p, new) = (Profile { n: 4, m: 4, t: 3, ..Profile::least(1) }, New { turn: 0, slot: 0 });
    for (online, end) in [(0b111, None), (0b1110, Some(Abort::Used))] {
        let mut w = World::ready(&p, 0, ALL);
        let attempts = vec![[Named::New(0), Named::New(0)]];
        let batch =
            w.order(&Order { online, kept: vec![new], fresh: vec![new], attempts, gates: 0 }).unwrap();
        let (ask, first) = (w.ask(0, 0), Name { batch, index: 2 });
        for (j, attempts) in [(1, vec![first, ask.attempts[0]]), (2, vec![first])] {
            assert_eq!(start(&mut w, j, &Ask { attempts, ..ask.clone() }, |_| {}).err(), end);
        }
    }
}

/// Attempts of other preparers, at the places before the last.
#[test]
fn each_attempt_of_a_start_keeps_its_preparers() {
    let p = Profile { n: 5, m: 4, t: 3, fixed: false, ..Profile::least(1) };
    for (last, end) in [(3, None), (4, Some(Abort::Used))] {
        let (mut w, new) = (World::ready(&p, 0, ALL), New { turn: 0, slot: 0 });
        w.preparers = vec![0, 1, 2, last];
        let attempts = vec![[Named::New(0), Named::New(0)]];
        let batch =
            w.order(&Order { online: 0, kept: vec![new], fresh: vec![new], attempts, gates: 0 }).unwrap();
        let (ask, other) = (w.ask(0, 0), Name { batch, index: 2 });
        let [a, b] = [ask.attempts[0], w.ask(1, 0).attempts[0]];
        for (j, attempts) in [(0, vec![other, a, b]), (1, vec![a, other, b]), (2, vec![a, other])] {
            assert_eq!(start(&mut w, j, &Ask { attempts, ..ask.clone() }, |_| {}).err(), end);
        }
    }
}

/// An order of two attempts on these parts K, each with a new F.
fn on_both(w: &World, online: seed_engine::Set, first: Name, turn: usize, second: Name) -> Order {
    let fresh = vec![New { turn, slot: 0 }, w.parties[1].part(&second).unwrap().new];
    let attempts = vec![[Named::Carried(first), Named::New(0)], [Named::Carried(second), Named::New(1)]];
    Order { online, kept: vec![], fresh, attempts, gates: 0 }
}

/// The first of two carried parts is tested for its online set, its kind, its state and its name.
#[test]
fn the_first_carried_part_is_tested() {
    let (p, new) = (Profile { n: 5, m: 4, t: 3, ..Profile::least(1) }, New { turn: 0, slot: 0 });
    let used = |bad: bool| bad.then_some(Fail::Party(0, Silence::Aborted(Abort::Used)));
    for (online, index) in [(0b111, 0), (0b1110, 0), (0b111, 1), (0b111, 2)] {
        let mut w = World::ready(&p, 0, ALL);
        let good = w.parties[0].attempt(&w.ask(0, 0).attempts[0]).unwrap().1;
        let ahead = Order { online, kept: vec![new], fresh: vec![new], attempts: vec![], gates: 0 };
        let batch = w.order(&ahead).unwrap();
        let order = on_both(&w, 0b111, Name { batch, index }, 0, good);
        assert_eq!(w.order(&order).err(), used((online, index) != (0b111, 0)));
    }
    for rounds in [4, 5] {
        let mut w = world();
        let (a, ask) = w.pick(0, 0, 55, |e| *e != End::Low);
        let kept = [a, a + 1].map(|i| w.parties[0].attempt(&w.ask(i, 0).attempts[0]).unwrap().1);
        let order = on_both(&w, 0, kept[0], w.parties[0].part(&kept[0]).unwrap().new.turn, kept[1]);
        w.run(&Ask { rounds, ..ask }, ALL, &mut honest);
        assert_eq!(w.order(&order).err(), used(rounds == 5));
    }
}

/// The salts and all messages of a real batch come again, on a request with the same body. The twin is the first batch.
#[test]
fn a_batch_that_comes_again_is_refused() {
    let mut w = World::dealt(&Profile::least(4), Long::Aes, harness::seed::Seeds::Run(0));
    let salts = w.salts(&mut Meter::new(9)).unwrap();
    let request = w.coordinator.request(4, &salts).unwrap();
    let mut rounds = vec![w.parties.iter_mut().map(|p| p.join(&request).unwrap()).collect::<Vec<_>>()];
    loop {
        let (replies, last) = w.coordinator.batch(rounds.last().unwrap()).unwrap();
        if last {
            break;
        }
        rounds.push(w.parties.iter_mut().zip(&replies).map(|(p, b)| p.step(b).unwrap()).collect());
    }
    let before = w.coordinator.ready().0;
    w.coordinator.ask();
    assert_eq!(w.coordinator.request(before.len() + 4, &salts).unwrap(), request);
    let ends: Vec<_> = rounds.iter().map(|sent| w.coordinator.batch(sent).map(|x| x.1)).collect();
    assert!(ends[..ends.len() - 1].iter().all(|end| *end == Ok(false)));
    assert_eq!((ends.last().unwrap(), w.coordinator.ready().0), (&Err(Abort::Used), before));
}

/// A caller repeats its fresh bytes after other ones, and the request and all replies come again. The twin is the first batch.
#[test]
fn a_party_refuses_a_batch_that_comes_again() {
    let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
    w.coordinator.ask();
    let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[7; 64], &[]).unwrap()).collect();
    let (request, mut all) = (w.coordinator.request(1, &salts).unwrap(), Vec::new());
    let mut sent: Vec<_> = w.parties.iter_mut().map(|p| p.join(&request).unwrap()).collect();
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        all.push(replies[0].clone());
        if last {
            break;
        }
        sent = w.parties.iter_mut().zip(&replies).map(|(p, b)| p.step(b).unwrap()).collect();
    }
    let (p, (last, rest)) = (&mut w.parties[0], all.split_last().unwrap());
    assert_eq!(p.verdict(last), Ok(()));
    let held = p.held();
    p.salt(&[8; 64], &[]).unwrap();
    p.salt(&[7; 64], &[]).unwrap();
    p.join(&request).unwrap();
    rest.iter().for_each(|b| drop(p.step(b).unwrap()));
    assert_eq!((p.verdict(last), p.held()), (Err(Abort::Used), held));
}

/// The same if it left two items, and later batches have left others behind them.
#[test]
fn each_held_name_bars_its_batch() {
    let new = |count| vec![New { turn: 0, slot: 0 }; count];
    let parts = |count| Order { online: 0, kept: new(count), fresh: vec![], attempts: vec![], gates: 0 };
    let gates = |count| Order { gates: count, ..parts(0) };
    let attempt = Order { fresh: new(1), attempts: vec![[Named::New(0); 2]], ..parts(1) };
    for (first, later) in
        [(parts(2), parts(1)), (parts(1), gates(1)), (parts(2), attempt), (gates(2), gates(1))]
    {
        let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
        assert!(w.order(&first).is_ok() && w.order(&later).is_ok());
        w.batches = 0;
        assert_eq!(w.order(&first), Err(Fail::Party(0, Silence::Aborted(Abort::Used))));
    }
}

#[test]
fn each_named_part_must_exist() {
    let (p, new) = (Profile::least(1), vec![New { turn: 0, slot: 0 }; 2]);
    let order = |k| Order {
        online: 0,
        kept: new.clone(),
        fresh: new.clone(),
        attempts: vec![[Named::New(k), Named::New(0)], [Named::New(1); 2]],
        gates: 0,
    };
    assert_eq!([order(0).fits(&p, &[]), order(2).fits(&p, &[])], [Ok(()), Err(Abort::Order)]);
}

/// The twin is the first batch.
#[test]
fn a_batch_comes_again_while_the_run_holds_its_gate() {
    let mut w = World::dealt(&Profile::least(1), Long::Aes, harness::seed::Seeds::Run(0));
    let salts = w.salts(&mut Meter::new(3)).unwrap();
    let request = w.coordinator.request(1, &salts).unwrap();
    let mut rounds = vec![w.parties.iter_mut().map(|p| p.join(&request).unwrap()).collect::<Vec<_>>()];
    loop {
        let (replies, last) = w.coordinator.batch(rounds.last().unwrap()).unwrap();
        if last {
            w.parties.iter_mut().zip(&replies).for_each(|(p, b)| p.verdict(b).unwrap());
            break;
        }
        rounds.push(w.parties.iter_mut().zip(&replies).map(|(p, b)| p.step(b).unwrap()).collect());
    }
    w.batch(&mut Meter::new(3), 2).unwrap();
    let c = &mut w.coordinator;
    assert_eq!((c.ready().0.len(), c.ready().1.len()), (2, 1));
    let gate = c.ready().1[0];
    let approval = Approval::new(w.parties[0].group(), b"", b"one").unwrap();
    let mut turn = c.begin(b"", b"one").unwrap();
    while let (Turn::Send(out), 1) = (&turn, c.counts.runs) {
        let answers: Vec<_> = (0..3).map(|j| w.parties[j].sign(Some(&approval), &out[j]).unwrap()).collect();
        turn = c.round(&answers).unwrap();
    }
    assert_eq!((c.counts.runs, c.counts.gates), (2, 0));
    assert!(c.live().unwrap().0.gates == [gate] && c.ready().1.is_empty());
    for _ in 0..6 {
        c.ask();
        if c.request(1, &salts).unwrap() == request {
            let last = rounds.iter().map(|sent| c.batch(sent).map(|x| x.1)).last().unwrap();
            let twice = c.ready().1 == [gate] && c.live().unwrap().0.gates == [gate];
            assert_eq!((last, twice), (Err(Abort::Used), false));
            return;
        }
        c.fail();
    }
    panic!("the request did not come again");
}

#[test]
fn keys_on_a_family_are_refused() {
    let pairs = seed_engine::family::Family::covering(5, 1, 2, &[3, 12, 17]).unwrap();
    let record = Record::dealt(5, harness::seed::Seeds::Run(0));
    let terms = record.named(&common::terms(&Profile::least(2), Long::Aes));
    let both = [
        seed_engine::keys::deal(&terms, &record.digest(), &[1; 64]),
        seed_engine::keys::deal_on(&terms, &pairs, &record.digest(), &[1; 64]),
    ];
    for (on, keys) in both.into_iter().map(Option::unwrap).enumerate() {
        let want = (on == 1).then_some(Abort::Order);
        let p = Profile::least(2);
        assert_eq!(common::deal(&p, (&keys, &record), &[1; 32], &[2; 64]).err(), want);
        assert_eq!(yedoma::keygen::Keygen::new(&p, record.with(&keys[0]), &[3; 64]).err(), want);
    }
}
