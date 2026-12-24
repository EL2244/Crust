//! The sealed layer on the sessions of this crate.
#![allow(clippy::type_complexity)]
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Hop, Meter, Phase};
use moulin_core::field::Fp;
use moulin_core::pack::read_values;
use moulin_core::pick::OffsetTable;
use moulin_core::shamir::Fit;
use moulin_helped::committee::batch;
use moulin_helped::reshare;
use moulin_helped::sealed::{Desk, Reshare};
use moulin_majority::channel::chained;
use moulin_majority::committee::{SHARE, Task};
use moulin_majority::coordinator::{Failure, Keying};
use moulin_majority::extension::K;
use moulin_majority::sealed::{Chain, HASH, Source, Stop, sealed_task};
use moulin_majority::sign::Batch;
use moulin_majority::suite::D;
use moulin_majority::wire::parts;
use moulin_majority::{Abort, Step};
use run::World;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

fn sent<T>(step: Result<Step<T>, Abort>) -> Vec<u8> {
    match step.expect("the party answers") {
        Step::Send(message) | Step::Done(_, message) => message,
    }
}

/// The first element mod P in the messages of three new parties, at degree 1.
fn element(rows: &[&[u8]]) -> K {
    let rows = Vec::from_iter(rows.iter().flat_map(|row| read_values::<Fp>(&row[..11 * D / 2])));
    K::at(&Fit::at_zero(&[1, 2, 3], 1).open(&rows).unwrap(), 0)
}

#[test]
fn copies_of_all_new_parties_show_the_tag_key_only_without_the_layer() {
    for sealed in [false, true] {
        let mut world = World::new(6, Seeds::Fixed("sealed"));
        world.sealed = sealed;
        let (old, new) = (world.committee(2, 1, 0, 3), world.committee(2, 1, 3, 3));
        let on = world.keygen(&mut Meter::new(6), &old, 0).ok().unwrap();
        let (mut meter, log) = (Meter::new(6), Rc::new(RefCell::new(BTreeMap::new())));
        let keep = log.clone();
        meter.tamper(move |hop, message| {
            keep.borrow_mut().insert((hop.step, hop.party, hop.from_party), message.clone());
            Some(message)
        });
        world.reshare(&mut meter, &on, 0, &[1, 2], &new, 3).ok().unwrap();
        let log = log.take();
        // Copies of the new parties after reply 3, which then hear a sum with the first value of the key moved by 1.
        let copy = |i: usize| {
            let (node, seeds) =
                (&world.nodes[i], [0, 1].map(|k| world.seeds.get("reshare", i, 2 * world.count + k)));
            let (kem, hedge, task) =
                (node.kem[..].try_into().unwrap(), node.hedge[..].try_into().unwrap(), &log[&(0, i, false)]);
            let mut party = match sealed {
                true => Reshare::take(&on, &new, kem, task, &Source::new(&seeds[0], hedge, 0)).unwrap().0,
                false => Reshare::unsealed(reshare::Reshare::take(&on, &new, kem, task, &seeds).unwrap().0),
            };
            (1..4).for_each(|r| assert_eq!(sent(party.round(&log[&(r, i, false)])), log[&(r, i, true)]));
            party
        };
        let moved = |i: usize| {
            let mut reply = log[&(4, i, false)].clone();
            reply[4] ^= 1;
            reply
        };
        let mut copies = [3, 4, 5].map(copy);
        let mut messages = Vec::from_iter((3..6).map(|i| sent(copies[i - 3].round(&moved(i)))));
        let task = Task::reshare(&on, &[1, 2], &new).unwrap();
        if sealed {
            // The round opens on the recorded view, and not on the moved one, which the old parties have not tagged.
            let next = |view: [u8; 64], reply: &[u8]| {
                chained(&view, &reply[4..parts(reply)[1]], &reply[reply.len() - 5 * HASH..])
            };
            let session = sealed_task(task.clone()).session(&log[&(1, 3, false)][4..4 + 5 * 64]);
            let before = (1..4).fold(session, |view, r| next(view, &log[&(r, 3, false)]));
            // It gives the places whose messages stay shut.
            let shut = |reply: &[u8], news: Vec<Vec<u8>>| {
                let mut chain = Chain::new(true);
                (chain.view, chain.round) = (next(before, reply), 5);
                let olds = [0, 1].map(|i| log[&(4, i, true)].clone());
                match chain.open(
                    &task.group,
                    &[],
                    &[],
                    &Vec::from_iter(olds.into_iter().chain(news).map(Some)),
                ) {
                    Ok(_) => vec![],
                    Err(Stop::Hand(hand)) => Vec::from_iter((0..5).filter(|&p| !hand[p].is_empty())),
                    Err(_) => panic!("each message has its form"),
                }
            };
            assert_eq!(
                shut(&log[&(4, 3, false)], Vec::from_iter((3..6).map(|i| log[&(4, i, true)].clone()))),
                []
            );
            assert_eq!(shut(&moved(3), messages), [0, 1, 2, 3, 4]);
            continue;
        }
        let mut follower = reshare::Reshare::follow(&task, &on, &new);
        let common = |reply: &[u8]| reply[..parts(reply)[1]].to_vec();
        (1..4).for_each(|r| drop(follower.round(&common(&log[&(r, 3, false)]))));
        follower.round(&common(&moved(3))).ok().unwrap();
        let coin = element(&Vec::from_iter(messages.iter().map(|m| &m[..])));
        for _ in 5..7 {
            let all = Vec::from_iter([None, None].into_iter().chain(messages.into_iter().map(Some)));
            let reply = Keying::relay(follower.channel(), &all).unwrap();
            follower.round(&reply.shared()).ok().unwrap();
            messages = Vec::from_iter((0..3).map(|i| sent(copies[i].round(&reply.to(2 + i)))));
        }
        let lists = [
            messages.iter().map(|m| &m[..]).collect::<Vec<_>>(),
            (3..6).map(|i| &log[&(6, i, true)][..]).collect(),
        ];
        let keys = (3..6)
            .flat_map(|i| world.nodes[i].share.as_ref().unwrap().mod_p[SHARE + D..SHARE + 2 * D].to_vec());
        let key = K::at(&Fit::at_zero(&[1, 2, 3], 1).open(&Vec::from_iter(keys)).unwrap(), 0);
        let (gap, due) = (element(&lists[0]) - element(&lists[1]), key * coin * coin);
        assert!(gap == due || gap == K::ZERO - due);
    }
}

/// The disputes and the named parties of a batch at 2 of 3, in which one bit changes in one message.
fn findings(step: usize, party: usize, byte: usize) -> Option<(Vec<(u8, u8)>, Vec<u8>)> {
    let mut world = World::new(3, Seeds::Fixed("sealed"));
    let committee = world.committee(2, 1, 0, 3);
    let on = world.keygen(&mut Meter::new(3), &committee, 0).ok().unwrap();
    let mut meter = Meter::new(3);
    meter.tamper(move |hop, mut message| {
        if hop == (Hop { phase: Phase::Offline, step, party, from_party: true }) {
            message[byte] ^= 1;
        }
        Some(message)
    });
    let task = batch(&on, &[1, 2, 3], &[2, 3], 4, 0, 0).unwrap();
    world.prepare(&mut meter, &on, 0, &task).err().map(|found| (found.disputes, found.cheaters))
}

#[test]
fn a_false_tag_on_the_deposit_gives_the_pair() {
    assert_eq!(findings(99, 0, 0), None);
    assert_eq!(findings(19, 1, 0), Some((vec![(1, 2)], vec![])));
    assert_eq!(findings(19, 0, 2 * (48 + HASH)), Some((vec![], vec![1])));
    // The same for a signer's empty message.
    assert_eq!(findings(19, 0, 0), Some((vec![(2, 1)], vec![])));
    assert_eq!(findings(19, 1, 2 * (48 + HASH)), Some((vec![], vec![2])));
    assert_eq!(findings(9, 1, 0), Some((vec![(1, 2)], vec![])));
}

#[test]
fn a_key_in_both_committees_is_refused() {
    let mut world = World::new(6, Seeds::Fixed("sealed"));
    let old = world.committee(2, 1, 0, 3);
    let on = world.keygen(&mut Meter::new(6), &old, 0).ok().unwrap();
    let kem = |i: usize| -> [u8; 64] { world.nodes[i].kem[..].try_into().unwrap() };
    for (first, due) in [(3, None), (2, Some(Abort::Task))] {
        let (to, share) = (world.committee(2, 1, first, 3), world.nodes[0].share.as_ref().unwrap());
        let task = sealed_task(Task::reshare(&on, &[1, 2], &to).unwrap()).write();
        let source = Source::new(&[1; 64], &[2; 64], 0);
        assert_eq!(Reshare::give(share, &to, &kem(0), &task, &source).err(), due);
        assert_eq!(Reshare::take(&on, &to, &kem(4), &task, &source).err(), due);
    }
}

#[test]
fn a_desk_collects_for_its_own_batch() {
    let mut world = World::new(3, Seeds::Fixed("sealed"));
    let committee = world.committee(2, 1, 0, 3);
    let on = world.keygen(&mut Meter::new(3), &committee, 0).ok().unwrap();
    let task = batch(&on, &[1, 2, 3], &[2, 3], 4, 0, 0).unwrap();
    let ready = world.prepare(&mut Meter::new(3), &on, 0, &task).ok().unwrap();
    let (desk, from) = (Desk::start(&on, &task, [[0; 64]; 2], true).unwrap().0, ready.batch());
    let (ch, key, table) =
        (from.ch.branch(&[], &[], &[]), from.key.clone(), OffsetTable::new(on.key.matrix()));
    let (gram, s1, extra) = Default::default();
    let other =
        Batch { ch, key, table, params: from.params, difference: vec![], gram, s1, attempts: vec![], extra };
    assert!(matches!(desk.collect(other, &[None, None, None]), Err(Failure::Abort(Abort::Task))));
}
