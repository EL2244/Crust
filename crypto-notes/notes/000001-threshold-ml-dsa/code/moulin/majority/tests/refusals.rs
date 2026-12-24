//! Each way in which a party refuses, caused by a coordinator that changes its replies, beside a twin that passes.
#![allow(clippy::result_large_err)]
mod common;
use common::run::World;
use common::*;
use harness::seed::Seeds;
use harness::{Hop, Meter, Phase};
use moulin_majority::Abort;
use moulin_majority::committee::{Committee, Task};
use moulin_majority::keygen::KeyGen;
use moulin_majority::prepare::Prepare;
use moulin_majority::reshare::Reshare;
use moulin_majority::select::Findings;

/// Runs a plain batch at 3 of 3 whose coordinator passes the reply of this step to these machines through a change.
/// It gives the first refusal of each machine.
fn batch(
    step: usize,
    machines: &'static [usize],
    change: fn(&mut Vec<u8>),
) -> (Vec<Option<Abort>>, Result<(), Findings>) {
    let (mut world, shared) = keyed("refusals", 3, 3);
    let mut meter = Meter::new(6);
    meter.tamper(move |hop: Hop, mut message| {
        if hop.phase == Phase::Offline && hop.step == step && !hop.from_party && machines.contains(&hop.party)
        {
            change(&mut message);
        }
        Some(message)
    });
    let out = world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3])).map(|_| ());
    (world.nodes[..3].iter().map(|node| node.aborted).collect(), out)
}

fn unchanged(_: &mut Vec<u8>) {}

#[test]
fn the_twin_passes() {
    let (aborted, out) = batch(1, &[0, 1, 2], unchanged);
    assert!(out.is_ok() && aborted.iter().all(Option::is_none));
}

#[test]
fn a_short_reply_is_malformed() {
    let (aborted, _) = batch(6, &[0], |message| {
        message.pop();
    });
    assert_eq!(aborted[0], Some(Abort::Malformed));
}

#[test]
fn a_changed_own_nonce_is_refused() {
    let (aborted, _) = batch(1, &[0], |message| message[4] ^= 1);
    assert_eq!(aborted[0], Some(Abort::OwnEntryChanged));
}

#[test]
fn a_changed_own_entry_in_an_echo_is_refused() {
    // The replies to rounds 16 and 19 list the entries of echoes, and party 1's stands first.
    for step in [16, 19] {
        assert_eq!(
            batch(step, &[0], |message| message[4] ^= 1).0[0],
            Some(Abort::OwnEntryChanged),
            "step {step}"
        );
    }
}

#[test]
fn a_false_length_of_the_common_part_is_malformed() {
    // The reply to round 3 has a private part, so each other length cuts it at a false place.
    let changes: [fn(&mut Vec<u8>); 3] =
        [|message| message[0] ^= 1, |message| message[3] ^= 1, |message| message.truncate(3)];
    for change in changes {
        assert_eq!(batch(3, &[0], change).0[0], Some(Abort::Malformed));
    }
    // The reply to round 6 has none. A length past the end reads as the end, and a shorter one does not.
    let (aborted, out) = batch(6, &[0], |message| message[3] ^= 1);
    assert!(out.is_ok() && aborted.iter().all(Option::is_none));
    assert_eq!(batch(6, &[0], |message| message[..4].fill(0)).0[0], Some(Abort::Malformed));
}

#[test]
fn a_false_tag_brings_a_complaint_against_its_sender() {
    // The reply to round 3 ends with the tags on the echo of the deal, from index 2 and then index 3.
    let (aborted, _) = batch(3, &[0], |message| *message.last_mut().unwrap() ^= 1);
    assert_eq!(aborted[0], Some(Abort::Complaint(3)));
}

#[test]
fn an_opened_square_must_be_a_nonzero_square() {
    let (aborted, _) = batch(3, &[0, 1, 2], |message| first_value(message, 0));
    assert_eq!(aborted, vec![Some(Abort::NoSquare); 3]);
    // 7 is no square mod P, and 4 is one, which only the check can refuse.
    let [seven, four] = [batch(3, &[0], |m| first_value(m, 7)), batch(3, &[0], |m| first_value(m, 4))];
    assert!(seven.0[0] == Some(Abort::NoSquare) && four.0[0] != Some(Abort::NoSquare));
}

#[test]
fn an_opened_value_that_must_be_a_bit_and_is_not_is_refused() {
    // The reply to round 10 opens [r < P] for each candidate first.
    let (aborted, _) = batch(10, &[0, 1, 2], |message| first_value(message, 2));
    assert_eq!(aborted, vec![Some(Abort::NoBit); 3]);
}

#[test]
fn points_of_a_coin_on_no_line_are_refused() {
    // Round 11 lists each party's points of the first coins. The last entry changes.
    // It ends with the coin mod q, and rounds 13 and 15 list a coin mod P.
    for round in [11, 13, 15] {
        let (aborted, _) = batch(round, &[0], |message| *message.last_mut().unwrap() ^= 1);
        assert_eq!(aborted[0], Some(Abort::Inconsistent), "round {round}");
    }
}

#[test]
fn an_honest_key_generation_passes_or_ends_in_retry() {
    let mut world = run::World::unsealed(3, harness::seed::Seeds::Fixed("retry"));
    let committee = world.committee(3, 0, 3);
    let (mut passed, mut retried) = (false, false);
    for _ in 0..400 {
        match forget(&mut world, 0..3).keygen_once(&mut Meter::new(3), &committee, 0) {
            Ok(_) => passed = true,
            Err(moulin_majority::coordinator::Failure::Abort(Abort::Retry)) => retried = true,
            Err(_) => panic!("an honest key generation failed"),
        }
        if passed && retried {
            break;
        }
    }
    assert!(passed && retried);
}

#[test]
fn a_task_for_another_key_or_set_is_refused() {
    let (world, shared) = keyed("refusals", 3, 3);
    let (_, other) = keyed("other key", 3, 3);
    let share = world.nodes[0].share.as_ref().unwrap();
    let seed = [7; 64];
    assert!(Prepare::start(share, &plain(&shared, &[1, 2, 3]).write(), &seed).is_ok());
    assert_eq!(Prepare::start(share, &plain(&other, &[1, 2, 3]).write(), &seed).err(), Some(Abort::Task));
    let mut bytes = plain(&shared, &[1, 2, 3]).write();
    *bytes.last_mut().unwrap() ^= 1;
    assert_eq!(Prepare::start(share, &bytes, &seed).err(), Some(Abort::Task));
    let short = Task::batch(&shared, &[1, 2], 4, 0, 0);
    assert!(short.is_none(), "a set below T is no task");
}

#[test]
fn a_reply_after_the_end_is_out_of_turn() {
    let (mut world, shared) = keyed("refusals", 3, 3);
    world.prepare(&mut Meter::new(6), &shared, 0, plain(&shared, &[1, 2, 3])).ok().unwrap();
    let party = world.nodes[0].prepare.as_mut().unwrap();
    assert_eq!(party.round(&[]).err(), Some(Abort::OutOfTurn));
}

#[test]
fn values_out_of_range_are_malformed() {
    let (aborted, _) = batch(5, &[0], |message| message[4..10].fill(255));
    assert_eq!(aborted[0], Some(Abort::Malformed));
    // The coordinator names the sender of such a value in the same round.
    let ((mut world, shared), mut meter) = (keyed("refusals", 3, 3), Meter::new(6));
    meter.tamper(|hop, mut message| {
        if (hop.step, hop.party, hop.from_party) == (4, 1, true) {
            message[..6].fill(255);
        }
        Some(message)
    });
    let found = world.prepare(&mut meter, &shared, 0, plain(&shared, &[1, 2, 3])).err().unwrap();
    assert_eq!((found.cheaters, meter.of(Phase::Offline).rounds), (vec![2], 5));
}

#[test]
fn keying_confirms_after_its_last_round_alone_and_ends_on_a_refusal() {
    let (world, shared) = keyed("refusals", 3, 3);
    let (next, seeds, kem) =
        (world.committee(3, 3, 3), [[1; 64], [2; 64]], |i: usize| world.nodes[i].kem[..].try_into().unwrap());
    let keygen = || KeyGen::start(&next, kem(3), &Task::keygen(&next).write(), &seeds).unwrap().0;
    let task = Task::reshare(&shared, &[1, 2, 3], &next).unwrap().write();
    let reshare = || Reshare::take(&shared, &next, kem(3), &task, &seeds).unwrap().0;
    assert_eq!([keygen().confirm(&[]), reshare().confirm(&[])], [Err(Abort::OutOfTurn); 2]);
    let (mut a, mut b) = (keygen(), reshare());
    assert_eq!([a.round(&[], &[0; 64]).err(), b.round(&[]).err()], [Some(Abort::Malformed); 2]);
    assert_eq!([a.round(&[], &[0; 64]).err(), b.round(&[]).err()], [Some(Abort::OutOfTurn); 2]);
}

#[test]
fn nobody_encapsulates_to_a_blank_key() {
    let takes = |first: u8, last: u8, seed: u8| {
        let key = [&[first][..], &[0; 1_534], &[last], &[seed; 32]].concat();
        moulin_majority::ext::encapsulate(&key, &[1; 32]).is_some()
    };
    assert!(!takes(0, 0, 0) && !takes(0, 0, 7) && !takes(1, 0, 0) && !takes(0, 1, 0));
    assert!(moulin_majority::ext::encapsulate(&[1; 1_568], &[1; 32]).is_some());
    for sealed in [false, true] {
        let mut world = World::new(6, Seeds::Fixed("blank"));
        world.sealed = sealed;
        let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
        let blank = |on: &Committee| {
            Committee::new(3, &[on.key(1).to_vec(), on.key(2).to_vec(), vec![0; 1_568]], &[9; 96]).unwrap()
        };
        assert!(world.keygen_once(&mut Meter::new(6), &blank(&old), 0).is_err());
        assert!(world.nodes[..2].iter().all(|node| node.keygen.is_none()));
        let on = world.keygen(&mut Meter::new(6), &old, 0).ok().unwrap();
        assert!(world.reshare(&mut Meter::new(6), &on, 0, &[1, 2, 3], &blank(&new), 3).is_err());
        assert!(world.nodes[..5].iter().all(|node| node.reshare.is_none()));
        assert!(world.reshare(&mut Meter::new(6), &on, 0, &[1, 2, 3], &new, 3).is_ok());
    }
}

#[test]
fn each_key_of_a_committee_has_its_own_place() {
    let keys = Vec::from_iter((1..=5).map(|i| vec![i; 1_568]));
    let shifted =
        [[&keys[0][..], &keys[1]].concat(), keys[2].clone(), keys[3].clone(), keys[4].clone(), vec![]];
    let made = |keys: &[Vec<u8>]| moulin_majority::committee::Committee::new(3, keys, &[0; 96]).is_some();
    assert!(made(&keys) && !made(&shifted));
}
