//! A coordinator that lies. It makes no test of its own and changes its replies, and honest parties refuse.
#![allow(clippy::result_large_err)]
mod common;
use common::*;
use harness::{Meter, Phase};
use moulin_core::field::Fq;
use moulin_core::pack::Vector;
use moulin_majority::committee::Task;
use moulin_majority::open::symbol_form;
use moulin_majority::suite::D;
use moulin_majority::wire::{Cut, Field, Route, reply};
use moulin_majority::{Abort, Step};

/// How each party ends a plain batch at 3 of 3: None if it holds the batch.
fn ends(change: &dyn Fn(usize, usize, &mut Vec<u8>)) -> Vec<Option<Abort>> {
    let (world, shared) = keyed("liar", 3, 3);
    relay(&world, &shared, 19, change).into_iter().map(|one| one.end.expect("the batch ends").err()).collect()
}

#[test]
fn with_no_change_all_parties_hold_the_batch() {
    assert_eq!(ends(&|_, _, _| {}), [None; 3]);
}

#[test]
fn a_false_sum_for_all_parties_fails_the_check() {
    // Rounds 4 to 10 open relations, and rounds 12 and 14 the sums of the check.
    for round in [4, 5, 6, 7, 8, 9, 10, 12, 14] {
        let ends = ends(&|r, _, bytes| {
            if r == round {
                bytes[200] ^= 1
            }
        });
        let refused = |end: &Option<Abort>| matches!(end, Some(Abort::FalseRelation | Abort::NoBit));
        assert!(ends.iter().all(refused), "round {round}: {ends:?}");
    }
}

#[test]
fn a_list_of_coins_must_hold_the_own_point() {
    // These lists carry no tags. A list that fits and opens the coin 0 would let every false relation pass.
    for round in [11, 13, 15] {
        let ends = ends(&|r, _, bytes| {
            if r == round {
                choose_coin(bytes, 0, 1, 0)
            }
        });
        assert_eq!(ends, [Some(Abort::OwnEntryChanged); 3], "round {round}");
    }
}

#[test]
fn a_coin_chosen_for_one_party_is_refused() {
    // The last coin must miss the points 1 to k2, where the random pair of the check would lose its weight.
    let small = ends(&|r, i, bytes| {
        if r == 15 && i == 0 {
            choose_coin(bytes, 0, 2, 1)
        }
    });
    assert_eq!(small[0], Some(Abort::BadCoin));
    let other = ends(&|r, i, bytes| {
        if r == 15 && i == 0 {
            choose_coin(bytes, 0, 2, 0)
        }
    });
    assert!(matches!(other[0], Some(Abort::Complaint(_))), "the transcripts differ, so the next tags fail");
}

#[test]
fn a_change_for_one_party_ends_its_batch() {
    for (round, place) in sweep(1..20, true).into_iter().map(|(r, p)| (r, if p == 0 { 4 } else { p })) {
        let ends = ends(&|r, i, bytes| {
            let at = place.rem_euclid(bytes.len() as isize) as usize;
            bytes[at] ^= (r == round && i == 1) as u8;
        });
        assert!(ends[1].is_some(), "round {round}, place {place}");
        // Before the last two rounds, the other parties do not get their batch either.
        assert!(round > 17 || ends.iter().all(Option::is_some), "round {round}, place {place}: {ends:?}");
    }
}

#[test]
fn each_public_sum_enters_the_transcript() {
    // The image of the rounded candidates ends the reply to round 4 of a batch.
    let image = ends(&|r, i, bytes| {
        let at = bytes.len().saturating_sub(100);
        bytes[at] ^= (r == 4 && i == 0) as u8;
    });
    assert!(image.iter().all(|end| matches!(end, Some(Abort::Complaint(_)))), "{image:?}");
    // The sums that move s1 to shares mod q fill the reply to round 24 of key generation.
    let (mut world, shared) = keyed("liar", 3, 3);
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    for place in [100, -100] {
        let mut meter = flipping(6, Phase::Reshare, 4, 3, false, place).0;
        assert!(world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &new, 3).is_err());
        assert_eq!(world.nodes[3].aborted, Some(Abort::FalseTag));
    }
    assert!(world.reshare(&mut Meter::new(6), &shared, 0, &[1, 2, 3], &new, 3).is_ok());
    for place in [100, -100] {
        assert!(
            forget(&mut world, 0..3)
                .keygen_once(&mut flipping(6, Phase::Keygen, 24, 0, false, place).0, &old, 0)
                .is_err()
        );
        assert_eq!(world.nodes[0].aborted, Some(Abort::FalseTag));
    }
}

/// How party 1 ends a session of this phase, where the reply of this step to it changes.
fn first_party(phase: Phase, step: usize, change: fn(&mut [u8])) -> Option<Abort> {
    let ((mut world, shared), mut meter) = (keyed("liar", 3, 5), Meter::new(10));
    meter.tamper(move |hop, mut message| {
        if (hop.step, hop.party, hop.from_party) == (step, 0, false) {
            change(&mut message);
        }
        Some(message)
    });
    if phase == Phase::Keygen {
        drop(forget(&mut world, 0..5).keygen_once(&mut meter, &shared.committee, 0));
    } else {
        drop(world.prepare(&mut meter, &shared, 0, Task::batch(&shared, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap()));
    }
    world.nodes[0].aborted
}

#[test]
fn key_generation_and_packed_batches_test_what_opens() {
    assert_eq!([first_party(Phase::Keygen, 5, |_| {}), first_party(Phase::Offline, 11, |_| {})], [None; 2]);
    assert_eq!(
        first_party(Phase::Keygen, 5, |bytes| first_value(bytes, 0)),
        Some(Abort::NoSquare),
        "a cube of 0"
    );
    assert_eq!(first_party(Phase::Keygen, 10, |bytes| first_value(bytes, 2)), Some(Abort::NoBit));
    assert_eq!(first_party(Phase::Offline, 11, |bytes| first_value(bytes, 2)), Some(Abort::NoBit));
    // The second coin of round 12 weighs the slots and must not be 0, and the coin of round 16 must miss 1 to k2.
    let slots = first_party(Phase::Offline, 12, |bytes| choose_coin(bytes, Vector::values(D).len(), 2, 0));
    assert_eq!(
        [slots, first_party(Phase::Offline, 16, |bytes| choose_coin(bytes, 0, 2, 1))],
        [Some(Abort::BadCoin); 2]
    );
}

/// The first four rounds of an online phase at 3 of 3 under a coordinator that makes no test, where party 1 holds a
/// shifted public part of w. It gives the refusal of party 2 on the reply to round 4, if all parties get so far.
fn round_four(
    world: &mut run::World,
    desk: &moulin_majority::sign::Batch,
    number: u8,
    shift: i64,
) -> Option<Option<Abort>> {
    let (group, all) = (&desk.ch.group, [0, 1, 2]);
    let image = &mut world.nodes[0].batch.as_mut()?.attempts[number as usize].as_mut()?.image;
    image[0] = image[0] + Fq::from_i64(shift);
    let start = |node: &mut run::Node| {
        node.batch.as_mut().unwrap().sign(&desk.request(&[number], b"m", &[]), b"m").unwrap()
    };
    let (mut phases, mut sent): (Vec<_>, Vec<_>) = world.nodes[..3].iter_mut().map(start).unzip();
    let spread = Field::new(group, Route::Spread, &[], &all, &all, &[Vector::values_q(1_536)]);
    let echo = |form: &[Vector]| Field::echo(group, &[], form);
    for field in [echo(&[]), spread, echo(&[symbol_form::<Fq>(group, 1_536)]), echo(&[Vector::values(1)])] {
        let cuts = (0..3)
            .map(|i| Cut::message(std::slice::from_ref(&field), i, &sent[i]))
            .collect::<Option<Vec<_>>>()?;
        let out = reply(&[field], group, &cuts, &[], &[]);
        for i in [1, 0, 2] {
            match phases[i].round(world.nodes[i].batch.as_ref()?, &out.to(i)) {
                Ok(Step::Send(message) | Step::Done((), message)) => sent[i] = message,
                Err(abort) => return Some(Some(abort)),
            }
        }
    }
    Some(None)
}

#[test]
fn the_tags_on_the_statistic_name_the_challenge() {
    let (mut world, shared) = keyed("liar", 3, 3);
    let desk = world.prepare(&mut Meter::new(6), &shared, 0, plain(&shared, &[1, 2, 3])).ok().unwrap();
    assert_eq!(round_four(&mut world, &desk, 0, 0), Some(None));
    assert_eq!(round_four(&mut world, &desk, 1, 1 << 21), Some(Some(Abort::Complaint(1))));
}
