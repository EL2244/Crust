//! The coordinator's own tests, with the layer off so that changes reach them: the audit, the disclosures, the order of
//! the replay and the rounds after the commit point.
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_lines::batch::{Lines, task};
use moulin_lines::packed::{self, Packed};
use moulin_lines::{coordinator, sealed};
use moulin_majority::Abort;
use moulin_majority::coordinator::Failure;
use moulin_majority::sealed::Stop;
use run::{SMALL, Small};

/// A batch among t parties, or a packed one at 3 of 5 for t = 0. Party 3 spoils round 5 if asked, and machine who changes
/// its message of this step. Step 16 is the disclosure.
fn ends(t: usize, spoil: bool, step: usize, who: usize, change: fn(&mut Vec<u8>)) -> String {
    let (least, n) = if t == 0 { (3, 5) } else { (t, t) };
    let mut world = run::majority::World::new(n, Seeds::Run(11));
    let committee = world.committee(least, 0, n);
    let shared = world.keygen(&mut Meter::new(n), &committee, 0).ok().unwrap();
    world.sealed = false;
    let (mut meter, set) = (Meter::new(n), Vec::from_iter(1..=n as u8));
    meter.tamper(move |hop, mut message| {
        match (hop.step, hop.party, hop.from_party) {
            (4, 2, true) if spoil => message[0] ^= 1,
            (at, p, true) if at == step && p == who => change(&mut message),
            _ => {}
        }
        Some(message)
    });
    let ran = if t == 0 {
        let task = packed::task(&shared, &set, &SMALL, 2, 3).unwrap();
        run::prepare_on::<Packed<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0)
    } else {
        run::prepare::<Lines<Small>>(&mut world, &mut meter, &shared, &SMALL, &set, 0)
    };
    let Err(found) = ran else { return "passed".into() };
    let rounds = meter.of(Phase::Offline).rounds;
    format!(
        "{:?} {:?} {:?} {} {rounds}",
        found.cheaters,
        found.disputes,
        found.silent,
        found.misfit.is_some()
    )
}

#[test]
fn disclosures_are_held_against_their_commitments() {
    assert_eq!(ends(3, true, 16, 1, |_| {}), "[3] [] [] false 17");
    assert_eq!(ends(3, true, 16, 1, |s| s[0] ^= 1), "[2] [] [] false 17");
    assert_eq!(ends(3, true, 16, 1, |s| s[5 * 64] ^= 1), "[2] [(1, 2)] [] false 17");
    assert_eq!(ends(3, true, 16, 1, |s| s.truncate(100)), "[2] [] [] false 17");
    // The audit opens one seed of five, so one of these two commitments waits for the disclosure.
    assert!(ends(3, true, 0, 1, |m| m[64] ^= 1).starts_with("[2] [] []"));
    assert!(ends(3, true, 0, 1, |m| m[64 + 192] ^= 1).starts_with("[2] [] []"));
}

#[test]
fn the_replay_names_those_of_the_first_round_that_differs() {
    assert_eq!(ends(5, true, 6, 1, |m| m[0] ^= 1), "[3] [] [] false 17");
    // Another bit than party 3 turns, so that the two changes cannot cancel in the sum.
    assert_eq!(ends(5, true, 4, 1, |m| m[0] ^= 2), "[2, 3] [] [] false 17");
    assert_eq!(ends(5, true, 3, 3, |m| m[0] ^= 1), "[4] [] [] false 17");
}

#[test]
fn the_audit_sees_false_roundings_and_false_seeds() {
    let roundings = |m: &mut Vec<u8>| {
        let start = m.len() - 5 * 8_096;
        (0..5).for_each(|c| m[start + 8_096 * c + 1] ^= 4);
    };
    assert_eq!(ends(3, false, 2, 1, roundings), "[2] [] [] false 5");
    assert_eq!(ends(3, false, 0, 1, |m| (0..5).for_each(|c| m[64 + 192 * c] ^= 1)), "[2] [] [] false 4");
    assert_eq!(ends(3, false, 99, 1, |_| {}), "passed");
}

#[test]
fn points_after_the_commit_point_must_fit() {
    assert_eq!(ends(3, false, 17, 1, |m| m[0] ^= 1), "[] [] [] true 18");
    assert_eq!(ends(3, false, 18, 1, |m| m[0] ^= 1), "[2] [] [] false 19");
}

#[test]
fn a_false_bit_ends_a_packed_batch_in_round_11() {
    assert_eq!(ends(0, false, 10, 1, |m| m[0] ^= 16), "[2] [] [] false 12");
}

#[test]
fn coordinators_end_with_their_session() {
    let mut world = run::majority::World::new(3, Seeds::Run(11));
    let committee = world.committee(3, 0, 3);
    let shared = world.keygen(&mut Meter::new(3), &committee, 0).ok().unwrap();
    let task = task(&shared, &[1, 2, 3], &SMALL).unwrap();
    let mut inner =
        coordinator::Preparing::<Lines<Small>>::start(&shared, task.clone(), &SMALL, [[0; 64]; 2]).0;
    assert!(matches!(inner.round(&[None, None, None]), Err(Failure::Found(_))));
    assert!(matches!(inner.round(&[None, None, None]), Err(Failure::Abort(Abort::OutOfTurn))));
    let mut outer = sealed::Preparing::<Lines<Small>>::start(&shared, task, &SMALL, [[0; 64]; 2], true).0;
    assert!(matches!(outer.round(&[None, None, None]), Err(Stop::Failed(Failure::Found(_)))));
    assert!(matches!(outer.round(&[None, None, None]), Err(Stop::Failed(Failure::Abort(Abort::OutOfTurn)))));
}
