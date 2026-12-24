//! The open form: whole runs, and runs in which a message of party 2, or to it, is altered.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime::Suite;

/// At 2 of 3: the live attempts, all nonces, and the bytes of one part of the padded commitments.
const LIVE: usize = 11;
const NONCES: usize = 15;
const PART: usize = 192 * 11;

#[test]
fn the_open_form_signs_at_two_of_three_and_three_of_five() {
    for (t, n) in [(2, 3), (3, 5)] {
        common::run(&mut Meter::new(n), Suite::Open65, t, n, 2, Seeds::Fixed("open")).unwrap();
    }
}

/// The steps of a session, as the meter numbers them.
#[derive(Clone, Copy)]
enum Step {
    Commit,
    Reveal,
    Sign,
}

/// A run at 2 of 3 in which each message of this step from party 2 (behind its frame), or to it, is changed.
fn altered(step: Step, from_party: bool, change: impl Fn(&mut Vec<u8>) + 'static) -> Result<(), String> {
    let place = match step {
        Step::Commit => (Phase::Offline, 0),
        Step::Reveal => (Phase::Online, 0),
        Step::Sign => (Phase::Online, 1),
    };
    let mut meter = Meter::new(3);
    meter.tamper(move |hop, mut message| {
        // An Offer, with its request of 32 bytes and its reply of 128, passes.
        if (hop.phase, hop.step, hop.party, hop.from_party) == (place.0, place.1, 1, from_party)
            && message.len() > if from_party { 128 } else { 32 }
        {
            let mut rest = message.split_off(if from_party { 64 } else { 0 });
            change(&mut rest);
            message.extend(rest);
        }
        Some(message)
    });
    common::run(&mut meter, Suite::Open65, 2, 3, 1, Seeds::Fixed("altered open")).map(|_| ())
}
fn convicted() -> Result<(), String> {
    Err("Party(2)".into())
}
fn refused(why: &str) -> Result<(), String> {
    Err(format!("Aborted({why}) at party 2"))
}
/// The place in a Sign value of the bytes of the first attempt with this outcome.
fn first(value: &[u8], outcome: u8) -> usize {
    let code = |m: usize| value[m / 4] >> (2 * (m % 4)) & 3;
    let m = (0..LIVE).find(|&m| code(m) == outcome).expect("an attempt with this outcome");
    3 + (0..m).map(|a| [0, 3200, 48, 0][code(a) as usize]).sum::<usize>()
}

#[test]
fn messages_that_pass_unchanged_convict_nobody() {
    for step in [Step::Commit, Step::Reveal, Step::Sign] {
        assert_eq!((altered(step, true, |_| ()), altered(step, false, |_| ())), (Ok(()), Ok(())));
    }
    let seen = |m: &mut Vec<u8>| assert!(first(m, 1) + 3200 <= m.len() && first(m, 2) + 48 <= m.len());
    assert_eq!(altered(Step::Sign, true, seen), Ok(()));
}

#[test]
fn a_wrong_commitment_convicts() {
    assert_eq!(altered(Step::Commit, true, |m| m[64 + PART * NONCES + 5] ^= 1), convicted(), "the list");
    assert_eq!(
        altered(Step::Commit, true, |m| m[0] ^= 1),
        Err("Aborted(Coordinator) at party 2".into()),
        "cm"
    );
    assert_eq!(altered(Step::Commit, true, |m| m.push(0)), convicted(), "the length");
    // Commitments that the seeds do not give are caught by the audits.
    let shift = |m: &mut Vec<u8>| (0..NONCES).for_each(|j| m[64 + PART * j] ^= 1);
    assert_eq!(altered(Step::Commit, true, shift), convicted(), "the commitments");
}

#[test]
fn a_wrong_seed_or_signature_convicts() {
    for at in [0, 48, 48 * 2, 48 * 3, 48 * 5 - 1, 48 * 5 + 100] {
        assert_eq!(altered(Step::Reveal, true, move |m| m[at] ^= 1), convicted(), "byte {at}");
    }
    assert_eq!(altered(Step::Reveal, true, |m| m.truncate(48 * 5)), convicted());
}

#[test]
fn a_wrong_response_or_excuse_convicts() {
    let flip = |outcome: u8| {
        move |m: &mut Vec<u8>| {
            let at = first(m, outcome);
            m[at] ^= 1;
        }
    };
    assert_eq!(altered(Step::Sign, true, flip(1)), convicted(), "a response");
    assert_eq!(altered(Step::Sign, true, flip(2)), convicted(), "an excuse");
    assert_eq!(altered(Step::Sign, true, |m| m[2] |= 0x40), convicted(), "a spare bit");
    assert_eq!(altered(Step::Sign, true, |m| m.push(0)), convicted(), "the length");
}

#[test]
fn a_signer_refuses_a_wrong_request() {
    assert_eq!(altered(Step::Commit, false, |m| m[0] ^= 1), refused("Refused"), "the handle");
    assert_eq!(altered(Step::Commit, false, |m| m[96] = 5), refused("Malformed"), "a set without the party");
    assert_eq!(altered(Step::Commit, false, |m| m[96] = 7), refused("Malformed"), "a set of three");
    assert_eq!(altered(Step::Reveal, false, |m| m[0] ^= 1), refused("Refused"), "the handle");
    assert_eq!(altered(Step::Reveal, false, |m| m[96 + 64] ^= 1), refused("Coordinator"), "the own cm");
    assert_eq!(altered(Step::Reveal, false, |m| m.truncate(300)), refused("Malformed"));
    assert_eq!(altered(Step::Sign, false, |m| m[0] ^= 1), refused("Refused"), "the handle");
    assert_eq!(altered(Step::Sign, false, |m| m[64] ^= 1), refused("Coordinator"), "the other's seed");
    assert_eq!(altered(Step::Sign, false, |m| m[64 + 48] ^= 1), refused("Coordinator"), "the own seed");
    assert_eq!(
        altered(Step::Sign, false, |m| m[64 + 96 + 9] ^= 1),
        refused("Coordinator"),
        "the other's signature"
    );
    assert_eq!(altered(Step::Sign, false, |m| m.push(0)), refused("Malformed"));
}
