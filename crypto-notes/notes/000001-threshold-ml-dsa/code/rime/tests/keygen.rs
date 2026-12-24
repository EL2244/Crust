//! Key generation and recovery refuse altered messages and data, each beside a twin that passes, and a run whose share
//! fails the key check ends with no key and runs again.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime::{Abort, Signer, Suite};

/// Key generation at 2 of 3 in which one byte of one message to or from party 3 is flipped: the byte at place at, counted
/// from the end where from_end holds, of the message at the given step of key generation.
fn altered(step: usize, from_party: bool, at: usize, from_end: bool) -> Result<(), String> {
    let mut meter = Meter::new(3);
    meter.tamper(move |hop, mut message| {
        if hop.phase == Phase::Keygen && hop.step == step && hop.party == 2 && hop.from_party == from_party {
            let place = if from_end { message.len() - 1 - at } else { at };
            message[place] ^= 1;
        }
        Some(message)
    });
    common::keygen(&mut meter, Suite::Masked65, false, 2, 3, Seeds::Fixed("altered keygen")).map(|_| ())
}

#[test]
fn an_altered_private_message_names_nobody() {
    assert_eq!(altered(99, false, 0, false), Ok(()));
    // The reply of round 3 to party 3 ends with the private messages of parties 1 and 2: a byte of party 2's seeds,
    // then a byte of party 1's ciphertext, fails the tag that each listed.
    assert_eq!(altered(3, false, 0, true), Err("Nobody".to_string()));
    let from_two = 1568 + 32;
    assert_eq!(altered(3, false, from_two + 1568 + 32 - 10, true), Err("Nobody".to_string()));
}

#[test]
fn an_altered_opening_of_the_images_names_nobody() {
    // The reply of round 4 to party 3 begins with party 1's opening of its images.
    assert_eq!(altered(4, false, 5, false), Err("Nobody".to_string()));
}

/// Recovery data, with a byte at a place counted from the end flipped where at is given.
fn data(at: Option<usize>) -> (Vec<u8>, [u8; 32], Vec<u8>) {
    let seeds = Seeds::Fixed("altered data");
    let (mut data, parties) =
        common::keygen(&mut Meter::new(3), Suite::Masked65, false, 2, 3, seeds).unwrap();
    if let Some(at) = at {
        let place = data.len() - 1 - at;
        data[place] ^= 1;
    }
    (data, parties[0].seed, parties[0].description.clone())
}

#[test]
fn altered_recovery_data_recover_nothing() {
    let (good, seed, d) = data(None);
    assert!(Signer::recover(&seed, &d, &good).is_ok());
    // The data end with three certifications of a box and a signature each: each signature, the boxes of parties 3 and
    // 2, and an image of the public data, which changes the name of the key that every certification signs.
    let (cert, each) = (4627, 4627 + 32 * 5 + 64);
    for at in [10, cert + 10, each + 10, each + cert + 10, 2 * each + 10, 3 * each + 10] {
        let (bad, seed, _) = data(Some(at));
        assert_eq!(Signer::recover(&seed, &d, &bad).err(), Some(Abort::Nobody), "byte {at} from the end");
    }
    assert_eq!(Signer::recover(&[99; 32], &d, &good).err(), Some(Abort::Nobody));
}

#[test]
fn a_share_that_fails_the_key_check_ends_the_run_which_runs_again() {
    // At 3 of 3 a stock piece is a whole share. Under this label the first run's share fails the key check, so the run
    // ends with no key, and a second run gives one: five rounds more than the twin, whose sixth holds the acknowledgements.
    let rounds = |label| {
        let mut meter = Meter::new(3);
        common::keygen(&mut meter, Suite::Masked65, false, 3, 3, Seeds::Fixed(label)).unwrap();
        meter.of(Phase::Keygen).rounds
    };
    assert_eq!([rounds("keycheck 21"), rounds("keycheck 0")], [11, 6]);
}

#[test]
fn the_shared_runs_count_deliveries_acknowledgements_and_waits() {
    let (mut meter, seeds) = (Meter::new(3), Seeds::Fixed("counts"));
    let options = rime::Options { bound: false, wanted: false, attempts: 3 };
    let (data, mut parties) = common::keygen_with(&mut meter, Suite::Masked65, options, 2, 3, seeds).unwrap();
    // The last party receives 36,409 bytes in the five rounds of the run.
    assert_eq!(meter.of(Phase::Keygen).received[2] as usize, 36_409 + data.len() + 3 * 4627);
    common::sign(&mut meter, &data, &mut parties, &[0, 1], 8, seeds).unwrap();
    let rows = harness::bench::rows("rime", &harness::Setting::new(2, 3, 1), std::slice::from_ref(&meter));
    let store = rows.iter().find(|r| r.what == "store").unwrap().value;
    assert_eq!(store as usize, 32 + 15 + data.len() + 3 * 4627);
    // The first Offer and one Commit for each message run ahead. Sessions of three attempts fail often.
    let (offline, online) = (meter.of(Phase::Offline), meter.of(Phase::Online));
    let repeats = (online.begun - 8) / 2;
    assert!(repeats > 0 && offline.rounds == 9 && online.rounds == 2 * (8 + repeats) + repeats);
}

#[test]
fn each_driver_counts_the_commit_of_a_repeat_as_online() {
    let plain = rime::Options { bound: false, wanted: false, attempts: 0 };
    let (count, seeds) = (40, Seeds::Run(0));
    let with =
        |m: &mut Meter, options, t, n| common::keygen_with(m, Suite::Masked65, options, t, n, seeds).unwrap();
    for driver in ["once", "shaped", "open", "clear", "pair", "first"] {
        let m = &mut Meter::new(if driver == "first" { 5 } else { 3 });
        let done = match driver {
            "once" => common::run_made(m, Suite::Stamped87, false, 2, 3, count, Seeds::Run(21)).map(drop),
            "shaped" => common::run_made(m, Suite::ShapedFlags65, true, 2, 3, count, seeds).map(drop),
            "open" => common::run_made(m, Suite::Open65, false, 2, 3, count, Seeds::Run(4)).map(drop),
            "clear" => common::run_clear(m, Suite::Clear65, 2, 3, 1, count, seeds).map(drop),
            "pair" => {
                let (data, parties) = with(m, rime::Options { attempts: 4, ..plain }, 2, 3);
                common::sign_pair(m, &data, &parties, [0, 1], count, seeds).map(drop)
            }
            _ => {
                let (data, parties) = with(m, rime::Options { attempts: 28, wanted: true, ..plain }, 3, 5);
                common::first::sign(m, &data, &parties, &[0, 1, 2], count, seeds).map(drop)
            }
        };
        done.unwrap();
        // The first Offer and one Commit for each message run ahead, and a repeat begins the online phase again.
        let begun = (m.of(Phase::Offline).begun, m.of(Phase::Online).begun);
        assert!(begun.0 == count + 1 && begun.1 > count, "{driver}: {begun:?}");
    }
}

#[test]
fn parties_that_sign_in_turn_share_the_places_of_signers() {
    let turned = (0..8).find_map(|r| {
        let mut m = Meter::new(3);
        common::run_clear(&mut m, Suite::Clear65, 2, 3, 1, 40, Seeds::Run(r)).unwrap();
        m.of(Phase::Online).busy.iter().all(|&calls| calls > 0).then_some(m)
    });
    let m = turned.expect("a run in which a suspect makes way");
    let all: f64 = m.of(Phase::Online).cpu.iter().sum();
    assert!((2.0 * common::place_time(&m, &[Phase::Online], 2) - all).abs() < 1e-9 && all > 0.0);
}
