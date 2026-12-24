//! Whole runs from key generation to signatures that stock verifiers accept, and runs in which a message is altered.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime::Suite;

#[test]
fn stock_pieces_sign_in_each_form_and_set() {
    let cells =
        [(Suite::Masked65, 2, 3), (Suite::Flags65, 3, 5), (Suite::Masked87, 2, 3), (Suite::Flags87, 2, 2)];
    for (suite, t, n) in cells {
        common::run(&mut Meter::new(n), suite, t, n, 1, Seeds::Fixed("stock")).unwrap();
    }
}

#[test]
fn keys_from_seeds_need_more_parties_than_signers() {
    assert!(
        rime::Row::find(Suite::Seeded65, 3, 3).is_none() && rime::Row::find(Suite::Seeded65, 3, 4).is_some()
    );
}

#[test]
fn the_masked_form_signs_at_two_of_three_and_three_of_five() {
    for (t, n) in [(2, 3), (3, 5)] {
        let pk = common::run(&mut Meter::new(n), Suite::Gaussian65, t, n, 2, Seeds::Fixed("masked")).unwrap();
        assert_eq!(pk.len(), 1952);
    }
}

#[test]
fn the_format_of_ml_dsa_87_signs() {
    let pk = common::run(&mut Meter::new(3), Suite::Gaussian87, 2, 3, 1, Seeds::Fixed("87")).unwrap();
    assert_eq!(pk.len(), 2592);
}

#[test]
fn accept_bits_first_with_estimates_sign() {
    common::run(&mut Meter::new(5), Suite::Estimates65, 3, 5, 2, Seeds::Fixed("estimates")).unwrap();
}

#[test]
fn fixed_seeds_give_one_transcript() {
    let digest = || {
        let mut meter = Meter::new(3).with_transcript();
        common::run(&mut meter, Suite::Gaussian65, 2, 3, 1, Seeds::Fixed("replay")).unwrap();
        meter.transcript()
    };
    assert_eq!(digest(), digest());
}

/// A run that flips one bit in each nonempty message of the given phase and step, to or from party 2.
fn altered(phase: Phase, step: usize, from_party: bool, at: usize) -> Result<Vec<u8>, String> {
    let mut meter = Meter::new(3);
    meter.tamper(move |hop, mut message| {
        if hop.phase == phase
            && hop.step == step
            && hop.party == 1
            && hop.from_party == from_party
            && !message.is_empty()
        {
            let at = at.min(message.len() - 1);
            message[at] ^= 1;
        }
        Some(message)
    });
    common::run(&mut meter, Suite::Gaussian65, 2, 3, 1, Seeds::Fixed("altered"))
}

#[test]
fn an_altered_message_of_key_generation_ends_the_run() {
    // The control: the same run with a flip of nothing signs.
    assert!(altered(Phase::Keygen, 99, false, 0).is_ok());
    // A reply that changes the party's own entry.
    let own = 32 + 64 + 64 * 2 + 40;
    assert_eq!(altered(Phase::Keygen, 1, false, own).unwrap_err(), "Coordinator");
    // A first message altered on its way: its sender sees its own entry changed.
    assert_eq!(altered(Phase::Keygen, 0, true, 32 + 64 + 8).unwrap_err(), "Coordinator");
    // A signature of round 2 that is altered on its way, or the coin under it: the coordinator names nobody.
    assert_eq!(altered(Phase::Keygen, 1, true, 1568 + 32 + 100).unwrap_err(), "Nobody");
    assert_eq!(altered(Phase::Keygen, 1, true, 1568 + 5).unwrap_err(), "Nobody");
}

#[test]
fn an_altered_seed_of_a_pad_names_its_party() {
    assert!(altered(Phase::Online, 99, true, 0).is_ok());
    assert_eq!(altered(Phase::Online, 0, true, 3).unwrap_err(), "Party(2)");
}

#[test]
fn a_request_for_another_state_is_refused() {
    // The first round offline asks for handles, with an empty message, and each session's first round for commitments.
    assert_eq!(altered(Phase::Offline, 0, false, 0).unwrap_err(), "Refused");
}
