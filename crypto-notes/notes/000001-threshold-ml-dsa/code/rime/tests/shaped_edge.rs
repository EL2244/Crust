//! The key check of shaped nonces on two shares next to its bound.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{Options, Suite};

// A search found the runs, and a change of the hashes needs a new search. The verdicts turn if the factor 1,023 of the
// order moves by one, up for the first run and down for the second.
#[test]
fn the_key_check_refuses_a_share_just_outside_and_passes_one_just_inside() {
    let options = Options { bound: true, wanted: false, attempts: 0 };
    let refusal = |run| {
        common::keygen_run(&mut Meter::new(2), Suite::Shaped65, options, 2, 2, Seeds::Run(run), 0).err()
    };
    assert_eq!([refusal(301_441), refusal(1_501_649)], [Some("KeyCheck".to_string()), None]);
}
