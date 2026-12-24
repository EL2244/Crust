//! Erasure in a batch, the hand-off and signing at 2 of 5 on two lanes, where a batch takes five more rounds.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]
mod common;
#[path = "support/search.rs"]
mod search;
#[path = "support/signing_erasure.rs"]
mod signing_erasure;

const PARTIES: usize = 5;
const LANES: usize = 2;

#[test]
fn two_lanes_leave_no_secret_behind() {
    signing_erasure::run_search();
}
