//! Erasure in a batch, the hand-off and signing at 2 of 3 on one lane.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]
mod common;
#[path = "support/search.rs"]
mod search;
#[path = "support/signing_erasure.rs"]
mod signing_erasure;

const PARTIES: usize = 3;
const LANES: usize = 1;

#[test]
fn a_helper_sender_and_signer_leaves_no_secret_behind() {
    signing_erasure::run_search();
}
