//! Key generation's erasure in setting A: five holders that help, of whom three sign, so that each dealer of a batch
//! sends one helper its points under pads.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]
#[path = "support/keygen_erasure.rs"]
mod keygen_erasure;
#[path = "support/search.rs"]
mod search;

use gyre_helped::keygen::Committee;

const M: usize = 5;
const PARTIES: usize = 5;

fn committee() -> Committee {
    Committee::setting_a(PARTIES, 3, 1, 1).unwrap()
}

#[test]
fn a_holder_that_helps_leaves_no_secret_of_the_run_in_memory() {
    keygen_erasure::run_search();
}
