//! Key generation's erasure in setting B: three helpers, and three holders of whom two sign, so that helper 0 sends one
//! holder its mask.
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]
#[path = "support/keygen_erasure.rs"]
mod keygen_erasure;
#[path = "support/search.rs"]
mod search;

use gyre_helped::keygen::Committee;

const M: usize = 3;
const PARTIES: usize = 6;

fn committee() -> Committee {
    Committee::setting_b(PARTIES - M, 2, M, 1, 1, 1).unwrap()
}

#[test]
fn a_helper_leaves_no_secret_of_the_run_in_memory() {
    keygen_erasure::run_search();
}
