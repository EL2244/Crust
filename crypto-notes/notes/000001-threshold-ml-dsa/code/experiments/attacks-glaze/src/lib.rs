//! Attacks on Glaze, played against its crates.
//!
//! A crate takes its randomness as an argument and draws nothing else. So a new process on the stored key, the old
//! bytes and the recorded requests is a copy of a process, and one on the old bytes and other requests is a source
//! that repeats.
#![forbid(unsafe_code)]

pub mod centred;
pub mod copies;
pub mod copies_lattice;
pub mod copies_proofs;
#[cfg(feature = "groups")]
pub mod groups;
#[cfg(feature = "joined")]
pub mod joined;
pub mod lasting;
pub mod loads;
pub mod loads_many;
pub mod plain;
pub mod roots;
#[cfg(feature = "engine")]
pub mod sources;
pub mod sources_known;
pub mod sources_uses;
pub mod test_off;
pub mod test_off_provers;

/// The dealers, the coordinator and the honest runs of the tests of glaze.
#[allow(dead_code, missing_docs)]
#[path = "../../../glaze/core/tests/common/mod.rs"]
pub mod honest;

#[cfg(feature = "keygen")]
pub mod keygen;

pub use resets::algebra;
pub use resets::{Forgery, NEVER};

/// Whether s1 signs a message that nobody approved, for the stock verifiers.
pub fn forges(pk: &[u8], s1: &[[i64; 256]]) -> bool {
    let s1: [mldsa::Poly; 5] = std::array::from_fn(|j| s1[j].map(mldsa::ring::reduce_signed));
    algebra::forge(pk, &s1).is_some_and(|f| harness::stock::verifies(&f.pk, b"", NEVER, &f.sig))
}

/// Prints the outcome of a play. It must be the expected one, unless tools/variants.py asks for the outcome alone.
pub fn report(play: &str, outcome: &str, expected: &str) {
    println!("play: {play}: {outcome}");
    assert!(std::env::var_os("PLAY_REPORT").is_some() || outcome == expected, "{play}: expected {expected}");
}
