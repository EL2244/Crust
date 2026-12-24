//! Attacks on range keys, played against their crate as built and with rules dropped.
#![forbid(unsafe_code)]

use harness::stock;
use mldsa::Poly;
use mldsa::ring::norm;

/// Prints the outcome of a play. It must be the outcome on the crate as built, unless PLAY_REPORT is set.
pub fn report(play: &str, outcome: &str, built: &str) {
    println!("play: {play}: {outcome}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, built, "{play}");
    }
}

/// Whether s1 and the public key alone sign a message that nobody approved, for three stock verifiers.
pub fn forges(pk: &[u8], s1: &[Poly; 5]) -> bool {
    let forged = if s1.iter().all(|p| norm(p) < 2000) { resets::algebra::forge(pk, s1) } else { None };
    forged.inspect(|f| stock::assert_verifies(&f.pk, b"", resets::NEVER, &f.sig)).is_some()
}

/// The word for a verdict on a forgery.
pub fn verdict(forged: bool) -> &'static str {
    if forged { "forgery" } else { "no forgery" }
}
