//! What the plays against packed and helped Moulin share: the report of an outcome, the judge of a found key, and
//! linear algebra over both primes.
#![forbid(unsafe_code)]

pub mod linear;

use harness::stock;
use mldsa::ring::from_signed;
use moulin_core::field::{Fq, Scalar};
use moulin_core::fips::PublicKey;
use moulin_core::shamir::Fit;
use moulin_majority::committee::{Share, Shared};
use resets::NEVER;
use resets::algebra::forge;

/// Prints the outcome of a play. Under tools/variants.py that is all, and else it must be the outcome under all rules.
#[track_caller]
pub fn report(outcome: &str, under_all_rules: &str) {
    println!("play: {outcome}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, under_all_rules);
    }
}

/// The centred value.
pub fn centred<F: Scalar>(x: F) -> i64 {
    let (x, m) = (x.value() as i64, F::MODULUS as i64);
    if x > m / 2 { x - m } else { x }
}

/// The judge of a found s1: whether it signs a message that nobody approved, for all stock verifiers.
pub fn forges<F: Scalar>(on: &Shared, s1: &[F]) -> bool {
    forges_under(&on.key, s1)
}

/// The same under a bare public key.
pub fn forges_under<F: Scalar>(key: &PublicKey, s1: &[F]) -> bool {
    let s1 = Vec::from_iter(s1[..1_280].iter().map(|&x| centred(x)));
    if s1.iter().any(|x| x.abs() > 4) {
        return false;
    }
    let s1 = std::array::from_fn(|k| std::array::from_fn(|i| from_signed(s1[256 * k + i] as i32)));
    forge(key.bytes(), &s1).is_some_and(|f| stock::verifies(key.bytes(), b"", NEVER, &f.sig))
}

/// The values at 0 of the polynomials of least degree through these rows of points.
pub fn at_zero<F: Scalar>(points: &[u8], rows: &[&[F]]) -> Vec<F> {
    Fit::at_zero(points, points.len() - 1).open(&rows.concat()).expect("as many points as coefficients")
}

/// For judges alone: the true s1, from the first f + 1 of these shares.
pub fn true_s1(shares: &[&Share]) -> Vec<Fq> {
    let shares = &shares[..shares[0].public.committee.f() + 1];
    let rows = Vec::from_iter(shares.iter().map(|s| &s.mod_q[..1_280]));
    at_zero(&Vec::from_iter(shares.iter().map(|s| s.index)), &rows)
}
