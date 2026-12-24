//! The steps of FIPS 204 for ML-DSA-65 that read public data alone: SHAKE, pkDecode, ExpandA, the NTT and,
//! in one build, SampleInBall. moraine-flat.md, section 3, bounds ExpandA at 1,024 draws for one entry.
//! Section 5, step 4, uses A-hat, the transform of 2^13 t1 and the points zeta^(2 brv8(i) + 1).
//! The plain forms call the crate mldsa. The feature `vector` gives the same values, eight streams at a time.
use crate::fq::powq;

#[cfg(not(any(feature = "gf192", feature = "gf128")))]
pub mod ball;
#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(feature = "vector")]
mod quick;

#[cfg(not(feature = "vector"))]
pub use plain::{expand_key, expand_matrix, key_hashes};
#[cfg(feature = "vector")]
pub use quick::{Shake, Shake256, expand_key, expand_matrix, key_hashes, ntt_each};
/// NTT (FIPS 204, Algorithm 41), in place.
pub use standard::ring::ntt;

/// Coefficients of a polynomial.
pub const N: usize = 256;
/// Rows of A, and polynomials of t1 and w1.
pub const K: usize = 6;
/// Columns of A, and polynomials of z.
pub const L: usize = 5;
/// Bytes of a public key.
pub const KEY_BYTES: usize = aggregate_hash::frame::KEY_BYTES;
/// Bytes of w1Encode(w1).
pub const W1_BYTES: usize = 768;
/// Bytes of the challenge hash c~.
pub const CHALLENGE_BYTES: usize = 48;
/// Nonzero coefficients of the challenge c.
pub const TAU: usize = 49;
/// A polynomial with coefficients in `[0, q)`, in either domain.
pub type Poly = [u32; N];

/// The most draws of 3 bytes that RejNTTPoly may use for one entry, as moraine-flat.md, section 3, fixes.
/// FIPS 204, appendix C, allows any bound from 298 on. An entry needs more with a chance far below 2^-256.
pub const DRAWS: usize = 1024;

/// The point at which entry i of the transform evaluates a polynomial: zeta^(2 brv8(i) + 1).
pub const fn ntt_point(i: usize) -> u32 {
    powq(1753, 2 * (i as u8).reverse_bits() as u64 + 1)
}
