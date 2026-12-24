//! A signer of FROST's shape for ML-DSA-65 that never rejects, and the averaging attack that takes its key.
//!
//! The signer is a strawman, made to be broken. Each party draws its own nonce piece, the commitment opens whole, and
//! every response is shown. T - 1 curious parties subtract their pieces, average and round.
#![forbid(unsafe_code)]

pub mod attack;
pub mod noise;
pub mod run;
pub mod signer;

use mldsa::params::Set;
use mldsa::ring::{Poly, SignedPoly};

/// The parameter set.
pub const SET: Set = Set::MlDsa65;
/// The columns of the matrix.
pub const L: usize = 5;
/// The rows of the matrix.
pub const K: usize = 6;
/// The weight of a challenge.
pub const TAU: usize = 49;
/// The bound on the coefficients of the key.
pub const ETA: f64 = 4.0;

/// A vector over the integers in two parts, facing s1 and s2.
#[derive(Clone)]
pub struct Pair {
    /// The part that faces s1.
    pub one: [SignedPoly; L],
    /// The part that faces s2.
    pub two: [SignedPoly; K],
}

/// A vector of L elements of R_q.
pub type VecL = [Poly; L];
/// A vector of K elements of R_q.
pub type VecK = [Poly; K];
