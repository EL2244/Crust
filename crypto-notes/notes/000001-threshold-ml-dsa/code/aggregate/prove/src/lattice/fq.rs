//! The fields of the two halves on the prover's side: FIPS 204's transform on eight lanes (ntt) and, in a
//! build of the inner proof, elements of F on eight lanes (lanes). The definitions are
//! circuits::lattice::fq's, which this module re-exports.

pub use circuits::lattice::fq::*;

#[cfg(feature = "wide")]
mod lanes;
mod ntt;
#[cfg(feature = "wide")]
pub use lanes::*;
pub use ntt::*;
