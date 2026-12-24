//! The prover's side of the ring check (aggregate-inner-proof.md, section 5): a key's rows, the kernels on
//! eight lanes, and the prover of the ring check's rounds. The items of circuits::lattice::inner::ring_check
//! are re-exported here.

pub use circuits::lattice::inner::ring_check::*;

#[cfg(feature = "wide")]
use crate::lattice::fq::DF;
use crate::lattice::set::K;
use crate::lattice::set::L;

mod key;
pub use key::*;
#[cfg(feature = "wide")]
pub(super) mod lanes;
#[cfg(feature = "wide")]
mod prove;
#[cfg(feature = "wide")]
pub use prove::*;

/// The integer vectors of the link rows.
#[cfg(feature = "wide")]
#[derive(Clone, Default)]
pub struct LinkInts {
    /// LS, with t[64 m + l] = LS[m][l].
    pub t: Vec<[u64; DF]>,
    /// LK, with tk[DF l + v] = LK[l][v].
    pub(crate) tk: Vec<[u64; DF]>,
    /// The rows of class LA by index, in a class that has them.
    pub(crate) ta: Vec<[u64; DF]>,
}
/// A signer's values in coefficient form.
#[derive(Clone)]
pub struct SlotValues {
    /// z.
    pub z: [[i32; 256]; L],
    /// c, with coefficients -1, 0 and 1.
    pub c: [i32; 256],
    /// w = A z - c t1 2^13, reduced modulo q.
    pub w: [Poly; K],
    /// The nibbles of tr, the key's row 36. Where the layout holds mu, the builder puts those of mu here.
    pub tr: Poly,
}
