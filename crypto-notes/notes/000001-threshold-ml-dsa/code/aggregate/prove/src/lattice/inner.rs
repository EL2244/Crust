//! The prover of the inner proof (aggregate-inner-proof.md), beside the definitions of
//! circuits::lattice::inner, which this module re-exports: the witness of O1 (witness), the ring check
//! (ring_check, section 5), the spare slots of the extractable digest (digest), the key table and its
//! openings (key_table, section 3), the arithmetic table (recorder and arithmetic, section 6), the link
//! (link, section 7), and the class with its prover's steps in order (system).

// A build without the feature wide uses only some of the re-exported items.
#[allow(unused_imports)]
pub use circuits::lattice::inner::*;

pub mod witness;

#[cfg(feature = "wide")]
pub mod digest;

#[cfg(feature = "wide")]
pub mod key_table;

#[cfg(feature = "wide")]
pub mod link;

#[cfg(feature = "wide")]
pub mod system;

#[cfg(feature = "wide")]
pub mod arithmetic;

#[cfg(feature = "wide")]
pub mod recorder;

pub mod ring_check;
#[cfg(all(test, feature = "wide"))]
mod tests;
