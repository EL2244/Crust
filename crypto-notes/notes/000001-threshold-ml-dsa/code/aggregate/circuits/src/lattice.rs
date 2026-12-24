//! The lattice side of the inner proof (aggregate-inner-proof.md): the fields of the two halves, the key
//! table, the ring check, the arithmetic table, the link, the extractable digest and the pinned data of each
//! class. The circuits that verify an inner proof are in crate::forms::inner; the Boolean half is
//! crate::boolean.
#![allow(clippy::needless_range_loop)]
pub mod claims;
pub mod fq;
pub mod inner;
pub mod set;
#[cfg(test)]
mod tests;
