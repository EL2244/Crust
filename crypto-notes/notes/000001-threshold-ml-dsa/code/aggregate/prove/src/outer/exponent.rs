//! The prover's side of the arithmetic table; its constants and shared data are in the circuits crate, whose
//! items are re-exported here.
pub use circuits::outer::exponent::*;

/// The prover of the level of the cells.
pub mod cell;
