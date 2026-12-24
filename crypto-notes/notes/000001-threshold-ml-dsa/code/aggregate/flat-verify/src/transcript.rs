//! The verifier's side of the transcript: it reads the proof's words in order and draws the coins.
//! Each round is a SHA-512 call keyed by `st`, as in aggregate-proof-system.md, section 3.
//! Under feature gf128 the whole forms at category 1 draw from E_2 and take nonces (moraine-flat.md, section 7).
//! Otherwise the forms draw over their field `E` and grind with GRIND (moraine-flat.md, section 2).

// The whole forms at category 1: coins in E_2, with nonces from the block of the proof.
#[cfg(feature = "gf128")]
mod subfield;
#[cfg(feature = "gf128")]
pub use subfield::*;
// Category 3 and the registered form: coins in `E`, with GRIND before its draws.
#[cfg(not(feature = "gf128"))]
mod whole;
#[cfg(not(feature = "gf128"))]
pub use whole::*;
