//! Simplex with finality on one certificate scheme and a second scheme beside it.
//!
//! - [`Pair`] is the product of two certificate schemes: a vote holds one signature of each, a
//!   certificate holds one certificate of each, and both must pass.
//! - [`Half`] names the schemes that can be a half.
//! - [`evidence`] judges double votes on the signatures of the list scheme.

pub mod evidence;
mod half;
pub mod pair;
mod rules;
#[cfg(test)]
#[path = "../tests/twin/mod.rs"]
mod twin;

pub use half::Half;
pub use pair::Pair;
