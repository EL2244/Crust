//! The signing layer that all forms of Moulin share: fields, hashes, ML-DSA-65's arithmetic, the distributions of the
//! nonce, the exponential noise and the mask, the scalar rejection test, the lift from mod P to mod q, the choice of
//! offset and challenge, Gaussian dithers and Shamir sharing. The crate holds no protocol. Each form of Moulin runs
//! its own preprocessing and rounds on these parts.
#![forbid(unsafe_code)]
// The translation to Lean reads index loops and plain branches, and has no model of what these lints suggest.
#![allow(
    clippy::collapsible_if,
    clippy::let_and_return,
    clippy::manual_div_ceil,
    clippy::manual_checked_ops,
    clippy::manual_is_multiple_of,
    clippy::manual_slice_fill,
    clippy::should_implement_trait,
    clippy::type_complexity
)]

#[macro_use]
mod macros;

#[cfg(any(test, feature = "testing"))]
pub mod clear;
pub mod dist;
pub mod field;
pub mod fips;
pub mod gauss;
pub mod hadamard;
pub mod hash;
pub mod labels;
pub mod lift;
pub mod ntt;
pub mod pack;
pub mod params;
pub mod pick;
pub mod secret;
pub mod shamir;
pub mod statistic;

#[cfg(not(lean))]
#[doc(hidden)]
pub use ct;
