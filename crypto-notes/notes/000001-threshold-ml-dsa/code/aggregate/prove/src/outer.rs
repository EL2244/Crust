//! The provers of the outer proof system. A module with a namesake in the crate of circuits re-exports its
//! items, except kernels, which hides the module of that name.
pub use circuits::outer::*;

/// A bound on logarithms of sizes, so that no size in bytes wraps.
#[cfg(any(all(feature = "wide", not(feature = "small")), feature = "gf128"))]
pub(crate) const MAX_LOG: usize = usize::BITS as usize - 24;

pub mod keccak8;
pub mod transcript;

#[cfg(any(feature = "wide", feature = "small"))]
pub mod bit_claim;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod bit_linear;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod context;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod keccak_layers;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod kernels;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod linear_check;
#[cfg(any(all(feature = "wide", not(feature = "small")), feature = "gf128"))]
pub mod merkle;
#[cfg(any(all(feature = "wide", not(feature = "small")), feature = "gf128"))]
pub mod ntt;
#[cfg(any(all(feature = "wide", not(feature = "small")), feature = "gf128"))]
pub mod opening;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod rows;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod trace;

#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod exponent;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod exponent_sums;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod fold;
#[cfg(all(test, feature = "wide", not(feature = "small")))]
mod gadgets;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod most_words;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod plain_lists;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod prove_outer;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod switch_level3;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod system;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod table_eval;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod table_fold;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod table_weight;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod terms;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod tower;

#[cfg(feature = "gf128")]
pub mod open_outer;
#[cfg(feature = "gf128")]
pub mod weight_outer;
