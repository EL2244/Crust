//! The outer proof system and the tools that all proofs share (aggregate-proof-system.md).
//!
//! Each build holds what its field serves. The contexts that record circuits, the systems and the verifiers
//! in circuits exist in the builds over the 256-bit field alone.
pub mod arr;
pub mod field;
pub mod hash;
pub mod keccak;
pub mod keccak8;
pub mod sha_lanes;
pub mod simd;
pub mod transcript;

#[cfg(any(feature = "wide", feature = "small"))]
pub mod bit_claim;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod context;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod keccak_layers;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod kernels;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod layout;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod ledger;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod linear_check;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod list_bounds;
#[cfg(any(all(feature = "wide", not(feature = "small")), feature = "gf128"))]
pub mod ntt;
#[cfg(any(all(feature = "wide", not(feature = "small")), feature = "gf128"))]
pub mod opening;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod params;
#[cfg(any(feature = "wide", feature = "small"))]
pub mod pool;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod rounds;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod rows;

#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod exponent;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod fold;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod place;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod system;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod terms;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub mod tile;
