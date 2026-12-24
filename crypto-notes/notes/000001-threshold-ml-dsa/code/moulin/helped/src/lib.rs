//! Helped Moulin: T signers sign under one ML-DSA-65 key, and up to T - 1 parties may be corrupt. Preprocessing runs on
//! 2f + 1 parties or more, so it has an honest majority. The parties beyond the signers are helpers. They leave their
//! part of some products with the coordinator, and the signers then sign alone.
//!
//! The crate adds four parts to moulin-majority: committees that name f, the deposit, an online phase of four rounds, and tags on shares.
#![forbid(unsafe_code)]
// Plain branches and results by value are the forms that translate to Lean.
#![allow(
    clippy::collapsible_if,
    clippy::large_enum_variant,
    clippy::result_large_err,
    clippy::type_complexity
)]

pub mod committee;
pub mod coordinator;
pub mod deposit;
pub mod keygen;
mod long_file;
pub mod reshare;
pub mod sealed;
pub mod short;
pub mod tags;
#[cfg(feature = "testing")]
mod testing;
