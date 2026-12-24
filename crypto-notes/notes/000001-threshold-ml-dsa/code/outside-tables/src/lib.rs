//! Frazil for outside signers: helpers with an honest majority prepare, and any T of N outside holders make stock
//! ML-DSA-65 signatures with up to T - 1 of them corrupt (specs/outside-tables.md).
#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::float_arithmetic))]

#[cfg(feature = "lab")]
pub mod batch;
#[cfg(not(feature = "lab"))]
mod batch;
pub mod coordinator;
mod draw;
mod ext;
#[cfg(feature = "lab")]
pub mod forms;
#[cfg(not(feature = "lab"))]
mod forms;
#[cfg(feature = "lab")]
pub mod four;
#[cfg(not(feature = "lab"))]
mod four;
#[cfg(feature = "lab")]
pub mod hand;
#[cfg(not(feature = "lab"))]
mod hand;
pub mod helper;
pub mod key;
mod list;
pub mod order;
pub mod pairs;
pub mod profile;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
mod rule;
pub mod signer;
#[cfg(feature = "lab")]
pub mod streams;
#[cfg(not(feature = "lab"))]
mod streams;
pub mod view;

pub use coordinator::Coordinator;
pub use helper::Helper;
pub use seed_engine::Abort;
pub use signer::Approval;
pub use signer::Signer;
