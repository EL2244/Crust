//! Yedoma: 2f + 1 or more parties run the tests of ML-DSA-65's own signer in secret, on the engine on seeds
//! (specs/yedoma.md). Batches prepare attempts before the message, and runs test and release them after it.
#![forbid(unsafe_code)]

#[cfg(feature = "lab")]
pub mod batch;
#[cfg(not(feature = "lab"))]
mod batch;
pub mod coordinator;
#[cfg(feature = "lab")]
pub mod count;
#[cfg(not(feature = "lab"))]
mod count;
#[cfg(feature = "lab")]
pub mod deal;
#[cfg(not(feature = "lab"))]
mod deal;
#[cfg(feature = "lab")]
pub mod gates;
#[cfg(not(feature = "lab"))]
mod gates;
mod give;
#[cfg(feature = "lab")]
pub mod ideal;
pub mod import;
#[cfg(feature = "lab")]
pub mod items;
#[cfg(not(feature = "lab"))]
mod items;
pub mod key;
pub mod keygen;
#[cfg(feature = "lab")]
pub mod layout;
#[cfg(not(feature = "lab"))]
mod layout;
#[cfg(feature = "lab")]
pub mod lines;
#[cfg(not(feature = "lab"))]
mod lines;
pub mod party;
mod pool;
pub mod profile;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
mod rule;
#[cfg(feature = "sealed")]
pub mod sealed;
#[cfg(feature = "lab")]
pub mod sign;
#[cfg(not(feature = "lab"))]
mod sign;
#[cfg(feature = "lab")]
pub mod sort;
#[cfg(not(feature = "lab"))]
mod sort;

pub use coordinator::Coordinator;
pub use party::Approval;
pub use party::Party;
pub use seed_engine::Abort;
