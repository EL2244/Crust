//! Serac: an honest majority makes stock ML-DSA-65 signatures from a shared Gaussian nonce, a commitment that is
//! rounded on cores and a secret test on one number (specs/serac.md).
#![forbid(unsafe_code)]

#[cfg(feature = "lab")]
pub mod answer;
#[cfg(not(feature = "lab"))]
mod answer;
#[cfg(feature = "lab")]
pub mod attempts;
#[cfg(not(feature = "lab"))]
mod attempts;
pub mod coordinator;
pub mod dealer;
#[cfg(feature = "lab")]
pub mod deposits;
#[cfg(not(feature = "lab"))]
mod deposits;
#[cfg(feature = "lab")]
pub mod items;
#[cfg(not(feature = "lab"))]
mod items;
pub mod key;
pub mod keygen;
#[cfg(feature = "lab")]
pub mod kits;
#[cfg(not(feature = "lab"))]
mod kits;
#[cfg(feature = "lab")]
pub mod noise;
#[cfg(not(feature = "lab"))]
mod noise;
#[cfg(feature = "lab")]
pub mod nonces;
#[cfg(not(feature = "lab"))]
mod nonces;
#[cfg(feature = "lab")]
pub mod order;
#[cfg(not(feature = "lab"))]
mod order;
pub mod party;
mod pool;
pub mod profile;
mod release;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
#[allow(dead_code)]
mod rule;
#[cfg(all(feature = "sealed", feature = "lab"))]
pub mod sealed;
#[cfg(all(feature = "sealed", not(feature = "lab")))]
mod sealed;
mod sign;
#[cfg(feature = "lab")]
pub mod tables;
#[cfg(not(feature = "lab"))]
mod tables;
#[cfg(feature = "lab")]
pub mod view;
#[cfg(not(feature = "lab"))]
mod view;

pub use coordinator::Coordinator;
pub use party::Approval;
pub use party::Party;
pub use seed_engine::Abort;
