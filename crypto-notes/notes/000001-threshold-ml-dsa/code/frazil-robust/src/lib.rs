//! Robust Frazil, in the form of three rounds: an honest coordinator signs on beside f cheaters among 3f + 1 holders,
//! on timely links (specs/frazil-robust.md).
#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::float_arithmetic))]

#[cfg(feature = "lab")]
#[allow(missing_docs)]
pub mod ahead;
#[cfg(not(feature = "lab"))]
mod ahead;
#[cfg(feature = "lab")]
pub mod audit;
#[cfg(not(feature = "lab"))]
mod audit;
#[cfg(feature = "lab")]
pub mod batch;
#[cfg(not(feature = "lab"))]
mod batch;
#[cfg(feature = "lab")]
#[allow(missing_docs)]
pub mod case;
#[cfg(not(feature = "lab"))]
mod case;
pub mod certificate;
#[cfg(feature = "lab")]
pub mod commit;
#[cfg(not(feature = "lab"))]
mod commit;
pub mod coordinator;
mod dead;
#[cfg(feature = "lab")]
pub mod draw;
#[cfg(not(feature = "lab"))]
mod draw;
#[cfg(feature = "lab")]
#[allow(missing_docs)]
pub mod holder;
#[cfg(not(feature = "lab"))]
mod holder;
#[cfg(feature = "lab")]
pub mod ideal;
#[cfg(feature = "lab")]
pub mod items;
#[cfg(not(feature = "lab"))]
mod items;
pub mod keygen;
pub mod letter;
mod list;
pub mod party;
mod rebuild;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
mod rule;
#[cfg(feature = "lab")]
#[allow(missing_docs)]
pub mod stock;
#[cfg(not(feature = "lab"))]
mod stock;
#[cfg(feature = "lab")]
#[allow(missing_docs)]
pub mod story;
#[cfg(not(feature = "lab"))]
mod story;
#[cfg(feature = "lab")]
#[allow(missing_docs)]
pub mod watch;
#[cfg(not(feature = "lab"))]
mod watch;

pub use coordinator::Coordinator;
pub use frazil::key::Group;
pub use frazil::key::Share;
pub use frazil::profile::Profile;
pub use holder::Holders;
pub use holder::key_for_claims;
pub use items::Order;
pub use party::Approval;
pub use party::Party;
pub use seed_engine::Abort;
