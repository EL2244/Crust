//! A signer beside consensus for final headers.
//!
//! Lists of votes make blocks final. Afterwards a small set of validators signs each final header
//! under a short-lived threshold key, so that a client reads one stock signature. Consensus reads
//! nothing of this crate.
//!
//! [`card`] holds the formats and the checks of a client, [`Node`] the rules of one validator with
//! no input or output, and [`actor`] runs them on a channel of Commonware's network.

pub mod actor;
pub mod card;
mod cores;
mod engine;
mod ext;
mod keeper;
mod lead;
mod member;
#[cfg(feature = "mocks")]
pub mod mocks;
pub mod moulin;
pub mod nilas;
mod node;
#[cfg(feature = "range")]
pub mod range;
mod record;
pub mod signer;
mod view;
pub mod wire;

pub use engine::Scheme;
pub use ext::{Done, Mark, Work};
pub use node::Node;
pub use view::{Config, Out, Ranges, Rooting, Signers, least_signers};
