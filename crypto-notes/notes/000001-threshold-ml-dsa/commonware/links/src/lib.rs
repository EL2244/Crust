//! ML-DSA identities and a hybrid handshake for Commonware's peer links.
//!
//! [identity] gives ML-DSA keys the signing traits. [links] puts the handshake of
//! `chain-handshake` under Commonware's unchanged record layer.

mod frames;
pub mod identity;
mod stream;

pub use chain_handshake as handshake;
pub use stream::{Error, Hybrid, Links, links};
