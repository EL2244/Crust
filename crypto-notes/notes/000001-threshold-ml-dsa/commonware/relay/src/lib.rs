//! A wrapper under Simplex's certificate channel that announces lists and sends signatures on request.
//!
//! Simplex sends each certificate to each peer, though a peer can nearly always form it from the votes
//! that it has received. The relay sends a short announcement in its place. A peer whose engine still
//! lacks the certificate rebuilds it from its votes, or asks one or more holders for the missing signatures.
//! The engine sees whole certificates alone, each under a peer whose engine sent those bytes.

mod actor;
pub mod core;
pub mod ext;
pub mod layout;
pub mod wire;

pub use actor::{
    Channels, Closed, Committees, Config, Inbox, Monitor, Outbox, OutboxChecked, Place, TapChecked, TapIn,
    TapOut, start,
};
pub use core::{Counts, Settings};
pub use layout::{Layout, Lists, Whole};
