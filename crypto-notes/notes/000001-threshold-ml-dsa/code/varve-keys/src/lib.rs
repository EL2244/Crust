//! A timelock on Varve: one ML-KEM-1024 key for each keyed view. The committee draws the secret on
//! shares and publishes it under a one-time pad, which the votes on the view reveal.
#![forbid(unsafe_code)]
// Nested conditions stay apart, since that form translates to Lean.
#![allow(clippy::collapsible_if)]

pub mod batch;
mod blame;
pub mod hash;
pub mod key;
pub mod ring;
pub mod secret;

pub use batch::{End, Member, Step, certified};
pub use key::{Key, Keys, Opened, from_path};
