//! Glaze on a lasting engine key (specs/glaze-lasting.md): all N parties make one store, and any T of them make the
//! coins of Glaze from it when the message comes.
#![forbid(unsafe_code)]
// A remainder is written with %, as in the files of glaze-joined.
#![allow(clippy::manual_is_multiple_of)]

/// The files of glaze-joined that serve here unchanged. Some of their items have no caller here.
#[allow(dead_code)]
#[path = "../../joined/src"]
mod joined {
    pub mod argument;
    pub mod nonce;
    pub mod range;
    pub mod short;
    pub mod tree;
}
use glaze_joined::form;
#[cfg(test)]
use glaze_joined::rows;
#[cfg(feature = "lab")]
pub use joined::{argument, nonce, range, short, tree};
#[cfg(not(feature = "lab"))]
use joined::{argument, nonce, range, short, tree};

pub mod coordinator;
#[cfg(feature = "lab")]
pub mod deal;
pub mod error;
mod ext;
pub mod member;
pub mod params;
pub mod pool;
pub mod setup;
pub mod sign;
pub mod store;

// The calls of these parts must run once and in their order. Set-up, pool and signer see to that, so only tests reach
// them.
#[cfg(feature = "lab")]
pub mod check;
#[cfg(not(feature = "lab"))]
mod check;
#[cfg(feature = "lab")]
pub mod claims;
#[cfg(not(feature = "lab"))]
mod claims;
#[cfg(feature = "lab")]
pub mod code;
#[cfg(not(feature = "lab"))]
mod code;
#[cfg(feature = "lab")]
pub mod columns;
#[cfg(not(feature = "lab"))]
mod columns;
#[cfg(feature = "lab")]
pub mod draws;
#[cfg(not(feature = "lab"))]
mod draws;
#[cfg(feature = "lab")]
pub mod lanes;
#[cfg(not(feature = "lab"))]
mod lanes;
#[cfg(feature = "lab")]
pub mod layout;
#[cfg(not(feature = "lab"))]
mod layout;
#[cfg(feature = "lab")]
pub mod matrix;
#[cfg(not(feature = "lab"))]
mod matrix;
#[cfg(feature = "lab")]
pub mod pairs;
#[cfg(not(feature = "lab"))]
mod pairs;
#[cfg(feature = "lab")]
pub mod program;
#[cfg(not(feature = "lab"))]
mod program;
#[cfg(feature = "lab")]
pub mod relation;
#[cfg(not(feature = "lab"))]
mod relation;
#[cfg(feature = "lab")]
pub mod ring;
#[cfg(not(feature = "lab"))]
mod ring;
#[cfg(feature = "lab")]
pub mod session;
#[cfg(not(feature = "lab"))]
mod session;
#[cfg(feature = "lab")]
pub mod strings;
#[cfg(not(feature = "lab"))]
mod strings;
#[cfg(feature = "lab")]
pub mod trees;
#[cfg(not(feature = "lab"))]
mod trees;
#[cfg(feature = "lab")]
pub mod zq;
#[cfg(not(feature = "lab"))]
mod zq;
