//! Glaze in its joined form (specs/glaze-joined.md, specs/glaze-tossed.md).
#![forbid(unsafe_code)]

pub mod bound;
pub mod coordinator;
pub mod form;
pub mod grid;
pub mod install;
pub mod keys;
pub mod pool;
pub mod rotation;
pub mod rows;
pub mod sign;
pub mod steer;
pub mod toss;
pub mod tossed;
pub mod wire;

// The calls of these parts must run once and in their order. Pool and signer see to that, so only tests reach them.
#[cfg(feature = "lab")]
pub mod argument;
#[cfg(not(feature = "lab"))]
mod argument;
#[cfg(feature = "lab")]
pub mod blocks;
#[cfg(not(feature = "lab"))]
mod blocks;
#[cfg(feature = "lab")]
pub mod gates;
#[cfg(not(feature = "lab"))]
mod gates;
#[cfg(feature = "lab")]
pub mod keyblock;
#[cfg(not(feature = "lab"))]
mod keyblock;
#[cfg(feature = "lab")]
pub mod late;
#[cfg(not(feature = "lab"))]
mod late;
#[cfg(feature = "lab")]
pub mod listing;
#[cfg(not(feature = "lab"))]
mod listing;
#[cfg(feature = "lab")]
pub mod nonce;
#[cfg(not(feature = "lab"))]
mod nonce;
#[cfg(feature = "lab")]
pub mod place;
#[cfg(not(feature = "lab"))]
mod place;
#[cfg(feature = "lab")]
pub mod range;
#[cfg(not(feature = "lab"))]
mod range;
#[cfg(feature = "lab")]
pub mod relation;
#[cfg(not(feature = "lab"))]
mod relation;
#[cfg(feature = "lab")]
pub mod short;
#[cfg(not(feature = "lab"))]
mod short;
#[cfg(feature = "lab")]
pub mod slots;
#[cfg(not(feature = "lab"))]
mod slots;
#[cfg(feature = "lab")]
pub mod squares;
#[cfg(not(feature = "lab"))]
mod squares;
#[cfg(feature = "lab")]
pub mod tree;
#[cfg(not(feature = "lab"))]
mod tree;
