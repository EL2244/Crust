//! The packed batch of the packed form, beside the plain batch. All parties of S deal and reveal values that
//! hold several secrets on one polynomial, one in each slot, and the signers, the parties of S of least
//! index, keep output values at degree f. These modules hold its arithmetic. Keys and stored shares reach it
//! only through streams, pads and tags.

mod blocks;
mod check;
mod claims;
pub mod commit;
mod cover;
pub mod deal;
pub mod given;
mod layout;
pub mod prepare;
mod products;
pub mod program;
pub mod reveal;
mod roots;
pub mod routes;
pub mod shape;
pub mod sizes;
mod slots;
mod sums;
mod units;
pub(crate) mod weights;
pub mod widen;
