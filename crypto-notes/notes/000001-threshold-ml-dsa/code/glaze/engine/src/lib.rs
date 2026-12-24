//! Glaze's pool on the engine of unaided Moulin: for each attempt of a pool, additive shares of the secret exponential E and of
//! the link's masks mu, with MACs under a key of the attempt's own, made by the T signers with no dealer and checked by
//! the engine's final check. The coins then go to the signers of [glaze], which open the links after the toss and
//! check their MACs.
#![forbid(unsafe_code)]

pub mod gates;
pub mod pads;
pub mod place;
pub mod pool;

pub use pool::{DESIGN, Made, Pool, Request};
