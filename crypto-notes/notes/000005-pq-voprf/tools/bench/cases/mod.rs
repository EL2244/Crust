//! One file per area of the core library. Add a `mod` line and an entry in `all`.
pub use super::sc;
mod arith;
mod hash;
mod nizk;
mod protocol;
mod sample;

pub fn all() -> Vec<crate::Case> {
    [arith::CASES, hash::CASES, nizk::CASES, protocol::CASES, sample::CASES].concat()
}
