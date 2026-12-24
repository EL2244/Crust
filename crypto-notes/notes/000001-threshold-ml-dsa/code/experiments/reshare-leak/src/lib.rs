//! A resharing step that leaks key bits through the verdict of a check, with the attack and the repair.
//!
//! The crate follows one coefficient of a key through a refresh at 2 of 3. It is a demonstration and signs nothing.
#![forbid(unsafe_code)]

pub mod attack;
pub mod receive;
pub mod refresh;
pub mod typed;

/// The modulus of ML-DSA.
pub const Q: u64 = 8_380_417;

/// The prime in which the coordinator adds words. It is 1 modulo [`Q`].
pub const P: u64 = 240 * Q * (1 << 13) + 1;

/// The inverse of 2 modulo [`Q`].
pub const HALF: u64 = Q / 2 + 1;

/// Adds modulo q.
pub fn add(a: u64, b: u64) -> u64 {
    (a % Q + b % Q) % Q
}

/// Subtracts modulo q.
pub fn sub(a: u64, b: u64) -> u64 {
    (a % Q + Q - b % Q) % Q
}

/// Multiplies modulo q.
pub fn mul(a: u64, b: u64) -> u64 {
    (a % Q) * (b % Q) % Q
}
