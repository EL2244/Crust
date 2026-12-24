//! The skew system and the control of the page on skew rounds, built on the base system's field, block, circuits and
//! commitment.
pub mod twist;
pub mod conj;
pub mod zerocheck;
pub mod prove;
pub mod verify;
pub mod accumulate;
pub mod merge;
pub mod demo;

use prover::hash::*;

/// What follows the zerocheck: the base system's lincheck and ring switch, or skew rounds.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Front {
    Control,
    Skew,
}

impl Front {
    /// The word that names the front end in keys and seeds.
    pub fn word(self) -> u64 {
        1 + (self == Front::Skew) as u64
    }
    /// The circuit key under this front end, from a digest of the matrices and shape.
    pub fn key(self, vk: &Dg) -> Dg {
        h3(tweak(T_SETUP, 11, 0, self.word()), vk, &[0; 4], &[0; 4])
    }
}

/// First pad position; pads are used in order.
pub const FIRST_PAD: usize = 97;
