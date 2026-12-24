//! Lemmas about `super::spec`: how words in memory stand for the draft's bit strings and matrices,
//! what the codecs undo, when decapsulation returns the encapsulated secret, and loop invariants.

pub(crate) mod adding;
pub(crate) mod bits;
pub(crate) mod correct;
pub(crate) mod encrypt;
mod instances;
pub(crate) mod inverse;
pub(crate) mod matrix;
pub(crate) mod message;
pub(crate) mod packing;
pub(crate) mod params;
pub(crate) mod rows;
pub(crate) mod sponge;
pub(crate) mod sums;
pub(crate) mod support;
pub(crate) mod tail;
pub(crate) mod tiles;
pub(crate) mod words;
