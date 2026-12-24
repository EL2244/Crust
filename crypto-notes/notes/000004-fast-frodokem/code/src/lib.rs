//! FrodoKEM (draft-longa-cfrg-frodokem-03) at all twelve parameter sets, for x86-64 and aarch64
//! Linux. [`frodo`] has the interface and what is proved.
//!
//! Build for at least `x86-64-v3` or Neoverse N1 (`.cargo/config.toml` does so in this directory).

#![warn(missing_docs)]
#![allow(unused_qualifications)]
// A guard bound to `_` is dropped at once.
#![warn(let_underscore_drop)]
// The destructor of a key is its wipe.
#![warn(clippy::mem_forget)]
#![cfg_attr(kani, recursion_limit = "256")]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![cfg_attr(verus_keep_ghost, feature(sized_hierarchy))]

extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Ghost code inside functions. Plain `rustc` erases it; under Verus the macros of `vstd` with the
// same names are in scope and check it.
#[cfg(not(verus_keep_ghost))]
macro_rules! proof {
    ($($tt:tt)*) => {};
}
#[cfg(not(verus_keep_ghost))]
macro_rules! proof_decl {
    ($($tt:tt)*) => {};
}
#[cfg(not(verus_keep_ghost))]
macro_rules! proof_with {
    ($($tt:tt)*) => {};
}

mod aes;
mod bytes;
mod floor;
mod keccak;
mod kernels;
mod sha3;
#[cfg(verus_keep_ghost)]
mod std_specs;
mod support;

pub mod cpu;
pub mod ct;
pub mod error;
pub mod frodo;
pub mod rng;
pub mod secret;

pub use frodo::{
    Algorithm, Ciphertext, DecapsulationKey, EncapsulationKey, FRODO_640_AES, FRODO_640_SHAKE,
    FRODO_976_AES, FRODO_976_SHAKE, FRODO_1344_AES, FRODO_1344_SHAKE, SharedSecret, ephemeral,
};

#[cfg(test)]
mod testkit;
