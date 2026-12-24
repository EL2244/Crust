//! AES-128 as FIPS 197 specifies it, and plain Rust proved to that specification. The library
//! computes only the key schedule in Rust (`frodo::schedule`); the rounds are in the routines.

#[cfg(any(test, verus_keep_ghost))]
pub(crate) mod portable;
#[cfg(verus_keep_ghost)]
pub mod spec;
