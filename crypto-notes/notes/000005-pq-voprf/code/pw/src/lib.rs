//! The logic of the password layer (writeup/USE.md; the API is sylvanite::passwords), without I/O. Rules for this crate: tools/README.md.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod envelope;
pub mod fail;
pub mod harden;
pub mod hashing;
pub mod gate;
pub mod host;
pub mod limit;
pub mod porter;
pub mod quota;
pub mod ready;
pub mod refs;
pub mod session;
pub mod stretch;
pub mod strings;
pub mod vault;
