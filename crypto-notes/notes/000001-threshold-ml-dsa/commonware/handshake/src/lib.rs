//! A signed key exchange over a composite of ML-KEM-1024 and P-521, as plain functions from bytes to bytes.
//!
//! The handshake between the dialer `D` and the listener `L` has four messages,
//! in this order:
//!
//! 1. `Hello(D)`, from `D` to `L`.
//! 2. `Syn(ek)`, from `D` to `L`.
//! 3. `SynAck(ct, sig_L, confirm_L)`, from `L` to `D`.
//! 4. `Ack(sig_D, confirm_D)`, from `D` to `L`.
//!
//! Both sides sign the same body L || D || ek || ct under a label for their role. Each body holds a
//! value that the verifier has just drawn, so no signature can be made ahead or replayed.
#![no_std]

extern crate alloc;

pub mod composite;
mod ext;
pub mod forms;
pub mod hash;
mod steps;

pub use steps::*;
