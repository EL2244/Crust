//! MQOM 3.0 at security level 1, for the sets over GF(16) with correlated trees.
//!
//! Signing is split as in the paper. [`SecretKey::presign`] is *Pre*: it needs no message and
//! gives a public part, a hidden value and a table. [`Presignature::finish`] is *Fin*: it hashes the
//! message, and reveals the hidden value and a linear function of the table.
//!
//! Algorithm numbers refer to the specification, version 3.0. The code keeps to plain loops, without iterator
//! adapters, since Aeneas translates it (`lean/ties`). Only public calls have closures, at the guard.

mod blocks;
pub mod challenge;
pub mod equations;
pub mod field;
pub mod hash;
mod keys;
pub mod line;
mod params;
mod presignature;
pub mod tree;

pub use keys::{PublicKey, SecretKey};
pub use params::{FAST, HIDDEN, KEY_BYTES, Params, SHORT, VARIABLES};
pub use presignature::{Hidden, Presignature, Public};
