//! Single-signer FAEST v3 and FAEST′ at the 128-bit level.
//!
//! Figure numbers refer to the FAEST v3.0 specification; `docs/faest-prime.md` defines FAEST′.
//! The steps of signing are public so that a threshold signer can reuse them.
//!
//! Keys, trees and correlations are wiped when dropped, but temporary buffers are not: a program that
//! signs should install `tf_core`'s wiping allocator.
//!
//! ```
//! use faest::{EM_128F, Scheme, SecretKey, Variant};
//!
//! let key = SecretKey::generate(Scheme { params: EM_128F, variant: Variant::Prime });
//! let signature = key.sign(b"message");
//! assert!(key.public_key().verify(b"message", &signature));
//! ```

pub mod challenge;
pub mod hash;
mod keys;
pub mod owf;
pub mod params;
pub mod quicksilver;
mod scheme;
pub mod signature;
pub mod tables;
pub mod tree;
mod verify;
pub mod vole;

pub use keys::{PublicKey, SecretKey};
pub use params::{EM_128F, EM_128S, FAEST_128F, FAEST_128S, Params, Scheme, Variant};
pub use scheme::Coins;
