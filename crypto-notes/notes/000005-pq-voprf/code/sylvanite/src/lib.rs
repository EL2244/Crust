//! Sylvanite, a post-quantum (verifiable) oblivious PRF.
//!
//! [`Server`], [`PublicKey`] and [`Evaluator`] are the protocol; [`Client`] adds the limit on refused responses.
//! The features `tokens` and `passwords` add Privacy Pass tokens and password hardening, `std` adds [`FileStore`].
//! The protocol and the state machines are in sylvanite-core, -bridge, -tokens and -pw, which are translated to Lean.
//! This crate is tested only. It adds types, random numbers, storage, locks, clocks and erasure, the halt of a server
//! at its first fault, issuance on demand, the publisher's state and the import of Argon2id hashes.
//! Duties of the application: writeup/USE.md.
//!
#![doc = concat!("```
", include_str!("../examples/session.rs"), "```")]
#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
extern crate alloc;

mod api;
mod client;
mod coins;
#[cfg(feature = "std")]
mod file;
mod latch;
#[cfg(feature = "passwords")]
pub mod passwords;
#[doc(hidden)]
pub mod scheme;
mod stored;
mod suite;
#[cfg(feature = "tokens")]
pub mod tokens;

pub use api::{ClientState, Error, Evaluator, KeyRef, Output, PublicKey, Server, Validated, derive_seed};
pub use client::{Client, ClientError, Job, Limits, MemoryStore, Store};
pub use coins::Coins;
#[cfg(feature = "std")]
pub use file::FileStore;
/// The generator of the operating system.
#[cfg(not(any(target_os = "none", target_os = "unknown")))]
pub use getrandom::SysRng;
pub use rand_core;
pub use stored::{add_check, strip_check};
pub use suite::{B192, P192T, Single, Suite, V192, V192T};
/// Bytes in an output or a seed, and in a key reference.
pub use sylvanite_core::params::{DIGEST_BYTES as OUTPUT_LEN, DIGEST_BYTES as SEED_LEN, REF_LEN as KEY_REF_LEN};
pub use sylvanite_ct::guard::{guarded, ssbd, ssbd_is_on};
/// The core frees scratch buffers that hold secrets without erasing them. Programs should install this
/// allocator: `#[global_allocator] static A: Wiping<System> = Wiping(System);`.
pub use sylvanite_ct::Wiping;

/// For known-answer tests and benchmarks only: a type that is no `TryCryptoRng` and implements `Unmixed` and
/// `Coins` decides its bytes alone.
#[cfg(feature = "vectors")]
pub mod vectors {
    pub use crate::coins::Unmixed;
}

/// A reference from a server or a directory does not load a short key.
/// ```compile_fail,E0308
/// fn f(s: &sylvanite::Server<sylvanite::V192>, short: &[u8]) {
///     let _ = sylvanite::PublicKey::<sylvanite::V192>::from_short(short, &s.key_ref());
/// }
/// ```
/// A state cannot be copied or opened.
/// ```compile_fail,E0277
/// fn f<T: Clone>() {}
/// f::<sylvanite::ClientState<sylvanite::P192T>>();
/// ```
/// ```compile_fail,E0277
/// fn f<T: Clone>() {}
/// f::<sylvanite_core::api::Session>();
/// ```
/// ```compile_fail,E0616
/// fn f(s: sylvanite::ClientState<sylvanite::P192T>) { let _ = &s.0; }
/// ```
/// ```compile_fail,E0616
/// fn f(s: &mut sylvanite_core::api::Session) { s.used = false; }
/// ```
/// ```compile_fail,E0616
/// fn f(s: &sylvanite_core::api::Session) { let _ = &s.st; }
/// ```
/// ```compile_fail,E0382
/// fn f(s: sylvanite::ClientState<sylvanite::P192T>) { let _ = s.finalize(b""); let _ = s.finalize(b""); }
/// ```
#[cfg(doctest)]
pub struct SingleUse;
