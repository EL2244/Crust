//! What a build of the quorum lock with no feature shows. The steps are public, with the types and the digest that
//! the calls on a vote take:
//!
//! ```
//! use quorum_lock::{Abort, Digest, Elem, Opened, Params, Salt, Share, Vote, deal, digest, load, open, vote};
//! ```
//!
//! The modules under the steps are not, and nor are the weak settings:
//!
//! ```compile_fail
//! use quorum_lock::field;
//! ```
//!
//! ```compile_fail
//! use quorum_lock::hash;
//! ```
//!
//! ```compile_fail
//! use quorum_lock::search;
//! ```
//!
//! ```compile_fail
//! use quorum_lock::lab;
//! ```
//!
//! ```compile_fail
//! let _ = quorum_lock::Params::weakened(4, 32, 0, 10);
//! ```
//!
//! These calls of theirs do not show at the root either:
//!
//! ```compile_fail
//! use quorum_lock::decode;
//! ```
//!
//! ```compile_fail
//! use quorum_lock::salt;
//! ```
//!
//! ```compile_fail
//! use quorum_lock::coefficients;
//! ```
//!
//! ```compile_fail
//! use quorum_lock::plan;
//! ```
#![forbid(unsafe_code)]
