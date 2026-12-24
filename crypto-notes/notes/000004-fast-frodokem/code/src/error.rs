//! Two error types, an idea of the crate ring. They say little about why an operation failed, so
//! that they cannot become an oracle.

use core::fmt;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An operation failed; no further detail is given.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpaqueError;

impl fmt::Display for OpaqueError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("fastfrodo: operation failed")
    }
}

impl std::error::Error for OpaqueError {}

/// A key was refused on import.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadKeyError(&'static str);

impl BadKeyError {
    /// Creates a new `BadKeyError` with the given reason.
    #[cfg_attr(verus_keep_ghost, verus_spec)]
    #[must_use]
    pub const fn new(reason: &'static str) -> Self {
        Self(reason)
    }

    /// Returns the reason the key was refused.
    #[must_use]
    pub const fn reason(&self) -> &'static str {
        self.0
    }
}

impl fmt::Display for BadKeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fastfrodo: bad key: {}", self.0)
    }
}

impl std::error::Error for BadKeyError {}

/// Panics on a contract violation by an unverified caller of a Verus-proved function, such as a
/// buffer of the wrong length.
// Trusted: panics; `requires false` keeps verified code away from it.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(requires false))]
#[cold]
#[inline(never)]
pub(crate) fn refuse(module: &'static str, why: &'static str) -> ! {
    panic!("fastfrodo::{module}: {why}")
}
