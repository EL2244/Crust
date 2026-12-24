//! The errors of the public API (SPEC.md 10), and the source of random bytes.

use alloc::vec::Vec;

/// `draw` returns n fresh uniform bytes, or None if it fails.
pub trait Rand {
    fn draw(&mut self, n: usize) -> Option<Vec<u8>>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ApiError {
    /// A secret key, evaluation key or key reference is malformed.
    Deserialize,
    /// A public key is malformed, its proof fails, or it is not the expected key.
    InvalidKey,
    /// An input or tag is not allowed, or the number of inputs is wrong.
    InvalidInput,
    /// A request is malformed or its proof fails.
    InvalidRequest,
    /// A response is malformed or, in verifiable suites, was not computed with the published key.
    Verify,
    /// Every blinding attempt was rejected.
    Blind,
    /// Every key generation attempt was rejected, or the suite is unknown.
    KeyGen,
    /// The random number generator failed.
    Rng,
    /// Two computations of one value differ: the machine is faulty. Nothing was released.
    Fault,
}

impl core::fmt::Display for ApiError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            ApiError::Deserialize => "malformed key encoding",
            ApiError::InvalidKey => "invalid public key",
            ApiError::InvalidInput => "invalid input or tag",
            ApiError::InvalidRequest => "invalid request",
            ApiError::Verify => "invalid response",
            ApiError::Blind => "blinding failed",
            ApiError::KeyGen => "key generation failed",
            ApiError::Rng => "random number generator failed",
            ApiError::Fault => "hardware fault detected",
        })
    }
}

impl core::error::Error for ApiError {}
