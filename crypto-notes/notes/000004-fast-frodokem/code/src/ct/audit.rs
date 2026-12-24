//! Declassification points: the places where a value computed from secrets is made public on
//! purpose.
//!
//! [`Choice::declassify`](super::Choice::declassify) marks conditions, and [`declassify`] and
//! [`declassify_word`] mark values. They compile to nothing and to the identity, and must never
//! steer the crate's behaviour. The Verus proofs take both on trust.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Marks `bytes` as public from here on: a value the protocol reveals (a public key, a
/// ciphertext) that was computed from secrets.
// Trusted: the body is empty, so it leaves the bytes as they are.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec)]
#[inline(always)]
#[allow(unused_variables)]
pub(crate) fn declassify(bytes: &[u8]) {
}

/// Returns `word` unchanged, marked as public: the one-word form behind
/// [`Choice::declassify`](super::Choice::declassify).
// Trusted: the identity.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == word))]
#[inline(always)]
#[must_use]
pub(crate) fn declassify_word(word: u64) -> u64 {
    #[cfg(all(test, target_arch = "aarch64"))]
    crate::kernels::frodo::watch::product();
    {
        word
    }
}
