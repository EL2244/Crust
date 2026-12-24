//! A check value for secret keys at rest. Loading does not notice a damaged `ek`, and an `ek`
//! that reads as zeros lets anyone compute outputs. This detects damage, not tampering.

use sylvanite_core::params::DIGEST_BYTES;
use crate::Error;
use alloc::vec::Vec;
use sylvanite_core::api as base;
use sylvanite_ct::guard::guarded;
use zeroize::Zeroizing;

const LEN: usize = 16;

fn check(key: &[u8]) -> Result<Zeroizing<[u8; DIGEST_BYTES]>, Error> {
    base::derive_seed(0, key, b"check of a stored key").map(Zeroizing::new)
}

/// The key, of at least SEED_LEN bytes, and its check value. All of it is as secret as the key.
pub fn add_check(key: &[u8]) -> Result<Zeroizing<Vec<u8>>, Error> {
    guarded(|| Ok(Zeroizing::new([key, &check(key)?[..LEN]].concat())))
}

/// The key, or `Deserialize` if it does not match its check value.
pub fn strip_check(stored: &[u8]) -> Result<&[u8], Error> {
    let (key, value) = stored.split_at(stored.len().saturating_sub(LEN));
    let whole = guarded(|| check(key).is_ok_and(|c| base::same_bytes(&c[..LEN], value)));
    if whole { Ok(key) } else { Err(Error::Deserialize) }
}
