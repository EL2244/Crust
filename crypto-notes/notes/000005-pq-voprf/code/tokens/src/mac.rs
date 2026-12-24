//! A keyed hash for the client's stored records and the origin's redemption contexts.

use sylvanite_core::params::DIGEST_BYTES;
use crate::bytes::ct_eq;
use sylvanite_core::xof::Shake256;

/// The first DIGEST_BYTES bytes of SHAKE256(0 || key || m), where 0 is eight zero bytes, which begin no call of SPEC.md 3.1.
pub fn mac(key: &[u8; 32], m: &[u8]) -> [u8; DIGEST_BYTES] {
    let mut h = Shake256::new();
    h.absorb_word(0);
    h.absorb(key);
    h.absorb(m);
    let mut out = [0; DIGEST_BYTES];
    h.finish().squeeze(&mut out);
    out
}

/// Whether tag is the MAC of m, in constant time.
pub fn check(key: &[u8; 32], m: &[u8], tag: &[u8]) -> bool {
    ct_eq(&mac(key, m), tag)
}
