//! Two hashes that the rules call: chain-core's digest of an identity, and the address, which is added here.

use chain_core::Digest;

/// The digest of an identity.
pub(crate) fn identity(id: &[u8]) -> Digest {
    chain_core::hash::identity(id)
}

/// The address of a key: the first 8 bytes of its hash in FIPS 204.
pub(crate) fn address(key: &[u8]) -> [u8; 8] {
    let tr = mldsa::hash::tr(key);
    let mut out = [0; 8];
    out.copy_from_slice(&tr[..8]);
    out
}
