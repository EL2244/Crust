//! The digest that closes a party's part of a split, formed apart from the crate, for tests that change the bytes.

/// Bytes before the digest: pk, t0 and two pieces.
pub const BODY: usize = 1952 + 4416 + 2 * 8096;

/// The first BODY bytes, closed by the digest for this party.
pub fn closed(party: usize, bytes: &[u8]) -> Vec<u8> {
    let hash = mldsa::Xof::sha3_512().with(b"nunatak/keygen-handing").with(&[party as u8]);
    [&bytes[..BODY], &hash.with(&bytes[..BODY]).digest64()].concat()
}
