//! Conversions between bytes and blocks of 128 bits.

use tf_core::Gf128;

/// The `N` bytes of `bytes` from `start` on.
#[inline]
pub(crate) fn array<const N: usize>(bytes: &[u8], start: usize) -> [u8; N] {
    let mut array = [0; N];
    array.copy_from_slice(&bytes[start..start + N]);
    array
}

/// The whole blocks in `bytes`.
pub(crate) fn parse(bytes: &[u8]) -> Vec<Gf128> {
    let mut blocks = Vec::with_capacity(bytes.len() / 16);
    for i in 0..bytes.len() / 16 {
        blocks.push(Gf128::from_bytes(array(bytes, 16 * i)));
    }
    blocks
}

/// Appends the encodings of `blocks`.
pub(crate) fn append(bytes: &mut Vec<u8>, blocks: &[Gf128]) {
    for i in 0..blocks.len() {
        bytes.extend_from_slice(&blocks[i].to_bytes());
    }
}

/// Appends the encodings of both blocks of each pair.
pub(crate) fn append_pairs(bytes: &mut Vec<u8>, pairs: &[[Gf128; 2]]) {
    for i in 0..pairs.len() {
        append(bytes, &pairs[i]);
    }
}
