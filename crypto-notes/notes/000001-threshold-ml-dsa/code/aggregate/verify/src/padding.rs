//! The 27 words of a message (scheme, section 4).

/// Pads the words of a message of at most 207 bytes.
#[inline]
pub(crate) fn pad(w: &mut [u64; 27], len: usize) {
    w[len / 8] ^= 0x1f << (8 * (len % 8));
    if len <= 71 { w[8] ^= 0x80 << 56 } else { (w[25], w[26]) = (w[25] ^ 0x80 << 56, u64::MAX) }
}
/// The padded words, from a copy of at most 26 words.
pub(crate) fn padded(len: usize, body: &[u64]) -> [u64; 27] {
    let mut w = [0; 27];
    w[..body.len()].copy_from_slice(body);
    pad(&mut w, len);
    w
}
