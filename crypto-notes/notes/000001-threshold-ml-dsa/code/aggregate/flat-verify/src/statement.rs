//! Pieces that the forms' statements share: M', the object's words and, where a form has a salt, its length.
//! moraine-flat.md, sections 3 and 4 (message and object), section 5 (message 0) and section 10, item 1.
use alloc::vec::Vec;

// The held keys serve the whole and half forms, which the registered form at category 1 lacks.
#[cfg(not(feature = "gf192"))]
mod held;
#[cfg(not(feature = "gf192"))]
pub use held::*;

/// Forms M' as FIPS 204's pure mode does: a zero byte, the context's length, the context, then the text.
///
/// Returns None if the context is longer than 255 bytes.
pub fn formatted(context: &[u8], text: &[u8]) -> Option<Vec<u8>> {
    if context.len() > 255 {
        return None;
    }
    let mut out = Vec::new();
    out.push(0);
    out.push(context.len() as u8);
    out.extend_from_slice(context);
    out.extend_from_slice(text);
    Some(out)
}
/// Count of salt words at the start of the proof, absorbed in message 0 after `ct` (moraine-flat.md, section 5).
// The whole forms at category 1 have no salt (moraine-flat.md, section 7), so this build omits the constant.
#[cfg(not(feature = "gf128"))]
#[doc(hidden)]
pub const SALT: usize = 4;

/// Appends the little-endian 64-bit words of a byte string; a trailing part of less than 8 bytes is dropped.
pub(crate) fn put_words(out: &mut Vec<u64>, bytes: &[u8]) {
    put_eights(out, bytes.as_chunks().0)
}
#[cfg(not(feature = "vector"))]
fn put_eights(out: &mut Vec<u64>, eights: &[[u8; 8]]) {
    for i in 0..eights.len() {
        out.push(u64::from_le_bytes(eights[i]))
    }
}
#[cfg(feature = "vector")]
fn put_eights(out: &mut Vec<u64>, eights: &[[u8; 8]]) {
    out.extend(eights.iter().map(|x| u64::from_le_bytes(*x)))
}
/// Reads a byte string as little-endian 64-bit words; a trailing part of less than 8 bytes is dropped.
#[cfg(not(feature = "gf128"))]
pub(crate) fn words(bytes: &[u8]) -> Vec<u64> {
    let mut out = Vec::new();
    put_words(&mut out, bytes);
    out
}
