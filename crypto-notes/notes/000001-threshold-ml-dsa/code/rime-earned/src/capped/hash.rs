//! The hash functions that the proof treats as random oracles, each a function from bytes to bytes: SHAKE256, cSHAKE256
//! under a label, and Rime's keyed function F.
use crate::Digest;
use crate::Key;
use gauss::Block;
use mldsa::Xof;

/// SHAKE256 of the input, read to the length of out.
#[inline(never)]
pub(crate) fn shake256(input: &[u8], out: &mut [u8]) {
    rime::parts::shake256(input, out);
}
/// cSHAKE256 of the input with an empty name and the label as customization string, read to the length of out.
#[inline(never)]
pub(crate) fn labelled(label: &[u8], input: &[u8], out: &mut [u8]) {
    Xof::labelled(label).with(input).finish().squeeze(out);
}
/// Sets out[m] to F(key, purpose, first + m, label).
#[inline(never)]
pub(crate) fn f(key: &Key, purpose: u8, first: u32, label: &Digest, out: &mut [Block]) {
    rime::parts::f(key, purpose, first, label, out);
}
