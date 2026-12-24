//! The hashes outside circuits: cSHAKE256 in the sealed-cell design, BLAKE2b in the standard-parts design.
pub use delivery::hash::{by, dg, eq, f, fa, fo, g, ga, hh, opt, xor};
use values::NET;

/// BLAKE2b-512 in counter mode, framed as in A.1 of the standard-parts design.
pub fn b2x(letter: u8, tag: &str, key: &[u8], x: &[&[u8]], out: &mut [u8]) {
    let mut personal = [0; 16];
    personal[0] = letter;
    personal[1..=tag.len()].copy_from_slice(tag.as_bytes());
    personal[15] = NET;
    assert!(tag.len() <= 14);
    let mut salt = [0; 16];
    salt[8..].copy_from_slice(&(out.len() as u64).to_le_bytes());
    for (i, chunk) in out.chunks_mut(64).enumerate() {
        salt[..8].copy_from_slice(&(i as u64).to_le_bytes());
        let mut h = blake2b_simd::Params::new().key(key).salt(&salt).personal(&personal).to_state();
        for part in x { h.update(part); }
        chunk.copy_from_slice(&h.finalize().as_bytes()[..chunk.len()]);
    }
}
/// F of the standard-parts design.
pub fn bf<const L: usize>(key: &[u8; 32], tag: &str, x: &[&[u8]]) -> [u8; L] {
    let mut o = [0; L];
    b2x(b'F', tag, key, x, &mut o);
    o
}
/// H2 of the standard-parts design.
pub fn bh(tag: &str, x: &[&[u8]]) -> [u8; 32] {
    let mut o = [0; 32];
    b2x(b'H', tag, &[], x, &mut o);
    o
}
/// All ones if `b`, else zero, hidden from the optimizer.
#[inline(always)]
pub fn mask8(b: bool) -> u8 { std::hint::black_box((b as u8).wrapping_neg()) }
/// a := b where the mask is all ones.
#[inline(always)]
pub fn select(a: &mut [u8], b: &[u8], mask: u8) { for (x, y) in a.iter_mut().zip(b) { *x ^= mask & (*x ^ y) } }
/// Concatenation into a fixed width.
#[inline(always)]
pub fn cat<const L: usize>(parts: &[&[u8]]) -> [u8; L] {
    let (mut o, mut p) = ([0; L], 0);
    for x in parts { o[p..p + x.len()].copy_from_slice(x); p += x.len(); }
    assert_eq!(p, L);
    o
}
/// A named hash input, which reads as zeros when a test deletes it.
#[inline(always)]
pub fn keep(name: &'static str, x: &[u8; 32]) -> [u8; 32] { if base::on(name) { *x } else { [0; 32] } }
