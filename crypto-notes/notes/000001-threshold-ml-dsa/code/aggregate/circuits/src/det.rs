//! Hash maps and sets with a fixed hasher, so that a run of the builder repeats step by step. The circuits do
//! not depend on the hasher.
//!
//! The keys are the builder's own (loops, terms, wires) or, in one map of the provers, words of leaves that
//! are products of powers of drawn challenges. No sender chooses them, so a fixed hasher invites no flooding.
use core::hash::BuildHasherDefault;
use core::hash::Hasher;

/// A hasher that mixes its input into one word, eight bytes at a time.
#[derive(Clone, Copy, Default)]
pub struct Mix(u64);
impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for c in bytes.chunks(8) {
            let mut w = [0; 8];
            w[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(w))
        }
    }
    fn write_u64(&mut self, x: u64) {
        let z = (self.0 ^ x).wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        self.0 = z ^ (z >> 31)
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x.into())
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64)
    }
}
/// Builds the hasher of the maps and sets.
pub type Fixed = BuildHasherDefault<Mix>;
/// A map with the fixed hasher.
pub type HashMap<K, V> = std::collections::HashMap<K, V, Fixed>;
/// A set with the fixed hasher.
pub type HashSet<T> = std::collections::HashSet<T, Fixed>;
