//! Words: 32 bytes as four little-endian limbs, lowest first (Section 0).

pub type W = [u64; 4];
/// A Merkle path from the leaf up: (bit, sibling).
pub type Path = Vec<(bool, W)>;

pub const ZERO: W = [0; 4];
pub const ONES: W = [u64::MAX; 4];

pub fn num(a: u64) -> W {
    [a, 0, 0, 0]
}

pub fn num2(a: u64, b: u64) -> W {
    [a, b, 0, 0]
}

/// Order of words as little-endian integers.
pub fn cmp(x: &W, y: &W) -> std::cmp::Ordering {
    (x[3], x[2], x[1], x[0]).cmp(&(y[3], y[2], y[1], y[0]))
}

pub fn lt(x: &W, y: &W) -> bool {
    cmp(x, y).is_lt()
}

/// Bits, lowest first, as a 64-bit number (higher bits drop out).
pub fn bits(bs: impl IntoIterator<Item = bool>) -> u64 {
    bs.into_iter().take(64).enumerate().fold(0, |n, (i, b)| n | (b as u64) << i)
}

pub fn to_bytes(w: &W) -> [u8; 32] {
    let mut out = [0; 32];
    for (i, limb) in w.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&limb.to_le_bytes());
    }
    out
}

/// Up to 32 bytes, padded with zeros.
pub fn from_bytes(b: &[u8]) -> W {
    let mut p = [0u8; 32];
    p[..b.len()].copy_from_slice(b);
    std::array::from_fn(|i| u64::from_le_bytes(p[8 * i..8 * i + 8].try_into().unwrap()))
}

/// A byte string as words: its length, then 32 bytes a word (Section 8).
pub fn words_of(y: &[u8]) -> Vec<W> {
    std::iter::once(num(y.len() as u64)).chain(y.chunks(32).map(from_bytes)).collect()
}

pub fn hex(w: &W) -> String {
    to_bytes(w).iter().map(|b| format!("{b:02x}")).collect()
}

pub fn limbs_to_bytes(l: &[u64]) -> Vec<u8> {
    l.iter().flat_map(|x| x.to_le_bytes()).collect()
}

/// A hasher for sets of words that are already hash outputs: the XOR of the limbs.
#[derive(Default, Clone, Copy)]
pub struct Limbs(u64);
impl std::hash::Hasher for Limbs {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for c in bytes.chunks(8) {
            let mut p = [0u8; 8];
            p[..c.len()].copy_from_slice(c);
            self.0 ^= u64::from_le_bytes(p);
        }
    }
}
pub type Build = std::hash::BuildHasherDefault<Limbs>;
pub type WordSet = std::collections::HashSet<W, Build>;
pub type WordMap<T> = std::collections::HashMap<W, T, Build>;
