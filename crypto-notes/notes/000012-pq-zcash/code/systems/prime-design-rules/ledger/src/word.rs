//! Words (W1): 32 bytes, held as the four little-endian limbs that the circuits hash.
pub use prime_rows::gadgets::{Dg as Word, ELAST, MAXV as MAX, Z as ZERO};

/// The word of 32 bytes 0xff, which closes an epoch tree.
pub const ONES: Word = [u64::MAX; 4];

pub fn to_bytes(w: &Word) -> [u8; 32] {
    let mut b = [0; 32];
    for (chunk, limb) in b.chunks_mut(8).zip(w) {
        chunk.copy_from_slice(&limb.to_le_bytes());
    }
    b
}

pub fn from_bytes(b: &[u8; 32]) -> Word {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

/// An integer as a word.
pub fn int(n: u64) -> Word {
    [n, 0, 0, 0]
}

/// Sort key for byte order, the order of lists on the wire and in names.
pub fn byte_key(w: &Word) -> [u64; 4] {
    w.map(u64::swap_bytes)
}

/// Sort key for the order of little-endian integers, the order of epoch trees.
pub fn integer_key(w: &Word) -> [u64; 4] {
    [w[3], w[2], w[1], w[0]]
}

/// The words in byte order.
pub fn sorted(mut l: Vec<Word>) -> Vec<Word> {
    l.sort_unstable_by_key(byte_key);
    l
}

/// Whether the words ascend strictly in byte order.
pub fn ascending(l: &[Word]) -> bool {
    l.windows(2).all(|p| byte_key(&p[0]) < byte_key(&p[1]))
}

/// Whether no item repeats.
pub fn distinct<T: Eq + std::hash::Hash>(items: impl IntoIterator<Item = T>) -> bool {
    let mut seen = std::collections::HashSet::new();
    items.into_iter().all(|x| seen.insert(x))
}

pub fn hex(w: &Word) -> String {
    to_bytes(w).iter().map(|b| format!("{b:02x}")).collect()
}
