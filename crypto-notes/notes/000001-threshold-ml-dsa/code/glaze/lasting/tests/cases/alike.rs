//! The comparison of what two runs free.

/// Whether both lists of blocks hold the same words, but for addresses. One look at the span of the heap serves both.
pub fn alike(a: &[Vec<u8>], b: &[Vec<u8>]) -> bool {
    let both = [a, b].concat();
    let words = super::keep::words(&both);
    a.iter().map(Vec::len).eq(b.iter().map(Vec::len)) && words[..words.len() / 2] == words[words.len() / 2..]
}
