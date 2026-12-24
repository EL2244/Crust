//! The parts of an aggregate's bytes.

use crate::api::refusal::Refusal;
use alloc::vec::Vec;

/// The depth byte, the bitmap and the words after them.
pub(crate) struct Parts<'a> {
    pub(crate) depth: u8,
    pub(crate) bitmap: &'a [u8],
    pub(crate) words: &'a [u8],
}

/// Cuts the bytes after the system byte. Length if they pass max_len or do not end in whole words.
pub(crate) fn split(b: &[u8], with_depth: bool, n: usize, max_len: usize) -> Result<Parts<'_>, Refusal> {
    if b.len() > max_len {
        return Err(Refusal::Length);
    }
    let (depth, rest) = if with_depth {
        let (d, r) = b.split_first().ok_or(Refusal::Length)?;
        (*d, r)
    } else {
        (0, b)
    };
    let nb = n.div_ceil(8);
    if rest.len() < nb || !(rest.len() - nb).is_multiple_of(8) {
        return Err(Refusal::Length);
    }
    let (bitmap, words) = rest.split_at(nb);
    Ok(Parts { depth, bitmap, words })
}

/// The bitmap as words with its weight. Bitmap if a bit from n on is set, or no bit.
pub(crate) fn bits(bitmap: &[u8], n: usize, words: usize) -> Result<(Vec<u64>, usize), Refusal> {
    let out = spread(bitmap, n, words)?;
    let s = ones(&out);
    if s == 0 {
        return Err(Refusal::Bitmap);
    }
    Ok((out, s))
}
/// The bitmap as words, if no bit from n on is set.
fn spread(bitmap: &[u8], n: usize, words: usize) -> Result<Vec<u64>, Refusal> {
    let mut out = alloc::vec![0u64; words];
    for i in 0..bitmap.len() {
        let (x, lo) = (bitmap[i], 8 * i);
        let keep = if lo + 8 <= n { 0xff } else { (1u16 << n.saturating_sub(lo)) as u8 - 1 };
        if x & !keep != 0 {
            return Err(Refusal::Bitmap);
        }
        if i / 8 < words {
            out[i / 8] |= u64::from(x) << (8 * (i % 8))
        }
    }
    Ok(out)
}
/// The count of set bits.
pub(crate) fn ones(words: &[u64]) -> usize {
    let mut s = 0;
    for i in 0..words.len() {
        s += words[i].count_ones() as usize
    }
    s
}

/// The first ed (nv + 1) words and the rest. Proof if there are fewer.
pub(crate) fn acc_and_proof(words: &[u8], ed: usize, nv: usize) -> Result<(Vec<u64>, Vec<u64>), Refusal> {
    let w = crate::whole_words(words);
    let na = ed * (nv + 1);
    if w.len() < na {
        return Err(Refusal::Proof(crate::Error::Length));
    }
    let (acc, proof) = w.split_at(na);
    Ok((acc.to_vec(), proof.to_vec()))
}
