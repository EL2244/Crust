//! The opening: where its queries fall, and its verifier in the inner format (moraine-tree.md, section 2).
use super::hash::ARITY;
use super::hash::dom;
use super::params::FIELD;
use super::params::Level;
use super::params::Params;
use super::params::index_width;
#[cfg(all(feature = "wide", not(feature = "small")))]
mod steps;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub use steps::*;
#[cfg(all(feature = "wide", not(feature = "small")))]
mod check;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub use check::*;

/// The domains of rows and nodes.
pub const DOMS: [u64; 2] = [dom::LEAF, dom::NODE];

/// `rev_f(j)`.
pub fn rev(j: usize, f: usize) -> usize {
    if f == 0 { 0 } else { j.reverse_bits() >> (usize::BITS as usize - f) }
}
/// A cap in the order sent from the order of indices, and back.
pub fn cap_order<T: Clone>(cap: &[T]) -> Vec<T> {
    let (b, g) = (cap.len().trailing_zeros() as usize, ARITY.trailing_zeros() as usize);
    if b <= g {
        return cap.to_vec();
    }
    (0..cap.len()).map(|i| cap[rev(i >> g, b - g) << g | i & (ARITY - 1)].clone()).collect()
}

/// The rows that a level queries in the inner format.
pub fn queries(l: &Level, depth: usize, words: &[u64]) -> Vec<usize> {
    let mut xs = Vec::with_capacity(l.queries());
    let w = index_width(l.queries());
    assert_eq!(words.len(), w);
    for &f in &l.fam {
        for j in 0..1usize << f {
            let q = xs.len();
            let field = (words[q % w] >> (FIELD * (q / w))) as usize;
            xs.push(field & ((1 << (depth - f)) - 1) | (rev(j, f)) << (depth - f));
        }
    }
    xs
}

/// The rows that level `i` queries in the proof's format.
pub fn positions(p: &Params, i: usize, words: &[u64]) -> Vec<usize> {
    let (l, depth, w) = (&p.levels[i], p.depth(i), words.len());
    if p.keyed_class().is_none() {
        return queries(l, depth, words);
    }
    assert_eq!(w, p.index_words(i));
    (0..l.queries())
        .map(|q| {
            let field = (words[q % w] >> (32 * (q / w))) as usize;
            field & ((1 << depth) - 1)
        })
        .collect()
}

/// Entries in one block of a sparse weight.
pub const BLOCK: usize = 512;
