//! The sums of the Boolean half over long tables, one element at a time.
#[cfg(not(feature = "gf192"))]
use crate::e::Acc;
use crate::e::E;
#[cfg(not(feature = "gf192"))]
use crate::e::eq_table;
use alloc::vec::Vec;

/// Entry d is `(1 + x) t[d] + x t[(d + by) mod 64]`.
fn turned(t: &[E], x: E, by: usize) -> Vec<E> {
    let mut out = Vec::with_capacity(64);
    for d in 0..64 {
        out.push(t[d] + x * (t[d] + t[(d + by) % 64]))
    }
    out
}
/// The table `Cr_p`: entry d is the sum over b of eq(p, b) `s[(b + d) mod 64]`.
pub fn correlate(p: &[E], s: &[E]) -> Vec<E> {
    let mut t = s.to_vec();
    for k in 0..p.len() {
        t = turned(&t, p[k], 1 << k)
    }
    t
}

/// The four bytes from `at` on as an integer, lowest first.
fn four(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}
/// The sum over i < 8 of `weights[i]` times word i of mu.
#[cfg(not(feature = "gf192"))]
fn mu_words(mu: &[u8; 64], weights: &[E]) -> E {
    let mut sum = Acc::default();
    for i in 0..8 {
        let word = four(mu, 8 * i) as u64 | (four(mu, 8 * i + 4) as u64) << 32;
        sum.add_prod_k(weights[i], word)
    }
    sum.reduce()
}
/// Computes link 1's value, the sum over slots j of eq(cs, j) times the sum over i < 8 of eq(cw, i) mu_j`[i]`.
///
/// The 16 words from `MU_AT` hold mu in words 0 to 7 of each signer's slot, and words 8 to 15 are zero.
#[cfg(not(feature = "gf192"))]
pub fn mu_value(mu: &[[u8; 64]], slot: &[E], word: &[E]) -> E {
    let (slots, words, mut sum) = (eq_table(slot), eq_table(word), Acc::default());
    for j in 0..mu.len() {
        sum.add_prod(slots[j], mu_words(&mu[j], &words))
    }
    sum.reduce()
}

/// Integer i of a file, and zero past its end.
fn integer(file: &[u8], i: usize) -> usize {
    if i < file.len() / 4 { four(file, 4 * i) as usize } else { 0 }
}
/// Entry i of a list, and zero past its end.
fn or_zero(values: &[E], i: usize) -> E {
    if i < values.len() { values[i] } else { E::ZERO }
}
/// Adds the values of the nodes of one level, whose children stand from integer `at` on.
fn level(file: &[u8], at: usize, nodes: usize, x: E, values: &mut Vec<E>) {
    for i in 0..nodes {
        let low = or_zero(values, integer(file, at + 2 * i));
        let high = or_zero(values, integer(file, at + 2 * i + 1));
        values.push(low + x * (low + high))
    }
}
/// Returns the extension at `point` of the 0/1 table that `file` holds.
/// It returns on each file: a level that passes the end is left out, and a value that is not there reads as zero.
pub fn extension(file: &[u8], point: &[E]) -> E {
    let (levels, mut values) = (integer(file, 0), Vec::new());
    values.push(E::ZERO);
    values.push(E::ONE);
    let mut at = 2 * levels + 2;
    for l in 0..levels {
        let nodes = integer(file, 2 * l + 2);
        if at + 2 * nodes <= file.len() / 4 {
            level(file, at, nodes, or_zero(point, integer(file, 2 * l + 1)), &mut values);
            at += 2 * nodes
        }
    }
    or_zero(&values, integer(file, 2 * levels + 1))
}
