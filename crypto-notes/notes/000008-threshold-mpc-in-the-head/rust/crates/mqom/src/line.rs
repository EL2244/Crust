//! From the streams of the leaves to lines (Algorithm 11), and from lines to answers (Algorithm 5).
//!
//! Every function here is linear over GF(2) in its secret arguments, so it also applies to shares.

use crate::equations::interleave;
use crate::field::embed_all;
use crate::{Params, VARIABLES, blocks};
use tf_core::Gf128;

/// One stream, or a sum of streams.
pub type Stream = [Gf128; 3];

/// The evaluation point of leaf `i`, whose bits are the Gray code of `i`.
pub fn point(i: usize) -> u16 {
    (i ^ i >> 1) as u16
}

#[inline(always)]
fn add(a: Stream, b: Stream) -> Stream {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]]
}

/// Entry `b` is the sum of the streams whose [`point`] has bit `b` set. The last is the sum of all.
pub fn fold(params: &Params, streams: &[Stream]) -> Vec<Stream> {
    let (mut folds, mut prefix) = (vec![[Gf128::ZERO; 3]; params.depth], [Gf128::ZERO; 3]);
    for i in 0..streams.len() {
        // Bit b is set on intervals of i. Each end of an interval adds the sum of all streams so far.
        prefix = add(prefix, streams[i]);
        let bit = ((i + 1).trailing_zeros() as usize).min(params.depth - 1);
        folds[bit] = add(folds[bit], prefix);
    }
    folds.push(prefix);
    folds
}

/// The elements of GF(16) in two blocks, in the extension field.
pub(crate) fn embed_key(low: Gf128, high: Gf128) -> Vec<u16> {
    let mut bytes = Vec::with_capacity(32);
    blocks::append(&mut bytes, &[low, high]);
    embed_all(&bytes)
}

/// The coefficients that the leaves of one tree determine.
pub struct Line {
    /// The sum of the shares of the key, in two halves.
    pub key_sum: [Gf128; 2],
    /// The constant term of the line through the key.
    pub x0: [u16; VARIABLES],
    /// The constant and the linear term of the mask.
    pub u: [Gf128; 2],
}

impl Line {
    /// The line, given the result of [`fold`].
    pub fn new(params: &Params, folds: &[Stream]) -> Self {
        let bits = folds.len() - 1;
        let (mut x0, mut u0) = ([0; VARIABLES], Gf128::ZERO);
        for bit in 0..bits {
            let fold = folds[bit];
            params.field.add_products(&mut x0, &[1 << bit; VARIABLES], &embed_key(fold[0], fold[1]));
            u0 ^= scale(params, 1 << bit, fold[2]);
        }
        let all = folds[bits];
        Self { key_sum: [all[0], all[1]], x0, u: [u0, all[2]] }
    }
}

/// The lines of consecutive trees: the second half of each sum of key shares, the vectors `x0` encoded
/// in the layout of [`Vectors`](crate::equations::Vectors), and both terms of each mask.
pub fn of_trees(params: &Params, streams: &[Stream]) -> (Vec<Gf128>, Vec<u8>, Vec<Gf128>) {
    let (leaves, trees) = (params.leaves(), streams.len() / params.leaves());
    let (mut key_sums, mut x0, mut u) =
        (Vec::with_capacity(trees), Vec::with_capacity(trees), Vec::with_capacity(2 * trees));
    for e in 0..trees {
        let line = Line::new(params, &fold(params, &streams[e * leaves..(e + 1) * leaves]));
        key_sums.push(line.key_sum[1]);
        x0.push(line.x0);
        u.extend_from_slice(&line.u);
    }
    (key_sums, params.field.serialize(&interleave(&x0)), u)
}

/// Multiplies each field element in `vector` by `factor`.
pub fn scale(params: &Params, factor: u16, vector: Gf128) -> Gf128 {
    let mut elements = params.field.parse(&vector.to_bytes());
    for i in 0..elements.len() {
        elements[i] = params.field.mul(factor, elements[i]);
    }
    pack(params, &elements)
}

/// The product of a batching matrix with `z`, which has one entry for each equation.
pub fn batch(params: &Params, matrix: &[u16], z: &[u16]) -> Gf128 {
    let (mut elements, columns) = (vec![0; params.eta()], params.equations());
    for i in 0..elements.len() {
        elements[i] = params.field.dot(&matrix[i * columns..(i + 1) * columns], z);
    }
    pack(params, &elements)
}

fn pack(params: &Params, elements: &[u16]) -> Gf128 {
    let (mut sum, bits) = (0, params.field.bits());
    for i in 0..elements.len() {
        sum |= u128::from(elements[i]) << (bits * i);
    }
    Gf128::new(sum)
}
