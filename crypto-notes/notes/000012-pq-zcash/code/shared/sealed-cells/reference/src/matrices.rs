//! A circuit's matrices as plain lists, and the four hints as sums taken entry by entry (G.8).
use crate::{block, field::*};

/// One entry of glue matrix number `matrix`: the coefficient of word `column` = 256 block + word in row `row`.
#[derive(Clone, Copy)]
pub struct Entry { pub matrix: u8, pub row: u32, pub column: u32, pub coefficient: F }
#[derive(Clone, Default)]
pub struct Matrices {
    pub glue: Vec<Entry>,
    /// Row r stands for the rows 2^kb r + c, with its columns in blocks from tb up moved by c blocks.
    pub copied: Vec<Entry>, pub kb: usize, pub tb: usize,
    pub region: Option<crate::region::Text>,
}

impl Matrices {
    /// Every entry of the glue, with the copies written out.
    pub fn entries(&self) -> impl Iterator<Item = Entry> + '_ { self.glue.iter().copied().chain((0..1 << self.kb).flat_map(|c| self.copy(c))) }
    fn copy(&self, c: u32) -> impl Iterator<Item = Entry> + '_ {
        self.copied.iter().map(move |e| Entry { row: e.row << self.kb | c, column: e.column + if e.column as usize / 256 >= self.tb { 256 * c } else { 0 }, ..*e })
    }
    /// The sum over the entries, weighted by tables for the matrix, the row, the word and the block.
    pub fn glue_at(&self, factors: &[F], rows: &[F], words: &[F], blocks: &[F]) -> F {
        let term = |x: Entry| factors[x.matrix as usize] * rows[x.row as usize] * x.coefficient * words[x.column as usize % 256] * blocks[x.column as usize / 256];
        self.glue.iter().copied().map(term).sum::<F>() + parallel(1 << self.kb, |c| self.copy(c as u32).map(term).sum::<F>()).into_iter().sum::<F>()
    }
}

/// M = (Lag(z) x eq(xz_0..7))^T (alpha A + alpha^2 B + C), indexed like the bits of a block.
pub fn block_weights(z: F, xz: &[F], alpha: F) -> Vec<F> {
    let (lag, ew, c) = (lagrange(z), eq_table(&xz[..8]), [alpha, alpha * alpha, F::ONE]);
    let mut m = vec![F::ZERO; 1 << 14];
    for (r, forms) in block::constraints().iter().enumerate() {
        let u = lag[r / 256] * ew[r % 256];
        for (f, c) in forms.iter().zip(c) { if !f.is_empty() { let w = u * c; for y in f { m[*y as usize] += w; } } }
    }
    m
}
pub fn v1(z: F, xz: &[F], alpha: F, rl: &[F], sums: &[F]) -> F {
    let (m, e) = (block_weights(z, xz, alpha), eq_table(rl));
    m.chunks(256).zip(sums).map(|(row, s)| inner(row, &e) * *s).sum()
}
/// The glue's weight on each word, without the challenges of L1.
pub fn glue_weights(m: &Matrices, factors: &[F; 32], xg: &[F], nb: usize) -> Vec<F> {
    let (e, mut w) = (eq_table(xg), vec![F::ZERO; 256 << nb]);
    for x in m.entries() { w[x.column as usize] += factors[x.matrix as usize] * e[x.row as usize] * x.coefficient; }
    w
}
/// `point`: eight coordinates for the word, then those of the block.
pub fn v2(m: &Matrices, factors: &[F; 32], xg: &[F], point: &[F]) -> F {
    m.glue_at(factors, &eq_table(xg), &eq_table(&point[..8]), &eq_table(&point[8..]))
}
