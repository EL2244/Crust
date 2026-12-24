//! The portable kernel, in plain loops with no branch on a value. It serves all work on shares in the small
//! ring (opening::Ring and the nonce reader) in every build, and the evaluator on processors with no wide kernel.
//!
//! Sums of words take wrapping calls, so that no test of overflow branches on a share. Residues are below
//! 2^30, so no such sum wraps.
use super::*;

pub struct Portable {
    odd: Vec<usize>,
    p: u32,
    /// The inverse of p modulo 2^32, and 2^32 modulo p.
    inverse: u32,
    r: u32,
    /// It fills the place of a fourth word, so that no byte is unset.
    #[cfg(not(lean))]
    _fill: u32,
    inverse_row: u64,
    twiddles: Vec<(u32, u32)>,
    inverse_twiddles: Vec<(u32, u32)>,
    matrices: Vec<Vec<u32>>,
    inverse_matrices: Vec<Vec<u32>>,
}

const BLOCK: usize = 64;

/// From [0, 2m) to [0, m).
#[inline(always)]
fn reduce(a: u32, m: u32) -> u32 {
    a.min(a.wrapping_sub(m))
}

/// A value below 2^32 (p + 1) that equals a modulo p, for r = 2^32 modulo p.
#[inline(always)]
fn fold(a: u64, r: u32) -> u64 {
    (a & 0xffff_ffff).wrapping_add((a >> 32).wrapping_mul(r as u64))
}

/// A factor with floor(2^32 w / p), as Shoup's product takes it.
fn factor(w: u64, p: u64) -> (u32, u32) {
    (w as u32, ((w << 32) / p) as u32)
}

#[inline(always)]
fn shoup(a: u32, w: (u32, u32), p: u32) -> u32 {
    let q = ((a as u64 * w.1 as u64) >> 32) as u32;
    reduce(a.wrapping_mul(w.0).wrapping_sub(q.wrapping_mul(p)), p)
}

/// x / 2^32 modulo p, for x below 2^33 p.
#[inline(always)]
fn montgomery(x: u64, p: u32, inverse: u32) -> u32 {
    let high = ((x as u32).wrapping_mul(inverse) as u64 * p as u64) >> 32;
    reduce(reduce(((x >> 32) as u32).wrapping_sub(high as u32).wrapping_add(p), 2 * p), p)
}

/// A folded sum and eight products of residues stay below 2^64.
#[inline(always)]
fn accumulate(sums: &mut [u64; BLOCK], a: &[u32], k: u32) {
    assert!(a.len() <= BLOCK);
    for t in 0..a.len() {
        sums[t] = sums[t].wrapping_add((a[t] as u64).wrapping_mul(k as u64));
    }
}

#[inline(always)]
fn fold_all(sums: &mut [u64; BLOCK], r: u32) {
    for t in 0..BLOCK {
        sums[t] = fold(sums[t], r);
    }
}

#[inline(always)]
fn finish(out: &mut [u32], sums: &[u64; BLOCK], p: u32, inverse: u32, r: u32) {
    assert!(out.len() <= BLOCK);
    for t in 0..out.len() {
        out[t] = montgomery(fold(sums[t], r), p, inverse);
    }
}

/// The terms of a sum: term j is the vector first + j step, from the word at on.
struct Terms {
    first: usize,
    step: usize,
    at: usize,
}

fn factors(w: &[u64], p: u64) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    for i in 0..w.len() {
        out.push(factor(w[i], p));
    }
    out
}

/// Each value times 2^32 modulo p.
fn lifted(k: &[u64], p: u64) -> Vec<u32> {
    let mut out = Vec::new();
    for i in 0..k.len() {
        out.push(mulm(k[i], 1 << 32, p) as u32);
    }
    out
}

fn lifted_matrices(matrices: &[Vec<u64>], p: u64) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    for f in 0..matrices.len() {
        out.push(lifted(&matrices[f], p));
    }
    out
}

#[inline(always)]
fn forward_block(low: &mut [u32], high: &mut [u32], w: (u32, u32), p: u32) {
    assert!(low.len() == high.len());
    for j in 0..low.len() {
        let (u, z) = (low[j], shoup(high[j], w, p));
        low[j] = reduce(u.wrapping_add(z), p);
        high[j] = reduce(u.wrapping_add(p).wrapping_sub(z), p);
    }
}

#[inline(always)]
fn inverse_block(low: &mut [u32], high: &mut [u32], w: (u32, u32), p: u32) {
    assert!(low.len() == high.len());
    for j in 0..low.len() {
        let (u, v) = (low[j], high[j]);
        low[j] = reduce(u.wrapping_add(v), p);
        high[j] = shoup(u.wrapping_add(p).wrapping_sub(v), w, p);
    }
}

fn scale(a: &mut [u32], w: (u32, u32), p: u32) {
    for i in 0..a.len() {
        a[i] = shoup(a[i], w, p);
    }
}

impl Portable {
    /// One layer of butterflies, on blocks of 2 half words.
    #[inline(always)]
    fn forward_layer(&self, row: &mut [u32], half: usize, blocks: usize) {
        for block in 0..blocks {
            let (low, high) = row[block * (2 * half)..(block + 1) * (2 * half)].split_at_mut(half);
            forward_block(low, high, self.twiddles[blocks + block], self.p);
        }
    }

    #[inline(always)]
    fn inverse_layer(&self, row: &mut [u32], half: usize, blocks: usize) {
        for block in 0..blocks {
            let (low, high) = row[block * (2 * half)..(block + 1) * (2 * half)].split_at_mut(half);
            inverse_block(low, high, self.inverse_twiddles[blocks + block], self.p);
        }
    }

    /// The layers are written out, so that the compiler knows the size of each block and tests no index.
    fn forward_row(&self, row: &mut [u32]) {
        assert!(row.len() == ROW && self.twiddles.len() == ROW);
        self.forward_layer(row, 128, 1);
        self.forward_layer(row, 64, 2);
        self.forward_layer(row, 32, 4);
        self.forward_layer(row, 16, 8);
        self.forward_layer(row, 8, 16);
        self.forward_layer(row, 4, 32);
        self.forward_layer(row, 2, 64);
        self.forward_layer(row, 1, 128);
    }

    fn inverse_row(&self, row: &mut [u32]) {
        assert!(row.len() == ROW && self.inverse_twiddles.len() == ROW);
        self.inverse_layer(row, 1, 128);
        self.inverse_layer(row, 2, 64);
        self.inverse_layer(row, 4, 32);
        self.inverse_layer(row, 8, 16);
        self.inverse_layer(row, 16, 8);
        self.inverse_layer(row, 32, 4);
        self.inverse_layer(row, 64, 2);
        self.inverse_layer(row, 128, 1);
    }

    #[inline(always)]
    fn dot_block(&self, out: &mut [u32], a: &[Words], terms: &Terms, done: usize, k: &[u32]) {
        let mut sums = [0u64; BLOCK];
        for j in 0..k.len() {
            let at = terms.at + done;
            accumulate(&mut sums, &a[terms.first + j * terms.step][at..at + out.len()], k[j]);
            if j % 8 == 7 {
                fold_all(&mut sums, self.r);
            }
        }
        finish(out, &sums, self.p, self.inverse, self.r);
    }

    /// As dot, on vectors that need no list of borrowed slices.
    fn dot_terms(&self, out: &mut [u32], a: &[Words], terms: &Terms, k: &[u32]) {
        let mut done = 0;
        while done < out.len() {
            let end = done + BLOCK.min(out.len() - done);
            self.dot_block(&mut out[done..end], a, terms, done, k);
            done = end;
        }
    }

    /// Applies a matrix of d rows along the index of one odd prime, whose step is stride rows.
    fn axis(&self, a: &mut [u32], stride: usize, d: usize, matrix: &[u32]) {
        let mut copy = Vec::new();
        for row in 0..a.len() / ROW {
            copy.push(Zeroizing::new(a[row * ROW..(row + 1) * ROW].to_vec()));
        }
        for row in 0..a.len() / ROW {
            let j = row / stride % d;
            let terms = Terms { first: row - j * stride, step: stride, at: 0 };
            self.dot_terms(&mut a[row * ROW..(row + 1) * ROW], &copy, &terms, &matrix[j * d..(j + 1) * d]);
        }
    }

    fn odd_part(&self, a: &mut [u32], matrices: &[Vec<u32>]) {
        let mut stride = a.len() / ROW;
        for f in 0..self.odd.len() {
            let d = self.odd[f] - 1;
            stride /= d;
            self.axis(a, stride, d, &matrices[f]);
        }
    }
}

impl Portable {
    pub fn new(odd: &[usize], p: u64) -> Self {
        let t = Tables::new(odd, p);
        Self {
            odd: odd.to_vec(),
            p: p as u32,
            inverse: inverse_word(p as u32),
            r: ((1 << 32) % p) as u32,
            #[cfg(not(lean))]
            _fill: Default::default(),
            inverse_row: t.inverse_row,
            twiddles: factors(&t.twiddles, p),
            inverse_twiddles: factors(&t.inverse_twiddles, p),
            matrices: lifted_matrices(&t.forward, p),
            inverse_matrices: lifted_matrices(&t.inverse, p),
        }
    }

    pub fn p(&self) -> u64 {
        self.p as u64
    }

    pub fn r(&self) -> u64 {
        self.r as u64
    }

    pub fn ntt(&self, a: &mut [u32]) {
        for row in 0..a.len() / ROW {
            self.forward_row(&mut a[row * ROW..(row + 1) * ROW]);
        }
        self.odd_part(a, &self.matrices);
    }

    pub fn intt(&self, a: &mut [u32], k: u64) {
        self.odd_part(a, &self.inverse_matrices);
        for row in 0..a.len() / ROW {
            self.inverse_row(&mut a[row * ROW..(row + 1) * ROW]);
        }
        self.smul(a, mulm(k % self.p(), self.inverse_row, self.p()));
    }

    pub fn mul(&self, out: &mut [u32], a: &[u32], b: &[u32]) {
        assert!(a.len() >= out.len() && b.len() >= out.len());
        for i in 0..out.len() {
            out[i] = montgomery(a[i] as u64 * b[i] as u64, self.p, self.inverse);
        }
    }

    pub fn mac(&self, out: &mut [u32], a: &[u32], b: &[u32]) {
        assert!(a.len() >= out.len() && b.len() >= out.len());
        for i in 0..out.len() {
            let term = montgomery(a[i] as u64 * b[i] as u64, self.p, self.inverse);
            out[i] = reduce(out[i].wrapping_add(term), self.p);
        }
    }

    pub fn smul(&self, a: &mut [u32], k: u64) {
        scale(a, factor(k % self.p(), self.p()), self.p);
    }

    /// One block of lincomb_strided, from the word done on.
    #[inline(always)]
    fn strided_block(&self, out: &mut [u32], a: &[u32], stride: usize, done: usize, k: &[u32]) {
        let mut sums = [0u64; BLOCK];
        for j in 0..k.len() {
            let at = j * stride + done;
            accumulate(&mut sums, &a[at..at + out.len()], k[j]);
            if j % 8 == 7 {
                fold_all(&mut sums, self.r);
            }
        }
        finish(out, &sums, self.p, self.inverse, self.r);
    }

    /// out = the sum of k_j a_j, where a_j starts at word j stride of a.
    pub fn lincomb_strided(&self, out: &mut [u32], a: &[u32], stride: usize, k: &[u64]) {
        let (k, mut done) = (lifted(k, self.p()), 0);
        while done < out.len() {
            let end = done + BLOCK.min(out.len() - done);
            self.strided_block(&mut out[done..end], a, stride, done, &k);
            done = end;
        }
    }

    pub fn lincomb_at(&self, out: &mut [u32], a: &[Words], at: usize, k: &[u64]) {
        assert!(k.len() == a.len() && a.len() <= 128);
        self.dot_terms(out, a, &Terms { first: 0, step: 1, at }, &lifted(k, self.p()));
    }

    pub fn add(&self, a: &mut [u32], b: &[u32]) {
        assert!(b.len() >= a.len());
        for i in 0..a.len() {
            a[i] = reduce(a[i].wrapping_add(b[i]), self.p);
        }
    }

    pub fn sub(&self, a: &mut [u32], b: &[u32]) {
        assert!(b.len() >= a.len());
        for i in 0..a.len() {
            a[i] = reduce(a[i].wrapping_add(self.p).wrapping_sub(b[i]), self.p);
        }
    }
}
