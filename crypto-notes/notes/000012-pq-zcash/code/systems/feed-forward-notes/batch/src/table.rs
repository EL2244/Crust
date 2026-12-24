//! The table, its folds, the tree over its rows and private sketches (Lemma 6).

use crate::field::*;
use crate::oracle::*;
use crate::params::*;
use crate::relation::Challenges;
use rayon::prelude::*;

/// (chi, Z)
pub type Row = [L; 6];

/// All rows. Those of one batch share their chi, which is stored once.
#[derive(Default, Clone)]
pub struct Table {
    pub z: Vec<[L; 3]>,
    pub chi_of: Vec<u32>,
    pub chi: Vec<[L; 3]>,
}

impl Table {
    pub fn len(&self) -> usize {
        self.z.len()
    }
    /// Row i of the prefix of len rows, padded with zero rows.
    pub fn row(&self, i: usize, len: usize) -> Row {
        if i >= len {
            return [ZERO; 6];
        }
        let (c, z) = (self.chi[self.chi_of[i] as usize], self.z[i]);
        [c[0], c[1], c[2], z[0], z[1], z[2]]
    }
    pub fn push(&mut self, r: &Row) {
        let chi = [r[0], r[1], r[2]];
        if self.chi.last() != Some(&chi) {
            self.chi.push(chi);
        }
        self.chi_of.push(self.chi.len() as u32 - 1);
        self.z.push([r[3], r[4], r[5]]);
    }
    /// The aggregator's pass: F_J for a prefix.
    pub fn fold(&self, p: &Params, ch: &Challenges, len: usize) -> Vec<L> {
        let weights = ch.fold_weights(p);
        let on_z: Vec<[L; 3]> = weights.iter().map(|w| [*w * ch.rho0[3], *w * ch.rho0[4], *w * ch.rho0[5]]).collect();
        let on_chi: Vec<L> = self.chi.par_iter().map(|c| dot(c, &ch.rho0)).collect();
        let entry = |x: usize| {
            let (mut s, first) = (SumL::default(), x * p.block());
            for i in first..len.min(first + p.block()) {
                let (z, w) = (&self.z[i], &on_z[i - first]);
                s.mac(z[0], w[0]);
                s.mac(z[1], w[1]);
                s.mac(z[2], w[2]);
                s.mac(on_chi[self.chi_of[i] as usize], weights[i - first]);
            }
            s.value()
        };
        (0..1usize << p.top_bits).into_par_iter().map(entry).collect()
    }
}

/// The root rt_{-1} of the tree of depth 64 over the rows, kept up to date as rows arrive.
#[derive(Clone)]
pub struct Frontier {
    len: u64,
    /// the root of the last complete left subtree at each level
    left: [Digest; 64],
    /// the root of a subtree of zero rows at each level
    empty: [Digest; 64],
}

impl Frontier {
    pub fn new(table: &Table) -> Frontier {
        let mut empty = [row_digests(&[[ZERO; 6]])[0]; 64];
        for l in 1..64 {
            empty[l] = Name::Rows.node(l, &empty[l - 1], &empty[l - 1]);
        }
        let mut f = Frontier { len: 0, left: [NO_DIGEST; 64], empty };
        let rows = |a: usize, b: usize| (a..b).map(|i| table.row(i, b)).collect::<Vec<_>>();
        let subtree = |c: usize| Tree::new(Name::Rows, row_digests(&rows(c << 12, (c + 1) << 12))).root();
        let whole = table.len() >> 12;
        for root in (0..whole).into_par_iter().map(subtree).collect::<Vec<_>>() {
            f.push(12, root);
        }
        f.append(&rows(whole << 12, table.len()));
        f
    }
    /// Adds a complete subtree of 2^level rows.
    fn push(&mut self, mut level: usize, mut node: Digest) {
        let added = 1 << level;
        while self.len >> level & 1 == 1 {
            node = Name::Rows.node(level + 1, &self.left[level], &node);
            level += 1;
        }
        self.left[level] = node;
        self.len += added;
    }
    pub fn append(&mut self, rows: &[Row]) {
        row_digests(rows).into_iter().for_each(|d| self.push(0, d));
    }
    pub fn root(&self) -> Digest {
        (0..64).fold(self.empty[0], |node, l| match self.len >> l & 1 {
            1 => Name::Rows.node(l + 1, &self.left[l], &node),
            _ => Name::Rows.node(l + 1, &node, &self.empty[l]),
        })
    }
}

/// A secret combination of the blocks of 2^log_len rows, with the rows that arrived lately, so
/// that it serves every recent prefix.
#[derive(Clone)]
pub struct Sketch {
    log_len: usize,
    secret: Vec<L>,
    sum: Vec<Row>,
    len: usize,
    recent: Vec<Row>,
}

impl Sketch {
    pub fn new(seed: &Digest, log_len: usize, log_rows: usize, table: &Table) -> Sketch {
        let (secret, len) = (coins(seed).exts(1 << (log_rows - log_len)), table.len());
        let mut sum = vec![[ZERO; 6]; 1 << log_len];
        sum.par_chunks_mut(64).enumerate().for_each(|(b, out)| {
            let mut s = [[SumL::default(); 6]; 64];
            for h in 0..len.div_ceil(1 << log_len) {
                for j in 0..64 {
                    let r = table.row((h << log_len) + 64 * b + j, len);
                    (0..6).for_each(|c| s[j][c].mac(r[c], secret[h]));
                }
            }
            (0..64).for_each(|j| out[j] = s[j].map(|x| x.value()));
        });
        Sketch { log_len, secret, sum, len, recent: vec![] }
    }
    pub fn room(&self) -> usize {
        self.sum.len() * self.secret.len() - self.len
    }
    pub fn bytes(&self) -> (usize, usize) {
        (96 * self.sum.len(), 16 * self.secret.len())
    }
    /// Adds rows, and forgets the recent rows below index keep_from.
    pub fn append(&mut self, rows: &[Row], keep_from: usize) {
        for r in rows {
            let (hi, lo) = (self.len >> self.log_len, self.len & ((1 << self.log_len) - 1));
            (0..6).for_each(|c| self.sum[lo][c] += r[c] * self.secret[hi]);
            self.len += 1;
        }
        self.recent.extend(rows);
        self.recent.drain(..self.recent.len().saturating_sub(self.len - keep_from));
    }
    /// Folds the sketch of a prefix: one entry for each block of the shape within the sketch.
    pub fn fold(&self, p: &Params, ch: &Challenges, prefix: usize) -> Vec<L> {
        let weights = ch.fold_weights(p);
        let on_row: Vec<L> = weights.iter().flat_map(|w| ch.rho0.map(|x| *w * x)).collect();
        let mut folded: Vec<L> = self.sum.chunks(p.block()).map(|b| dot(b.as_flattened(), &on_row)).collect();
        for i in prefix..self.len {
            let (row, lo) = (&self.recent[self.recent.len() + i - self.len], i & ((1 << self.log_len) - 1));
            folded[lo / p.block()] -= dot(row, &ch.rho0) * weights[lo % p.block()] * self.secret[i >> self.log_len];
        }
        folded
    }
    /// Is claim the contraction of F_J at r? With r empty, the claim is F_J itself.
    pub fn accepts(&self, folded: &[L], r: &[L], claim: &[L]) -> bool {
        let expected = contract(folded, r);
        let mut sums = vec![SumL::default(); expected.len()];
        for (part, s) in claim.chunks(expected.len()).zip(&self.secret) {
            part.iter().zip(&mut sums).for_each(|(x, sum)| sum.mac(*x, *s));
        }
        claim.len() == expected.len() * self.secret.len() && sums.iter().zip(&expected).all(|(s, e)| s.value() == *e)
    }
}
