//! The weights of the bit constraints (W0), and their powers summed with gamma once Z and some variables are bound.
use crate::field::*;
use crate::simd::V;
use crate::wide::triple::PSI;

/// eq(r, .) over K
fn eq_k(r: &[u64]) -> Vec<u64> {
    let mut t = vec![1];
    for &x in r {
        let hi: Vec<u64> = t.iter().map(|&e| kmul(e, x)).collect();
        t.iter_mut().zip(&hi).for_each(|(e, h)| *e ^= h);
        t.extend(hi);
    }
    t
}

pub struct Weights {
    /// theta^(2^i)
    pub theta: Vec<F>,
    /// eq(theta_0..2, n) for the eight sums
    pub u: Vec<F>,
    /// the points of the eight sums, on g_6, u_0, g_10..13 and the tile
    points: Vec<Vec<u64>>,
    /// the tables of eq on (g_6, group), on u_0 and on the tile bits that are still free
    gate: Vec<Vec<[u64; 2]>>,
    unit: Vec<Vec<u64>>,
    tile: Vec<Vec<u64>>,
}
impl Weights {
    /// lt is the number of tile bits
    pub fn new(theta: F, kappa: &[u64], lt: usize) -> Weights {
        let theta: Vec<F> = std::iter::successors(Some(theta), |t| Some(t.sq())).take(20).collect();
        let points: Vec<Vec<u64>> = kappa.iter().map(|&k| (0..6 + lt).map(|i| kfrob(k, i)).collect()).collect();
        let gate = points.iter().map(|r| eq_k(&r[2..6]).iter().map(|&g| [g ^ kmul(g, r[0]), kmul(g, r[0])]).collect()).collect();
        let mut w = Weights { u: eq_table(&theta[..3], F::ONE), theta, points, gate, unit: vec![], tile: vec![] };
        w.free(0);
        w
    }
    /// The variables of W4 before round k are bound: tile bits first, then u_0.
    fn free(&mut self, k: usize) {
        let lt = self.points[0].len() - 6;
        self.tile = self.points.iter().map(|r| eq_k(&r[6 + k.min(lt)..])).collect();
        self.unit = self.points.iter().map(|r| eq_k(&r[1..1 + (k <= lt) as usize])).collect();
    }
    /// The weight in K of sum b at a tile, u_0 and group, for g_6 = 0, 1.
    #[inline]
    pub fn key(&self, b: usize, tile: usize, unit: usize, group: usize) -> [u64; 2] {
        let k = kmul(self.tile[b][tile], self.unit[b][unit]);
        self.gate[b][group].map(|g| kmul(k, g))
    }
    /// The factor of the j-th power on the points of the domain: eq(theta_5..12, delta) sum_n psi_n eq(theta_3,4, n), theta raised to 2^j.
    pub fn domain(&self, j: usize) -> Vec<F> {
        let tau = eq_table(&self.theta[j + 3..j + 5], F::ONE);
        eq_table(&self.theta[j + 5..j + 13], (0..4).fold(F::ZERO, |s, i| s + tau[i].mulk(PSI[i])))
    }
}

const SPAN: usize = 144;

/// The weight of a gate in W4 is the sum over b < 8 and j < 8 of c[b][j] (x^s key)^(2^j), where s is g_0..5, plus 5 - n for the
/// second checksum. This is linear in the bits of key, so it is a sum of shifted tables.
pub struct Bound {
    pub w: Weights,
    c: [[F; 8]; 8],
    /// (x^s)^(2^j)
    powers: Vec<[u64; 8]>,
    /// for sum b, word l of F and a nibble n: entry s is the value at x^s n; from 16 on, at x^(s + 4) n
    nibbles: Vec<[[[u64; SPAN]; 32]; 3]>,
}
impl Bound {
    /// lag = the Lagrange basis at z
    pub fn new(w: Weights, gamma: F, lag: &[F]) -> Bound {
        let g: Vec<F> = powers(gamma, 7).iter().enumerate().map(|(j, p)| *p * dot(&w.domain(j), lag)).collect();
        let c = std::array::from_fn(|b| std::array::from_fn(|j| g[j] * w.u[b].frob(j)));
        let mut x = 1;
        let powers = (0..SPAN)
            .map(|_| {
                let p = std::array::from_fn(|j| kfrob(x, j));
                x = kmul(x, 2);
                p
            })
            .collect();
        Bound { w, c, powers, nibbles: vec![[[[0; SPAN]; 32]; 3]; 8] }
    }
    /// Prepares round k, after the variable of round k - 1 is bound to x.
    pub fn enter(&mut self, k: usize, x: F) {
        let lt = self.w.points[0].len() - 6;
        if k > 0 {
            for (c, r) in self.c.iter_mut().zip(&self.w.points) {
                let r = r[if k <= lt { 5 + k } else { 1 }];
                for (j, c) in c.iter_mut().enumerate() {
                    *c *= x + F::k(1 ^ kfrob(r, j));
                }
            }
        }
        self.w.free(k);
        for (c, nib) in self.c.iter().zip(&mut self.nibbles) {
            let t: Vec<F> = (self.powers.iter())
                .map(|p| {
                    let mut s = Wide::zero();
                    c.iter().zip(p).for_each(|(c, p)| s.acc(c.widek(*p)));
                    s.red()
                })
                .collect();
            for (l, nib) in nib.iter_mut().enumerate() {
                for n in 1..16usize {
                    for s in 0..SPAN - 4 {
                        nib[n][s] = nib[n & (n - 1)][s] ^ t[s + n.trailing_zeros() as usize].0[l];
                    }
                    let (lo, hi) = nib.split_at_mut(16);
                    hi[n][..SPAN - 8].copy_from_slice(&lo[n][4..SPAN - 4]);
                }
            }
        }
    }
    /// The weights of the gates of a group, for n pairs (tile, u_0) counted from the given tile with u_0 as the low bit:
    /// o[4 pair + column][4 j + i] is for the bits 8 i.. of addition j.
    #[inline(never)]
    pub fn group(&self, group: usize, tile: usize, n: usize, o: &mut [[F8; 24]]) {
        let mut sums = [[[V::zero(); 9]; 3]; 2];
        for e in 0..2 * n {
            for b in (0..8).rev() {
                let key = self.w.key(b, tile + e / 4, e >> 1 & 1, group)[e & 1];
                for l in 0..3 {
                    let mut a = [V::zero(); 9];
                    unsafe {
                        if b < 6 {
                            let second = (sums[1][l].as_ptr() as *const u64).add(5 - b);
                            for i in 0..8 {
                                a[i] = sums[0][l][i].xor(V::load(second.add(8 * i)));
                            }
                        }
                        let nib = &self.nibbles[b][l];
                        for n in 0..8 {
                            let k = (key >> (8 * n)) as usize;
                            let (p, q) = (nib[k & 15].as_ptr().add(8 * n), nib[16 + (k >> 4 & 15)].as_ptr().add(8 * n));
                            for i in 0..8 {
                                a[i] = a[i].xor3(V::load(p.add(8 * i)), V::load(q.add(8 * i)));
                            }
                            if b == 7 {
                                a[8] = a[8].xor3(V::load(p.add(64)), V::load(q.add(64)));
                            }
                        }
                    }
                    if b < 6 {
                        for i in 0..8 {
                            o[2 * e + i / 4][4 * b + (i & 3)].0[l] = a[i];
                        }
                    } else {
                        sums[b - 6][l] = a;
                    }
                }
            }
        }
    }
}
