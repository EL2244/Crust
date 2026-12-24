//! The last claim of the block front end in the low-rank form of Lemma 13: the coefficient of bit i of block b is
//! alpha[b] sigma[i] + words[i / 64][b] X^(i mod 64). Bit 64 w + a of an element of E is its coordinate on X^a y^w.
use crate::circuit::{BLOCKS, WORDS};
use prover::block::J_IO;
use prover::field::{transpose64, F};
use rayon::prelude::*;
use std::arch::x86_64::*;
use tower::field::{El, Gf};
use tower::relation::Linear;

pub struct LowRank {
    pub alpha: Vec<F>,
    pub sigma: Vec<F>,
    /// index (word - J_IO) * BLOCKS + block
    pub words: Vec<F>,
    pub theta: Vec<El>,
}

fn byte(x: &F, g: usize) -> usize {
    (x.0[g / 8] >> (8 * (g % 8)) & 255) as usize
}

fn times_x(x: F) -> F {
    F(x.0.map(|w| w << 1 ^ (w >> 63) * 0x1b))
}

/// A map from E to K that is linear over F_2, by byte tables.
pub struct Theta(Vec<El>);

impl Theta {
    pub fn new(img: &[El]) -> Theta {
        let mut t = vec![0; 24 * 256];
        for g in 0..24 {
            for v in 1..256usize {
                t[256 * g + v] = t[256 * g + (v & (v - 1))] ^ img[8 * g + v.trailing_zeros() as usize];
            }
        }
        Theta(t)
    }
    pub fn apply(&self, x: &F) -> El {
        (0..24).fold(0, |s, g| s ^ self.0[256 * g + byte(x, g)])
    }
    /// the images of c times each basis vector
    pub fn on_basis(&self, c: F) -> Vec<El> {
        let mut o = Vec::with_capacity(192);
        for y in [F::ONE, F::Y, F::Y2] {
            let mut x = c * y;
            for _ in 0..64 {
                o.push(self.apply(&x));
                x = times_x(x);
            }
        }
        o
    }
}

/// The share of one source (alpha, or one word's column) in one element of a block. Row j of word w holds, as an element
/// of K, bit j of word w of the coefficients, summed against the dual basis. Multiplying the coefficients by X shifts
/// the rows, so the 64 multiples are windows of one buffer.
struct Share {
    element: usize,
    rows: [[El; 128]; 3],
    /// the words y and y^2 are zero
    narrow: bool,
}

impl Share {
    /// 'coef' lists (bit of the element, coefficient); dual[i] is b_i^* divided by a fixed unit
    fn new(element: usize, coef: impl Iterator<Item = (usize, F)>, dual: &[El], narrow: bool) -> Share {
        let mut by_power = [F::ZERO; 128];
        for (i, c) in coef {
            let mut d = dual[i];
            while d != 0 {
                by_power[d.trailing_zeros() as usize] += c;
                d &= d - 1;
            }
        }
        let mut rows = [[0; 128]; 3];
        unsafe {
            let lanes = |p: usize| {
                let (a, b) = (by_power[p].0, by_power[64 + p].0);
                std::mem::transmute::<[u64; 8], __m512i>([a[0], b[0], a[1], b[1], a[2], b[2], 0, 0])
            };
            let mut m: [__m512i; 64] = std::array::from_fn(lanes);
            transpose64(&mut m);
            for j in 0..64 {
                let r: [El; 4] = std::mem::transmute(m[j]);
                (0..3).for_each(|w| rows[w][64 + j] = r[w]);
            }
        }
        Share { element, rows, narrow }
    }

    /// calls f(a, rows of the three words of X^a times the coefficients) for a < 64
    fn multiples(mut self, mut f: impl FnMut(usize, [&[El]; 3])) {
        for a in 0..64 {
            let o = 64 - a;
            f(a, [&self.rows[0][o..o + 64], &self.rows[1][o..o + 64], &self.rows[2][o..o + 64]]);
            for r in &mut self.rows {
                let top = r[o + 63];
                r[o - 1] = top;
                [0, 2, 3].iter().for_each(|d| r[o + d] ^= top);
            }
        }
    }
}

type Four = [El; 4];

fn xor4(a: &mut Four, b: &Four) {
    (0..4).for_each(|i| a[i] ^= b[i]);
}

impl LowRank {
    /// the value of the claim on a witness with the given stride (tests)
    pub fn eval(&self, w: &[u64], stride: usize) -> F {
        let block = |b: usize| {
            let (mut a, mut u) = (F::ZERO, F::ZERO);
            for q in 0..WORDS {
                let mut x = w[b * stride + q];
                if q >= J_IO {
                    u += self.words[(q - J_IO) * BLOCKS + b].mulk(x);
                }
                while x != 0 {
                    a += self.sigma[64 * q + x.trailing_zeros() as usize];
                    x &= x - 1;
                }
            }
            a * self.alpha[b] + u
        };
        (0..BLOCKS).into_par_iter().map(block).reduce(|| F::ZERO, |a, b| a + b)
    }

    /// Runs 'job' on every source with up to four of its shares.
    fn groups<T: Send>(&self, k: &Gf, job: impl Fn(&[F], Vec<Share>) -> T + Sync) -> Vec<T> {
        let s = k.s as usize;
        let per = (64 * WORDS).div_ceil(s);
        let unit = k.inv(k.cdual());
        let dual: Vec<El> = k.dual.iter().map(|d| k.mul(*d, unit)).collect();
        let bits = |e: usize, lo: usize, hi: usize| (e * s).max(lo)..((e + 1) * s).min(hi);
        let fours = per.div_ceil(4);
        let group = |g: usize| {
            if g < fours {
                let share = |e| Share::new(e, bits(e, 0, 64 * WORDS).map(|i| (i - e * s, self.sigma[i])), &dual, false);
                job(&self.alpha, (4 * g..per.min(4 * g + 4)).map(share).collect())
            } else {
                let (l, lo) = (g - fours, 64 * (J_IO + g - fours));
                let share = |e| Share::new(e, bits(e, lo, lo + 64).map(|i| (i - e * s, F::k(1 << (i - lo)))), &dual, true);
                job(&self.words[l * BLOCKS..][..BLOCKS], (lo / s..=(lo + 63) / s).map(share).collect())
            }
        };
        (0..fours + WORDS - J_IO).into_par_iter().map(group).collect()
    }
}

impl Linear for LowRank {
    fn width(&self) -> usize {
        192
    }

    fn theta(&self) -> &[El] {
        &self.theta
    }

    fn moments(&self, k: &Gf, omega: &[El]) -> Vec<El> {
        let per = omega.len() / BLOCKS;
        let parts = self.groups(k, |source, shares| {
            // g[m] = sum over the blocks of (bit m of the source) * omega, by buckets for each byte
            let mut bucket = vec![[0; 4]; 24 * 256];
            for (b, x) in source.iter().enumerate() {
                let mut w = [0; 4];
                shares.iter().enumerate().for_each(|(i, s)| w[i] = omega[b * per + s.element]);
                (0..24).for_each(|g| xor4(&mut bucket[256 * g + byte(x, g)], &w));
            }
            let mut g = vec![[0; 4]; 192];
            for (t, g) in bucket.chunks_mut(256).zip(g.chunks_mut(8)) {
                for bit in (0..8).rev() {
                    let (lo, hi) = t[..2 << bit].split_at_mut(1 << bit);
                    for (l, h) in lo.iter_mut().zip(hi) {
                        xor4(&mut g[bit], h);
                        xor4(l, h);
                    }
                }
            }
            let mut h = vec![0; 192];
            for (i, share) in shares.into_iter().enumerate() {
                let narrow = share.narrow;
                share.multiples(|a, [x, y, z]| {
                    // y (x, y, z) = (z, x + z, y) and y^2 (x, y, z) = (y, y + z, x + z)
                    let [g0, g1, g2] = [g[a][i], g[64 + a][i], g[128 + a][i]];
                    for (h, c) in h.chunks_mut(64).zip([[g0, g2, g1], [g1, g0 ^ g2, g1 ^ g2], [g2, g1, g0 ^ g2]]) {
                        k.mul_add(h, x, c[0]);
                        if !narrow {
                            k.mul_add(h, y, c[1]);
                            k.mul_add(h, z, c[2]);
                        }
                    }
                });
            }
            h
        });
        let mut h = vec![0; 192];
        parts.iter().for_each(|p| h.iter_mut().zip(p).for_each(|(a, b)| *a ^= b));
        k.scale(&mut h, k.cdual());
        h
    }

    fn pack(&self, k: &Gf, img: &[El]) -> Vec<El> {
        let mut img = img.to_vec();
        k.scale(&mut img, k.cdual());
        let sum = |a: &[El], b: &[El]| a.iter().zip(b).map(|(a, b)| a ^ b).collect::<Vec<_>>();
        let [i0, i1, i2] = [&img[..64], &img[64..128], &img[128..]];
        let (i01, i12) = (sum(i0, i1), sum(i1, i2));
        let parts = self.groups(k, |source, shares| {
            // the maps Phi on the basis of E, then on bytes, then on every block
            let elements: Vec<usize> = shares.iter().map(|s| s.element).collect();
            let mut phi = vec![[0; 4]; 192];
            for (i, share) in shares.into_iter().enumerate() {
                let narrow = share.narrow;
                share.multiples(|a, [x, y, z]| {
                    for (w, c) in [[i0, i1, i2], [i1, i2, &i01], [i2, &i01, &i12]].iter().enumerate() {
                        let rest = if narrow { 0 } else { k.dot(y, c[1]) ^ k.dot(z, c[2]) };
                        phi[64 * w + a][i] = k.dot(x, c[0]) ^ rest;
                    }
                });
            }
            let mut table = vec![[0; 4]; 24 * 256];
            for (t, phi) in table.chunks_mut(256).zip(phi.chunks(8)) {
                for bit in 0..8 {
                    let (lo, hi) = t[..2 << bit].split_at_mut(1 << bit);
                    for (l, h) in lo.iter().zip(hi) {
                        *h = *l;
                        xor4(h, &phi[bit]);
                    }
                }
            }
            let apply = |x: &F| {
                let mut s = [0; 4];
                (0..24).for_each(|g| xor4(&mut s, &table[256 * g + byte(x, g)]));
                s
            };
            (elements, source.iter().map(apply).collect::<Vec<Four>>())
        });
        let per = (64 * WORDS).div_ceil(k.s as usize);
        let mut out = vec![0; BLOCKS * per];
        for (elements, values) in &parts {
            for (o, v) in out.chunks_mut(per).zip(values) {
                elements.iter().zip(v).for_each(|(e, x)| o[*e] ^= x);
            }
        }
        out
    }
}
