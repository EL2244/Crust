//! Kernels on the bits of narrow blocks: the univariate skip, the first rounds of the zero check, and weighted sums of bits.
//! The words of A z and B z come in groups of eight blocks, as trace16 writes them. A *part* is 64 words of a group.
#[cfg(target_arch = "aarch64")]
pub use crate::bits_neon::{after_two, bit_sums, first_two};
use crate::block::RW;
use crate::field::*;
use crate::par;
use crate::simd::*;
use std::sync::OnceLock;

/// A GF(2)-linear map from words to F, applied to eight words at once.
/// With GFNI it is 24 byte matrices, and inputs and sums are held with their bytes transposed. Otherwise it is byte tables.
pub struct BitMap {
    mats: [V; 24],
    table: LinMap,
}
impl BitMap {
    /// Bit i goes to img[i].
    pub fn new(img: &[F]) -> BitMap {
        if !GFNI {
            return BitMap { mats: [V::zero(); 24], table: LinMap::new(&img[..64]) };
        }
        let (p, ix) = (F8::pack(&img[..64]), V::from_bytes(std::array::from_fn(|i| ((7 - i % 8) * 8 + i / 8) as u8)));
        let mats = std::array::from_fn(|i| V::splat64(0x0102040810204080).affine(p[i / 3].0[i % 3].permute8(ix)));
        BitMap { mats, table: LinMap(vec![]) }
    }
    /// The form in which add takes its input, and from which sums return.
    #[inline(always)]
    pub fn turn(v: V) -> V {
        if GFNI {
            v.transpose8()
        } else {
            v
        }
    }
    #[inline(always)]
    pub fn finish(o: F8) -> F8 {
        F8(o.0.map(BitMap::turn))
    }
    /// Adds the images of eight words to o.
    #[inline(always)]
    pub fn add(&self, o: &mut F8, x: &[u64; 8]) {
        if !GFNI {
            return *o = o.add(F8::from_fn(|l| self.table.word(0, x[l])));
        }
        for k in [0, 2, 4, 6] {
            let (a, b) = (V::splat64(x[k]), V::splat64(x[k + 1]));
            for l in 0..3 {
                o.0[l] = o.0[l].xor3(a.affine(self.mats[3 * k + l]), b.affine(self.mats[3 * k + 3 + l]));
            }
        }
    }
    /// The same for the AND of two inputs.
    #[inline(always)]
    pub fn add_and(&self, o: &mut F8, x: &[u64; 8], y: &[u64; 8]) {
        if !GFNI {
            return self.add(o, &std::array::from_fn(|l| x[l] & y[l]));
        }
        for k in [0, 2, 4, 6] {
            let (a, b) = (V::splat64(x[k]).and(V::splat64(y[k])), V::splat64(x[k + 1]).and(V::splat64(y[k + 1])));
            for l in 0..3 {
                o.0[l] = o.0[l].xor3(a.affine(self.mats[3 * k + l]), b.affine(self.mats[3 * k + 3 + l]));
            }
        }
    }
}
/// The words of A z and B z in one group of eight blocks.
pub type Group = [[[u64; 8]; RW]; 2];
/// (a, b, c) of a lane, for eight blocks or rows.
pub type T8 = [F8; 3];

/// The points omega(64 + z), z < 64, lie in GF(2^8), where L_i is 1 / omega(64 + (z ^ i)).
struct Skip {
    /// powers of a generator of GF(2^8) over GF(2), with g^8 = g^4 + g^3 + g + 1
    gp: [u64; 8],
    lag: [u64; 64],
    /// for coordinate r % 8 at the points with low bits r / 8: the four input bits to add, for each of 16 terms of a convolution
    nib: [[u8; 16]; 32],
    /// inv[z]: the coefficients of the polynomial that is 1 at omega(64 + z) and 0 at the other 63 points
    inv: Vec<[u64; 64]>,
}
fn skip() -> &'static Skip {
    static S: OnceLock<Skip> = OnceLock::new();
    S.get_or_init(|| {
        let pw = |g: u64| -> Vec<u64> { (0..9).scan(1, |s, _| Some(std::mem::replace(s, kmul(*s, g)))).collect() };
        let gp = (2..256).map(|x| pw(omega(x))).find(|p| p[8] ^ p[4] ^ p[3] ^ p[1] ^ 1 == 0).unwrap();
        let value = |v: usize| (0..8).filter(|p| v >> p & 1 == 1).fold(0, |s, p| s ^ gp[p]);
        let lag: [u64; 64] = std::array::from_fn(|i| kinv(omega(64 + i as u64)));
        let coords = lag.map(|x| (0..256).find(|&v| value(v) == x).unwrap());
        let plain = |r: usize, g: usize| (0..4).fold(0, |s, u| s | (coords[(r / 8) ^ (4 * g + u)] >> (r % 8) & 1) << u) as u8;
        let nib =
            std::array::from_fn(|r| std::array::from_fn(|s| (0..16).filter(|u| u & !s == 0).fold(0, |a, u| a ^ plain(r, u))));
        let quotient = |z: u64| {
            let (w, mut q) = (omega(64 + z), [1u64; 64]);
            for k in (1..64).rev() {
                q[k - 1] = kmul(w, q[k]) ^ [1, 4, 16].contains(&k) as u64;
            }
            q
        };
        Skip { gp: gp[..8].try_into().unwrap(), lag, nib, inv: (0..64).map(quotient).collect() }
    })
}
/// The change of basis on 16 entries in which a convolution over four index bits has 81 terms in place of 256.
macro_rules! moebius {
    ($a:ident, $o:literal) => { moebius!(@ $a, $o, 1); moebius!(@ $a, $o, 2); moebius!(@ $a, $o, 4); moebius!(@ $a, $o, 8); };
    (@ $a:ident, $o:literal, $d:literal) => { moebius!(# $a, $o, $d, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15); };
    (# $a:ident, $o:literal, $d:literal, $($i:literal)*) => { $( if $i & $d == $o * $d { $a[$i] = $a[$i].xor($a[$i ^ $d]); } )* };
}
/// All sums of four neighbouring bit planes, in the new basis.
fn subset_sums(t: &mut [V; 64], tb: &mut [V; 256]) {
    for u in 0..4 {
        let mut a: [V; 16] = std::array::from_fn(|g| t[4 * g + u]);
        moebius!(a, 0);
        for g in 0..16 {
            t[4 * g + u] = a[g];
        }
    }
    for g in 0..16 {
        let mut a = [V::zero(); 16];
        (a[1], a[2], a[4], a[8]) = (t[4 * g], t[4 * g + 1], t[4 * g + 2], t[4 * g + 3]);
        moebius!(a, 1);
        for v in 0..16 {
            tb[16 * v + g] = a[v];
        }
    }
}
/// The eight coordinates of the extension at 16 points.
fn extend(nib: &[[u8; 16]], tb: &[V; 256], out: &mut [V; 128]) {
    for (o, n) in out.chunks_exact_mut(16).zip(nib) {
        let mut a = [V::zero(); 16];
        macro_rules! terms {
            ($($s:literal)*) => { $( let p = &tb[16 * (n[$s] & 15) as usize..][..16]; terms!(@ $s, p, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15); )* };
            (@ $s:literal, $p:ident, $($u:literal)*) => { $( if $u & !$s == 0 { a[$s ^ $u] = a[$s ^ $u].xor($p[$u]); } )* };
        }
        terms!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15);
        moebius!(a, 1);
        o.copy_from_slice(&a);
    }
}
/// The 63 coefficients of the quotient of round N1, but for a constant factor. e has the weight of each part.
/// Bit planes are words whose bit j belongs to word j of the part, so a plane read in K carries the weights x^j.
pub fn skip_round(ab: &[Group], e: &[F8]) -> Vec<F> {
    let sk = skip();
    let size = e.len().div_ceil(32);
    let piece = |k: usize| -> [F; 128] {
        let (mut outer, mut inner) = ([W8::zero(); 64], [W8::zero(); 64]);
        let (mut xa, mut xb, mut ea, mut eb) = ([V::zero(); 256], [V::zero(); 256], [V::zero(); 128], [V::zero(); 128]);
        let gp = sk.gp.map(V::splat64);
        for (part, e) in e.iter().enumerate().skip(k * size).take(size) {
            let planes = |k: usize| {
                let mut t: [V; 64] = std::array::from_fn(|j| V::from_words(ab[part / 3][k][64 * (part % 3) + j]));
                transpose64(&mut t);
                t
            };
            let (mut ta, mut tb) = (planes(0), planes(1));
            for i in 0..64 {
                inner[i].fmak_sum(*e, ta[i].and(tb[i]));
            }
            subset_sums(&mut ta, &mut xa);
            subset_sums(&mut tb, &mut xb);
            for low in 0..4 {
                extend(&sk.nib[8 * low..], &xa, &mut ea);
                extend(&sk.nib[8 * low..], &xb, &mut eb);
                for y in 0..16 {
                    let mut pl = [V::zero(); 15];
                    for i in 0..8 {
                        for j in 0..8 {
                            pl[i + j] = pl[i + j].xor_and(ea[16 * i + y], eb[16 * j + y]);
                        }
                    }
                    for k in (8..15).rev() {
                        for d in [4, 5, 7, 8] {
                            pl[k - d] = pl[k - d].xor(pl[k]);
                        }
                    }
                    let (mut even, mut odd) = (V::zero(), V::zero());
                    for i in 1..8 {
                        (even, odd) = (even.xor(pl[i].clmul::<0>(gp[i])), odd.xor(pl[i].clmul::<0x11>(gp[i])));
                    }
                    outer[4 * y + low].fmak_sum(*e, kred8(even, odd).xor(pl[0]));
                }
            }
        }
        std::array::from_fn(|i| if i < 64 { outer[i].sum() } else { inner[i - 64].sum() })
    };
    let sums = sum_lists(par::map(e.len().div_ceil(size), piece));
    let (outer, inner) = sums.split_at(64);
    let values: Vec<F> = (0..64).map(|z| (0..64).fold(outer[z], |s, i| s + inner[i].mulk(sk.lag[z ^ i]))).collect();
    (0..63).map(|k| (0..64).fold(F::ZERO, |s, z| s + values[z].mulk(sk.inv[z][k]))).collect()
}

/// Adds to s the two sums of round b < 6 on the entries c of one part: pair i has the weight x^(i 2^(b + 1)) e.
#[inline(always)]
pub fn round_sums(c: &[T8], b: usize, e: F8, s: &mut [W8; 2]) {
    let mut t = [[[V::zero(); 3]; 2]; 2];
    for (i, p) in c.chunks_exact(2).enumerate() {
        let u = [p[0][0].mul(p[0][1]).add(p[0][2]), p[0][0].add(p[1][0]).mul(p[0][1].add(p[1][1]))];
        for j in 0..2 {
            for k in 0..3 {
                let (lo, hi) = u[j].0[k].shift_wide((i << (b + 1)) as u32);
                (t[j][0][k], t[j][1][k]) = (t[j][0][k].xor(lo), t[j][1][k].xor(hi));
            }
        }
    }
    for j in 0..2 {
        s[j].fma(F8(std::array::from_fn(|k| kred8_parts(t[j][0][k], t[j][1][k]))), e);
    }
}
/// Eight sums that give the messages of rounds 0 and 1, straight from the bits. The weight x^(4 i) of four words rides on the maps of a and a b.
/// With (p0, p1, p2, p3) the entries of four words: a b + c at p0, p1, p2, then the products of the differences 01, 23, 02, 13 and 0123.
/// The groups are turned, for after_two.
#[cfg(not(target_arch = "aarch64"))]
pub fn first_two(ab: &mut [Group], lz: &[F], e: &[F8]) -> [F; 8] {
    // without GFNI a map is a table of 64 kB, and the weights are put on its values so that one table serves
    let m: Vec<BitMap> = (0..if GFNI { 16 } else { 1 })
        .map(|i| BitMap::new(&lz.iter().map(|y| y.mulk(1 << (4 * i))).collect::<Vec<_>>()))
        .collect();
    let weigh = |a: F8, i: usize| {
        F8(a.0.map(|v| {
            let (lo, hi) = v.shift_wide(4 * i as u32);
            let hi = hi.xor(hi.shl64::<1>());
            lo.xor3(hi, hi.shl64::<3>())
        }))
    };
    sum_lists(par::map_pieces(ab, 8, |k, ab| {
        let mut s = [W8::zero(); 8];
        for (g, e) in ab.iter_mut().zip(e[24 * k..].chunks(3)) {
            g.iter_mut().flatten().for_each(|w| *w = BitMap::turn(V::from_words(*w)).words());
            for q in 0..3 {
                let (mut t, mut c) = ([W8::zero(); 8], [F8::zero(); 3]);
                for i in 0..16 {
                    let map = &m[i % m.len()];
                    let u: [[F8; 2]; 4] = std::array::from_fn(|k| {
                        let (x, y, mut a, mut b) = (&g[0][64 * q + 4 * i + k], &g[1][64 * q + 4 * i + k], F8::zero(), F8::zero());
                        map.add(&mut a, x);
                        m[0].add(&mut b, y);
                        if k < 3 && GFNI {
                            map.add_and(&mut c[k], x, y);
                        } else if k < 3 {
                            let mut and = F8::zero();
                            map.add_and(&mut and, x, y);
                            c[k] = c[k].add(weigh(and, i));
                        }
                        [if GFNI { BitMap::finish(a) } else { weigh(a, i) }, BitMap::finish(b)]
                    });
                    let d = |x: usize, y: usize| [u[x][0].add(u[y][0]), u[x][1].add(u[y][1])];
                    for k in 0..3 {
                        t[k].fma(u[k][0], u[k][1]);
                    }
                    let (x, y) = (d(0, 1), d(2, 3));
                    t[3].fma(x[0], x[1]);
                    t[4].fma(y[0], y[1]);
                    t[7].fma(x[0].add(y[0]), x[1].add(y[1]));
                    let (x, y) = (d(0, 2), d(1, 3));
                    t[5].fma(x[0], x[1]);
                    t[6].fma(y[0], y[1]);
                }
                for i in 0..8 {
                    s[i].fma(if i < 3 { t[i].red().add(BitMap::finish(c[i])) } else { t[i].red() }, e[q]);
                }
            }
        }
        s.map(|w| w.sum())
    }))
}
/// The entries after the skip round and the folds at y0 and y1, 16 a part, and the sums of round 2.
#[cfg(not(target_arch = "aarch64"))]
pub fn after_two(ab: &[Group], lz: &[F], y: &[F], e: &[F8]) -> (Vec<[T8; 16]>, [F; 2]) {
    let m: Vec<BitMap> =
        eq_table(y, F::ONE).iter().map(|e| BitMap::new(&lz.iter().map(|y| *y * *e).collect::<Vec<_>>())).collect();
    let mut v: Vec<[T8; 16]> = vec![[[F8::zero(); 3]; 16]; e.len()];
    let s = par::map_pieces(&mut v, 24, |k, v| {
        let mut s = [W8::zero(); 2];
        for (v, part) in v.iter_mut().zip(24 * k..) {
            let g = &ab[part / 3];
            *v = std::array::from_fn(|j| {
                let mut u = [F8::zero(); 3];
                for (i, m) in m.iter().enumerate() {
                    let (x, y) = (&g[0][64 * (part % 3) + 4 * j + i], &g[1][64 * (part % 3) + 4 * j + i]);
                    m.add(&mut u[0], x);
                    m.add(&mut u[1], y);
                    m.add_and(&mut u[2], x, y);
                }
                u.map(BitMap::finish)
            });
            round_sums(v, 2, e[part], &mut s);
        }
        s.map(|w| w.sum())
    });
    (v, sum_lists(s))
}
/// sum_u wt[u] (bit i of word j of block u), at index 256 i + j. w holds a multiple of 64 blocks at stride st.
#[cfg(not(target_arch = "aarch64"))]
pub fn bit_sums(w: &[u64], st: usize, wt: &[F]) -> Vec<F> {
    let part = |k: usize| {
        let mut s = vec![F8::zero(); 8 * st];
        for (w, wt) in w.chunks_exact(64 * st).zip(wt.chunks(64)).skip(8 * k).take(8) {
            let m = BitMap::new(wt);
            for j in (0..st).step_by(8) {
                let mut t: [V; 64] = std::array::from_fn(|u| unsafe { V::load(w[u * st + j..][..8].as_ptr()) });
                transpose64(&mut t);
                let t = std::hint::black_box(t.map(|x| BitMap::turn(x).words()));
                for (o, x) in s[8 * j..][..64].iter_mut().zip(&t) {
                    m.add(o, x);
                }
            }
        }
        s
    };
    let add = |mut a: Vec<F8>, b: Vec<F8>| {
        a.iter_mut().zip(b).for_each(|(x, y)| *x = x.add(y));
        a
    };
    let s = par::map((w.len() / (64 * st)).div_ceil(8).max(1), part).into_iter().reduce(add).unwrap();
    let mut o = vec![F::ZERO; 1 << 14];
    for (k, x) in s.iter().enumerate() {
        BitMap::finish(*x).store(&mut o[k % 64 * 256 + k / 64 * 8..]);
    }
    o
}
