//! The kernels of the wide prover without byte multiplications. They give the same values as those in gfni.
use crate::field::*;
use crate::hash::{Dg, IV};
use crate::matrix::{Table, J_IO};
use crate::pcs;
use crate::simd::*;
use crate::wide::table::{Tiles, TILE};
use crate::wide::triple::{self, *};
use crate::wide::weights::Weights;

/// Copies the given words of tile t, and computes its carries and outputs.
pub fn fill(tiles: &mut Tiles, t: usize, w: &Table) {
    assert!(t < tiles.cap);
    let mut z = vec![[0u64; 256]; 4];
    for p in 0..512 {
        for (i, z) in z.iter_mut().enumerate() {
            let (u, n) = (TILE * t + 4 * p + i, 2 * tiles.rows - J_IO);
            match w.w.get(u * w.stride..u * w.stride + n) {
                Some(x) => z[J_IO..J_IO + n].copy_from_slice(x),
                None => z.fill(0),
            }
            triple::fill(z);
        }
        for r in 0..tiles.rows {
            unsafe { *tiles.row(t, r).add(p) = V::from_words(std::array::from_fn(|l| z[l / 2][2 * r + (l & 1)])) };
        }
    }
}

/// The codeword, column by column.
pub struct Code {
    rows: usize,
    d: usize,
    t: usize,
    code: Vec<V>,
}
impl Code {
    pub fn new(rows: usize, d: usize, t: usize) -> Code {
        Code { rows, d, t, code: vec![] }
    }
    /// Encodes the table, and returns the digests of the columns.
    pub fn encode(&mut self, tiles: &Tiles, trees: &crate::hash::Trees) -> Vec<Dg> {
        let ws = self.rows.div_ceil(8);
        let mut msg = vec![V::zero(); ws * 4096 * tiles.used];
        for (t, m) in msg.chunks_mut(ws * 4096).enumerate() {
            for (p, m) in m.chunks_mut(ws * 8).enumerate() {
                for g in 0..ws {
                    let row = |i: usize| if 8 * g + i < self.rows { tiles.vectors(t, 8 * g + i)[p] } else { V::zero() };
                    let mut w: [V; 8] = std::array::from_fn(row);
                    super::table::transpose8(&mut w);
                    (0..8).for_each(|i| m[i * ws + g] = w[i]);
                }
            }
        }
        let (leaves, code) = pcs::encode_kept(&msg, self.rows, trees, self.d, self.t, std::mem::take(&mut self.code));
        self.code = code;
        leaves
    }
    pub fn column(&self, x: usize) -> Vec<u64> {
        let ws = self.rows.div_ceil(8);
        pcs::as_words(&self.code[ws * x..][..ws])[..self.rows].to_vec()
    }
}

/// Elements of GF(2^8), bit by bit in the basis of the products of w, v, s, where w^2 = w + 1, v^2 = v + w and
/// s^2 = s + w v + w. A lane is a half-word of one tile.
type Byte = [V; 8];

fn basis() -> [u64; 8] {
    let cb = cantor();
    let [w, v, s] = [cb[1], cb[2], cb[4] ^ cb[1]];
    assert_eq!(kmul(s, s) ^ s, kmul(w, v) ^ w);
    std::array::from_fn(|i| (0..3).filter(|b| i >> b & 1 == 1).fold(1, |p, b| kmul(p, [w, v, s][b])))
}
#[inline(always)]
fn add<const N: usize>(a: &[V; N], b: &[V; N]) -> [V; N] {
    std::array::from_fn(|i| a[i].xor(b[i]))
}
#[inline(always)]
fn mul4(a: [V; 2], b: [V; 2]) -> [V; 2] {
    let l = a[0].and(b[0]);
    [l.xor_and(a[1], b[1]), l.xor_and(a[0].xor(a[1]), b[0].xor(b[1]))]
}
#[inline(always)]
fn times_w(a: [V; 2]) -> [V; 2] {
    [a[1], a[0].xor(a[1])]
}
#[inline(always)]
fn mul16(a: [V; 4], b: [V; 4]) -> [V; 4] {
    let (a0, a1, b0, b1) = ([a[0], a[1]], [a[2], a[3]], [b[0], b[1]], [b[2], b[3]]);
    let l = mul4(a0, b0);
    let (x, y) = (add(&l, &times_w(mul4(a1, b1))), add(&l, &mul4(add(&a0, &a1), add(&b0, &b1))));
    [x[0], x[1], y[0], y[1]]
}
#[inline(always)]
fn mul(a: &Byte, b: &Byte) -> Byte {
    let half = |x: &Byte, o: usize| [x[o], x[o + 1], x[o + 2], x[o + 3]];
    let (a0, a1, b0, b1) = (half(a, 0), half(a, 4), half(b, 0), half(b, 4));
    let (l, h) = (mul16(a0, b0), mul16(a1, b1));
    // (h0 + h1 v) w (v + 1) = w (h0 + w h1) + w h0 v
    let (p, q) = (times_w(add(&[h[0], h[1]], &times_w([h[2], h[3]]))), times_w([h[0], h[1]]));
    let (x, y) = (add(&l, &[p[0], p[1], q[0], q[1]]), add(&l, &mul16(add(&a0, &a1), add(&b0, &b1))));
    [x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3]]
}
/// All sums of four vectors.
#[inline(always)]
fn sums(x: &[V]) -> [V; 16] {
    let mut t = [V::zero(); 16];
    for b in 0..4 {
        for i in 0..1 << b {
            t[(1 << b) + i] = t[i].xor(x[b]);
        }
    }
    t
}
/// l + M h, where byte i of m has the row of M for bit i
#[inline(always)]
fn add_linear(l: &Byte, m: u64, h: &Byte) -> Byte {
    let (t, u) = (sums(&h[..4]), sums(&h[4..]));
    std::array::from_fn(|i| l[i].xor3(t[(m >> (8 * i)) as usize & 15], u[(m >> (8 * i + 4)) as usize & 15]))
}

struct Maps {
    /// multiplication by omega(x), x < 256; the embedding of four bits
    times: [u64; 256],
    embed: u64,
}
impl Maps {
    fn new() -> Maps {
        let b = basis();
        let span: std::collections::HashMap<u64, u64> =
            (0..256u64).map(|v| ((0..8).filter(|i| v >> i & 1 == 1).fold(0, |s, i| s ^ b[i]), v)).collect();
        let rows = |im: &[u64]| (0..8 * im.len()).fold(0, |m, n| m | (span[&im[n / 8]] >> (n % 8) & 1) << (8 * (n % 8) + n / 8));
        Maps { times: std::array::from_fn(|x| rows(&b.map(|e| kmul(e, omega(x as u64))))), embed: rows(&PHI) }
    }
    /// From values on the domain to lines through the pairs of points from 256 on.
    fn extend(&self, a: &mut [Byte]) {
        for j in 0..8 {
            for (i, c) in a.chunks_mut(2 << j).enumerate() {
                let (lo, hi) = c.split_at_mut(1 << j);
                for (l, h) in lo.iter_mut().zip(hi) {
                    *h = add(h, l);
                    if i > 0 {
                        *l = add_linear(l, self.times[2 * i], h);
                    }
                }
            }
        }
        for j in (1..8).rev() {
            for (i, c) in a.chunks_mut(2 << j).enumerate() {
                let (lo, hi) = c.split_at_mut(1 << j);
                for (l, h) in lo.iter_mut().zip(hi) {
                    *l = add_linear(l, self.times[(256 >> j) + 2 * i], h);
                    *h = add(h, l);
                }
            }
        }
    }
}

/// A half-word at 512 places: the points of the domain, then the pairs of coefficients of 128 lines.
type Half = Vec<Byte>;

/// The four half-words of row r for u_0 = unit, in the 16 tiles from first on.
fn load(tiles: &Tiles, maps: &Maps, first: usize, unit: usize, r: usize, o: &mut [Half]) {
    for e in 0..128 {
        let planes: [[V; 16]; 4] = std::array::from_fn(|n| {
            let at = |t: usize| if first + t < tiles.used { tiles.vectors(first + t, r)[4 * e + n] } else { V::zero() };
            let mut m = std::array::from_fn(at);
            transpose16(&mut m);
            m
        });
        for i in 0..2 {
            for (c, o) in o.iter_mut().enumerate() {
                let t = sums(&planes.map(|m| m[8 * i + 4 * unit + c]));
                o[2 * e + i] = std::array::from_fn(|b| t[(maps.embed >> (8 * b)) as usize & 15]);
            }
        }
    }
    for o in o {
        let (on, off) = o.split_at_mut(256);
        off.copy_from_slice(on);
        maps.extend(off);
    }
}

/// a b + c at one point of the domain, or for one line
#[inline(always)]
fn defect<const N: usize>(a: &[Byte; N], b: &[Byte; N], c: &[Byte; N], cc: u64) -> [Byte; N] {
    let z = mul(&a[0], &b[0]);
    let mut o = [add(&z, &c[0]); N];
    if N == 2 {
        o[0] = add_linear(&o[0], cc, &mul(&a[1], &b[1]));
        o[1] = add(&add(&z, &c[1]), &mul(&add(&a[0], &a[1]), &add(&b[0], &b[1])));
    }
    o
}

/// Adds the defects d[j][column] to the sums of one place; key[sum][g_6][half of the tiles] holds the weights.
fn gather(d: &[[Byte; 4]; 6], acc: &mut [[X; 8]; 8], key: &[[[V; 2]; 2]; 8]) {
    let low = V::splat64(1);
    for (i, acc) in acc.iter_mut().enumerate() {
        let mut s = [V::zero(); 8];
        for g in 0..2 {
            let w: [(V, V); 6] = std::array::from_fn(|j| V::interleave32(d[j][2 * g][i], d[j][2 * g + 1][i]));
            for h in 0..2 {
                let w = w.map(|w| if h == 0 { w.0 } else { w.1 });
                let times_x = |x: V| {
                    let t = x.shr64::<63>().and(low);
                    x.shl64::<1>().xor3(t.xor(t.shl64::<1>()), t.shl64::<3>().xor(t.shl64::<4>()))
                };
                let sum = w[1..].iter().fold(w[0], |s, x| s.xor(*x));
                let second = w[1..].iter().fold(w[0], |s, x| times_x(s).xor(*x));
                for (b, x) in w.into_iter().chain([sum, second]).enumerate() {
                    s[b] = s[b].xor3(x.clmul::<0>(key[b][g][h]), x.clmul::<17>(key[b][g][h]));
                }
            }
        }
        acc.iter_mut().zip(s).for_each(|(a, s)| *a = a.xor(s.fold128()));
    }
}

/// One group of gates at N places from x: a point, or a line.
#[inline(always)]
fn group<const N: usize>(h: usize, x: usize, cc: u64, st: &mut [Half], rows: &[Half]) -> [[[Byte; 4]; 6]; N] {
    let mut o = [[[[V::zero(); 8]; 4]; 6]; N];
    let at = |v: &Half| -> [Byte; N] { std::array::from_fn(|i| v[x + i]) };
    let each = |a: &[Byte; N], f: &dyn Fn(V) -> V| a.map(|b| b.map(f));
    let sum = |a: &[Byte; N], b: &[Byte; N]| -> [Byte; N] { std::array::from_fn(|i| add(&a[i], &b[i])) };
    let mut put = |j: usize, c: usize, d: [Byte; N]| (0..N).for_each(|i| o[i][j][c] = d[i]);
    if h == 14 {
        let q = at(&st[15]);
        // all ones where bit n is set: 0 - bit
        let copy = |n: u32| each(&q, &|v| V::from_halves(v.halves().map(|w| 0u32.wrapping_sub(w >> n & 1))));
        let on = copy(24);
        for i in 0..N {
            for c in 0..4 {
                st[8 + c][x + i] = on[i].map(|v| v.and(V::splat32(IV[c])));
            }
            for w in [14, 15] {
                st[w][x + i] = st[w][x + i].map(|v| v.and(V::splat32(255)));
            }
        }
        for j in 0..6 {
            let a = copy(25 + j as u32);
            for c in 0..4 {
                let piece = if j < 2 { 4 * j + c } else { 4 * j + 8 + c };
                put(j, c, defect(&a, &sum(&at(&rows[4 * (j & 1) + c]), &at(&st[piece])), &[[V::zero(); 8]; N], cc));
            }
        }
        return o;
    }
    for c in 0..4 {
        let g = crate::hash::GI[(h & 1) * 4 + c];
        let mut v = g.map(|i| at(&st[i]));
        for (j, &(t, y, n)) in STEP.iter().enumerate() {
            let y = if y < 4 { v[y] } else { at(&st[16 + message_word(h, c, y - 4)]) };
            let out = at(&rows[4 * j + c]);
            let cin = each(&out, &|w| w.shl32::<1>());
            let a = sum(&v[t], &cin);
            put(j, c, defect(&a, &sum(&y, &cin), &sum(&out, &cin), cc));
            v[t] = sum(&a, &y);
            let s = sum(&v[3 - t], &v[t]);
            match n {
                16 => v[3 - t] = s.map(|b| b.map(V::ror32::<16>)),
                12 => v[3 - t] = s.map(|b| b.map(V::ror32::<12>)),
                8 => v[3 - t] = s.map(|b| b.map(V::ror32::<8>)),
                7 => v[3 - t] = s.map(|b| b.map(V::ror32::<7>)),
                _ => {}
            }
        }
        for (i, v) in g.iter().zip(v) {
            st[*i][x..x + N].copy_from_slice(&v);
        }
    }
    o
}

/// m[j][x] = the sum over gates and blocks of the weight to the power 2^j times chi at the point x < 512. The weight leaves
/// out theta_3 to theta_12. The linear gates add nothing, since the table was filled to meet them.
pub fn skip(tiles: &Tiles, w: &Weights) -> Vec<Vec<F>> {
    let maps = Maps::new();
    let mut acc = vec![[[X::zero(); 8]; 8]; 512];
    let (mut st, mut rows) = (vec![vec![[V::zero(); 8]; 512]; 32], vec![vec![[V::zero(); 8]; 512]; 24]);
    // which tile each 64-bit lane holds after interleave32
    let (p, q) = V::interleave32(V::from_halves(std::array::from_fn(|i| i as u32)), V::zero());
    let lanes = [p.words(), q.words()];
    for first in (0..tiles.used).step_by(16) {
        for unit in 0..2 {
            for h in [14].into_iter().chain(0..14) {
                let tile = |h: usize, l: usize| first + lanes[h][l] as usize;
                let key = |b, g, k, l| if tile(k, l) < tiles.used { w.key(b, tile(k, l), unit, h)[g] } else { 0 };
                let key = std::array::from_fn(|b| {
                    std::array::from_fn(|g| std::array::from_fn(|k| V::from_words(std::array::from_fn(|l| key(b, g, k, l)))))
                });
                if h == 14 {
                    for (r, o) in [(R_M, 16), (R_M + 1, 20), (R_M + 2, 24), (R_M + 3, 28), (R_CV, 0), (R_CV + 1, 4), (R_IO, 12)] {
                        load(tiles, &maps, first, unit, r, &mut st[o..o + 4]);
                    }
                }
                for j in 0..if h == 14 { 2 } else { 6 } {
                    load(
                        tiles,
                        &maps,
                        first,
                        unit,
                        if h == 14 { R_CUR + j } else { carry_row(h, j) },
                        &mut rows[4 * j..4 * j + 4],
                    );
                }
                for x in 0..256 {
                    gather(&group::<1>(h, x, 0, &mut st, &rows)[0], &mut acc[x], &key);
                }
                for x in (256..512).step_by(2) {
                    let d = group::<2>(h, x, maps.times[x / 2], &mut st, &rows);
                    gather(&d[0], &mut acc[x], &key);
                    gather(&d[1], &mut acc[x + 1], &key);
                }
            }
        }
    }
    let b = basis();
    let mut sums: Vec<F> = acc.iter().flatten().map(|a| (0..8).fold(F::ZERO, |s, b| s + w.u[b].mulk(kred(a[b])))).collect();
    let mut m = vec![];
    for _ in 0..8 {
        let mut v: Vec<F> = sums.chunks(8).map(|s| s.iter().zip(b).fold(F::ZERO, |a, (x, k)| a + x.mulk(k))).collect();
        for x in (256..512).step_by(2) {
            v[x] = v[x] + v[x + 1].mulk(omega(x as u64));
            v[x + 1] = v[x + 1] + v[x];
        }
        m.push(v);
        sums.iter_mut().for_each(|x| *x = x.sq());
    }
    m
}

/// Sums over the 1,024 blocks of a tile that share u_0, with weights co[u / 2], for every bit of a row.
pub struct Folder([LinMap; 2]);
impl Folder {
    pub fn new(co: &[F]) -> Folder {
        Folder([0, 1].map(|i| LinMap::new(&co.iter().skip(i).step_by(2).copied().collect::<Vec<_>>())))
    }
    /// o[16 u_0 + 4 column + i] gets the sums for bits 8 i.. of that half-word.
    pub fn fold(&mut self, row: &[V], _next: *const V, o: &mut [F8]) {
        let mut s = [F::ZERO; 256];
        for g in 0..8 {
            let mut a: [V; 64] = std::array::from_fn(|i| row[64 * g + i]);
            transpose64(&mut a);
            for (i, a) in a.iter().enumerate() {
                for (l, w) in a.words().into_iter().enumerate() {
                    s[64 * (l & 3) + i] += self.0[l >> 2].word(g, w);
                }
            }
        }
        o.iter_mut().zip(s.chunks(8)).for_each(|(o, s)| *o = F8::from_fn(|l| s[l]));
    }
}
