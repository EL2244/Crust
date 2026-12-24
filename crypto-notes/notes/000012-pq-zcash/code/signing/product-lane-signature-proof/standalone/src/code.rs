//! The Reed-Solomon code, the Merkle trees and the pin (steps 0 and 9).
use crate::field::*;
use crate::oracle::*;
use prover::hash::{compress16, V};
use std::arch::x86_64::*;

/// A row of the table, as coefficients of chi_0, ..., chi_255.
pub type Row = [u64; 256];
#[derive(Clone, Copy, Debug)]
pub struct Domain { pub shape: u64, pub t: usize, pub d: usize }
const ZERO: Dg = [0; 4];

/// From coefficients to values at omega_0, ..., omega_255, and back.
pub fn fft(a: &mut Row) { for i in (0..8).rev() { for s in (0..256).step_by(2 << i) { let w = omega(s as u64 >> i); for j in s..s + (1 << i) { a[j] ^= kmul(w, a[j + (1 << i)]); a[j + (1 << i)] ^= a[j]; } } } }
pub fn ifft(a: &mut Row) { for i in 0..8 { for s in (0..256).step_by(2 << i) { let w = omega(s as u64 >> i); for j in s..s + (1 << i) { a[j + (1 << i)] ^= a[j]; a[j] ^= kmul(w, a[j + (1 << i)]); } } } }
/// chi_p(omega_x) for all p.
pub fn chi(x: u64) -> Row { let mut c = [1; 256]; for b in 0..8 { let s = omega(x >> b); for p in 0..1 << b { c[p + (1 << b)] = kmul(c[p], s); } } c }
pub fn eval(row: &[u64], chi: &Row) -> u64 { row.iter().zip(chi).fold(0, |a, (&r, &c)| a ^ kmul(r, c)) }

fn leaf_tweak(shape: u64, x: u64, call: usize) -> u64 { tweak(Kind::Leaf, shape, x << 3 | call as u64) }
fn node_tweak(shape: u64, level: usize, x: u64) -> u64 { tweak(Kind::Node, shape, (level as u64) << 18 | x >> level) }
/// The inputs of a leaf's chain of calls: 12 words in the first, and 8 in each later one under the previous digest.
pub fn leaf(shape: u64, x: u64, symbol: &[u64], mut h: impl FnMut(u64, &Dg, &[u64; 8]) -> Dg) -> Dg {
    symbol[4..].chunks(8).enumerate().fold(symbol[..4].try_into().unwrap(), |k, (c, m)| h(leaf_tweak(shape, x, c), &k, &std::array::from_fn(|i| *m.get(i).unwrap_or(&0))))
}
fn node(o: &Oracle, shape: u64, level: usize, x: u64, l: &Dg, r: &Dg) -> Dg { o.h(node_tweak(shape, level, x), &ZERO, &std::array::from_fn(|i| if i < 4 { l[i] } else { r[i - 4] })) }
/// The root of a stratum's tree, from the leaf at x and its path.
pub fn climb(o: &Oracle, shape: u64, x: u64, leaf: Dg, path: &[u64]) -> Dg {
    path.chunks(4).enumerate().fold(leaf, |a, (l, s)| { let s = s.try_into().unwrap(); if x >> l & 1 == 0 { node(o, shape, l + 1, x, &a, s) } else { node(o, shape, l + 1, x, s, &a) } })
}
pub fn chain_roots(o: &Oracle, shape: u64, roots: &[Dg]) -> Dg {
    roots.chunks(2).enumerate().fold(ZERO, |k, (i, r)| o.h(tweak(Kind::Roots, shape, i as u64), &k, &std::array::from_fn(|j| r.get(j / 4).map_or(0, |d| d[j % 4]))))
}

/// The levels of all t trees from a given level up. Entry i of a level is the node above the points from 2^d + i 2^level on.
pub struct Trees { dom: Domain, from: usize, levels: Vec<Vec<Dg>>, pub root: Dg }
impl Trees {
    pub fn new(o: &Oracle, dom: Domain, from: usize, nodes: Vec<Dg>) -> Trees {
        let mut levels = vec![nodes];
        for l in from + 1..=dom.d {
            let up = levels.last().unwrap().chunks(2).enumerate().map(|(i, c)| node(o, dom.shape, l, (1 << dom.d) + ((i as u64) << l), &c[0], &c[1])).collect();
            levels.push(up);
        }
        Trees { dom, from, root: chain_roots(o, dom.shape, levels.last().unwrap()), levels }
    }
    pub fn path(&self, x: u64) -> Vec<u64> { (self.from..self.dom.d).flat_map(|l| self.levels[l - self.from][((x - (1 << self.dom.d)) >> l ^ 1) as usize]).collect() }
    pub fn bottom(&self, x: u64) -> Dg { self.levels[0][((x - (1 << self.dom.d)) >> self.from) as usize] }
}

/// Four layers of butterflies on 16 vectors, of which those from used on are zero. Block n has the twiddle w(n) and the halves 2n and 2n + 1.
#[inline(always)]
unsafe fn four_layers(mut x: [V; 16], w: impl Fn(usize) -> V, n: usize, used: usize) -> [V; 16] {
    macro_rules! layer { ($i:expr) => { for b in 0..8 >> $i { let w = w((n << (3 - $i)) + b); for k in (b << ($i + 1))..(b << ($i + 1)) + (1 << $i) {
        if $i < 3 || k + 8 < used { x[k] = _mm512_xor_si512(x[k], kmul8(w, x[k + (1 << $i)])); }
        x[k + (1 << $i)] = _mm512_xor_si512(x[k + (1 << $i)], x[k]);
    } } } }
    layer!(3); layer!(2); layer!(1); layer!(0);
    x
}
/// Sixteen cosets of 256 points, one to a lane: encodes the rows on them, and hashes the leaves and eight levels of nodes.
/// Node j of level l is at 512 - (512 >> l) + j in the result, as eight vectors of 32-bit words.
pub struct Cosets { values: Vec<[V; 2]>, message: Vec<[V; 16]>, pub nodes: Vec<[V; 8]> }
impl Cosets {
    pub fn new() -> Cosets { unsafe { let z = _mm512_setzero_si512(); Cosets { values: vec![[z; 2]; 256], message: vec![[z; 16]; 256], nodes: vec![[z; 8]; 511] } } }
    pub fn hash(&mut self, rows: &[Row], width: &[usize], shape: u64, coset: &[u64; 16]) { unsafe {
        let lanes = |f: &dyn Fn(u64) -> u64| -> [V; 2] { std::mem::transmute(coset.map(f)) };
        let halves = |v: [V; 2]| { let i = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
            (_mm512_permutex2var_epi32(v[0], i, v[1]), _mm512_permutex2var_epi32(v[0], _mm512_add_epi32(i, _mm512_set1_epi32(1)), v[1])) };
        // The twiddle of the block at s in layer i is omega of (256 c + s) >> i.
        let mut twiddle = vec![];
        for i in (0..8).rev() { let base = lanes(&|c| omega(c << (8 - i)));
            for s in (0..256).step_by(2 << i) { let w = _mm512_set1_epi64(omega(s >> i) as i64); twiddle.push(base.map(|b| _mm512_xor_si512(b, w))); } }
        for (r, row) in rows.iter().enumerate() {
            let a = &mut self.values[..256];
            for h in 0..2 {
                for j in 0..16 { // layers 7 to 4, on coefficients of which those from width[r] on are zero
                    let x = four_layers(std::array::from_fn(|k| _mm512_set1_epi64(row[j + 16 * k] as i64)), |n| twiddle[n - 1][h], 1, (width[r] - j).div_ceil(16));
                    for k in 0..16 { a[j + 16 * k][h] = x[k]; }
                }
                for (b, block) in a.chunks_exact_mut(16).enumerate() {
                    let x = four_layers(std::array::from_fn(|k| block[k][h]), |n| twiddle[n - 1][h], 16 + b, 16);
                    for k in 0..16 { block[k][h] = x[k]; }
                }
            }
            if r < 4 { for p in 0..256 { (self.nodes[p][2 * r], self.nodes[p][2 * r + 1]) = halves(a[p]); } continue; }
            let slot = (r - 4) % 8;
            for p in 0..256 { (self.message[p][2 * slot], self.message[p][2 * slot + 1]) = halves(a[p]); }
            if slot < 7 && r + 1 < rows.len() { continue; }
            let (lo, hi) = halves(lanes(&|c| leaf_tweak(shape, c << 8, (r - 4) / 8)));
            for p in 0..256 {
                self.message[p][2 * slot + 2..].fill(_mm512_setzero_si512());
                let o = compress16(&self.nodes[p], &self.message[p], lo, _mm512_add_epi32(hi, _mm512_set1_epi32((p as i32) << 5)));
                self.nodes[p].copy_from_slice(&o[..8]);
            }
        }
        let (mut below, mut at) = (0, 256);
        for l in 1..=8 {
            let (lo, hi) = halves(lanes(&|c| node_tweak(shape, l, c << 8)));
            for j in 0..256 >> l {
                let m = std::array::from_fn(|i| self.nodes[below + 2 * j + i / 8][i % 8]);
                let o = compress16(&[_mm512_setzero_si512(); 8], &m, lo, _mm512_add_epi32(hi, _mm512_set1_epi32((j as i32) << 2)));
                self.nodes[at + j].copy_from_slice(&o[..8]);
            }
            (below, at) = (at, at + (256 >> l));
        }
    } }
    pub fn node(&self, level: usize, j: usize, lane: usize) -> Dg {
        let v: [[u32; 16]; 8] = unsafe { std::mem::transmute(self.nodes[512 - (512 >> level) + j]) };
        std::array::from_fn(|i| v[2 * i][lane] as u64 | (v[2 * i + 1][lane] as u64) << 32)
    }
}
/// The nodes of level 8 over the whole domain.
pub fn coset_roots(rows: &[Row], width: &[usize], dom: Domain) -> Vec<Dg> {
    let (mut c, first) = (Cosets::new(), 1u64 << (dom.d - 8));
    let all: Vec<u64> = (first..first * (dom.t as u64 + 1)).collect();
    all.chunks(16).flat_map(|s| { c.hash(rows, width, dom.shape, &std::array::from_fn(|i| s[i.min(s.len() - 1)])); (0..s.len()).map(|i| c.node(8, 0, i)).collect::<Vec<_>>() }).collect()
}
/// The lowest eight siblings on the path of each point. They are not stored, so their cosets are hashed again.
pub fn low_paths(rows: &[Row], width: &[usize], shape: u64, points: &[u64]) -> Vec<Vec<u64>> {
    let mut c = Cosets::new();
    points.chunks(16).flat_map(|s| { c.hash(rows, width, shape, &std::array::from_fn(|i| s[i.min(s.len() - 1)] >> 8));
        s.iter().enumerate().map(|(i, &x)| (0..8).flat_map(|l| c.node(l, (x as usize & 255) >> l ^ 1, i)).collect()).collect::<Vec<_>>() }).collect()
}

/// The seed (y_j, a_j) of the pin.
pub struct Pin(pub Vec<(u64, u64)>);
impl Pin {
    /// The sum of z_i u_i at the point omega, for values u_1, ..., u_w.
    pub fn at(&self, omega: u64, u: &[u64]) -> u64 {
        self.0.iter().rev().fold(0, |s, &(y, a)| kmul(s, omega) ^ kmul(y, u.iter().rev().fold(0, |v, &ui| kmul(v, a) ^ ui)))
    }
    /// The sum of z_i U_i as a polynomial, through its values on the first 256 points.
    pub fn combine(&self, u: &[Row]) -> Row {
        let points: Row = std::array::from_fn(|x| omega(x as u64));
        let times = |a: &mut Row, b: &dyn Fn(usize) -> V, c: &Row| unsafe { for i in (0..256).step_by(8) { let p = a[i..].as_mut_ptr() as *mut V;
            _mm512_storeu_si512(p, _mm512_xor_si512(kmul8(_mm512_loadu_si512(p), b(i)), _mm512_loadu_si512(c[i..].as_ptr() as *const V))); } };
        let values: Vec<Row> = u.iter().map(|r| { let mut v = *r; fft(&mut v); v }).collect();
        let mut sum = [0; 256];
        for &(y, a) in self.0.iter().rev() { unsafe {
            let mut v = [0; 256];
            for ui in values.iter().rev() { times(&mut v, &|_| _mm512_set1_epi64(a as i64), ui); }
            times(&mut v, &|_| _mm512_set1_epi64(y as i64), &[0; 256]);
            times(&mut sum, &|i| _mm512_loadu_si512(points[i..].as_ptr() as *const V), &v);
        } }
        ifft(&mut sum);
        sum
    }
}
