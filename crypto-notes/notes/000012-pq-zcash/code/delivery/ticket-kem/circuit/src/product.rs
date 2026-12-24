//! (S2) as bit constraints: the product P agrees with <W, x> at four points.
//!
//! A word holds one bit of 64 integers. Lane 16 t + a belongs to point t. For each point,
//!   stage 1, in lane a:    sum_b P[16 a + b] lo[b] = q l + r           (lo[b] = c^b)
//!   stage 2, over lanes:   sum_a r hi[a] - sum_e W[e] x[e] = q' l      (hi[a] = c^(16 a))
//! Both equations are doubled and checked modulo a power of two that exceeds every value the two sides can take.
use prover::region::*;

pub const FB: usize = 42; // bits of a field value
pub const PB: usize = 48; // bits of a coefficient of P
const QB: [usize; 2] = [54, 52]; // bits of the signed quotients
/// 2 (16 2^47 2^42 + 2^53 2^42 + 2^42) < 2^98 and 2 (208 2^84 + 2^51 2^42) < 2^96
const MB: [usize; 2] = [98, 96];
const FIRST: u64 = 0x0001_0001_0001_0001; // lane 0 of each point

/// Bits to be added, by weight. Their sum exceeds the intended value by k.
struct Sum { col: Vec<Vec<N>>, k: u128 }
impl Sum {
    fn new(m: usize) -> Sum { Sum { col: vec![vec![]; m], k: 0 } }
    fn put(&mut self, at: usize, b: &[N]) { for (i, &x) in b.iter().enumerate() { if x != 0 && at + i < self.col.len() { self.col[at + i].push(x); } } }
    /// subtracts z 2^at, by adding its complement
    fn sub(&mut self, r: &mut Region, at: usize, z: &[N]) { let n: Vec<N> = z.iter().map(|&x| r.not(x)).collect(); self.put(at, &n); self.k += ((1 << z.len()) - 1) << at; }
    /// Adds (2 a + 1 - 2^n) z for an integer a of n bits. Each pair of bits of a is a digit -3, -1, 1 or 3,
    /// so one AND per bit chooses between z and z3 = 3 z, and a complement gives the sign.
    fn odd_multiple(&mut self, r: &mut Region, a: &[N], z: &[N], z3: &[N]) {
        let d: Vec<N> = (0..z3.len()).map(|i| r.xor(z3[i], *z.get(i).unwrap_or(&0))).collect();
        for g in (0..a.len()).step_by(2) {
            let (one, neg) = (r.xor(a[g], a[g + 1]), r.not(a[g + 1]));
            let row: Vec<N> = (0..z3.len()).map(|i| { let c = r.xor(z3[i], neg); if i == 0 { c } else { let w = r.and(one, d[i], c); r.id(w) } }).collect();
            self.put(g, &row); self.put(g, &[neg]); self.put(g + row.len(), &[a[g + 1]]); self.k += 1 << (g + row.len());
        }
    }
    /// adds 2 a z for a signed a in two's complement
    fn signed(&mut self, r: &mut Region, a: &[N], z: &[N], z3: &[N]) { let mut o = a.to_vec(); let n = o.len() - 1; o[n] = r.not(o[n]); self.odd_multiple(r, &o, z, z3); self.sub(r, 0, z); }
    /// adds 2 a z for an unsigned a
    fn plus(&mut self, r: &mut Region, a: &[N], z: &[N], z3: &[N]) { self.odd_multiple(r, a, z, z3); self.sub(r, 0, z); self.put(a.len(), z); }
    /// adds -2 a z, for a signed or unsigned a: complementing all digits negates the multiple
    fn minus(&mut self, r: &mut Region, a: &[N], z: &[N], z3: &[N], signed: bool) { let n = a.len();
        let o: Vec<N> = (0..n).map(|i| if signed && i + 1 == n { a[i] } else { r.not(a[i]) }).collect();
        self.odd_multiple(r, &o, z, z3); self.put(0, z); if !signed { self.sub(r, n, z); } }
    /// full adders, down to two rows
    fn rows(&mut self, r: &mut Region) -> [Vec<N>; 2] { let m = self.col.len(); let (mut x, mut y) = (vec![], vec![]);
        for k in 0..m { let mut i = 0;
            while self.col[k].len() - i > 2 { let [a, b, c] = [0, 1, 2].map(|j| self.col[k][i + j]); i += 3;
                if k + 1 == m { let u = r.xor(a, b); let u = r.xor(u, c); self.col[k].push(u); } else { let (s, c) = r.fa(a, b, c); self.col[k].push(s); self.col[k + 1].push(c); } }
            x.push(*self.col[k].get(i).unwrap_or(&0)); y.push(*self.col[k].get(i + 1).unwrap_or(&0)); }
        [x, y] }
    /// one row of committed words
    fn words(&mut self, r: &mut Region) -> u32 { let [x, y] = self.rows(r); r.add(&x, &y) }
    /// The intended value is zero. The lanes in mask carry a further excess of extra.
    fn zero(mut self, r: &mut Region, mask: u64, extra: u128) { let [x, y] = self.rows(r);
        let t: Vec<[N; 3]> = (0..x.len()).map(|i| { let bit = |v: u128| 0u64.wrapping_sub((v >> i & 1) as u64);
            let o = r.leaf(0, bit(self.k.wrapping_add(extra)) & mask | bit(self.k) & !mask, 0); let (a, b) = (r.xor(o, y[i]), r.xor(o, x[i])); [a, b, r.xor(a, x[i])] }).collect();
        r.zero(t[0][2]); for i in 0..x.len() - 1 { let c = r.xor(t[i][2], t[i + 1][2]); r.row(t[i][0], t[i][1], c); } }
}
fn ids(r: &mut Region, w: u32, n: usize) -> Vec<N> { (0..n as u32).map(|i| r.id(w + i)).collect() }
fn triple(r: &mut Region, z: &[N]) -> u32 { let (x, y) = ([z, &[0, 0]].concat(), [&[0], z, &[0]].concat()); r.add(&x, &y) }
fn words(r: &mut Region, n: usize, io: bool) -> u32 { let w = r.io.len() as u32; for _ in 0..n { r.word(io); } w }
/// one word whose lane l is bit f(l) of the string that starts at word w, or zero
fn pick(r: &mut Region, f: impl Fn(usize) -> Option<(u32, usize)>) -> N {
    r.gather1((0..64).map(|l| match f(l) { Some((w, i)) => B::W(w + (i / 64) as u32, (i % 64) as u8, false), None => B::W(0, l as u8, true) })) }

/// Values of n ring elements at the four points, as a bit string: bit b of value (e, t) is at 4 n b + n t + e.
pub fn value_words(n: usize) -> usize { (4 * n * FB).div_ceil(64) }
pub fn pack_values(v: &[[u64; 4]]) -> Vec<u64> { let n = v.len(); let mut o = vec![0; value_words(n)];
    for b in 0..FB { for t in 0..4 { for e in 0..n { let i = 4 * n * b + n * t + e; o[i / 64] |= (v[e][t] >> b & 1) << (i % 64); } } } o }
/// Bit j of P[16 a + b] is bit 16 (b / 4) + a of word 4 j + b % 4, so word 4 j + k holds bit j of slice k.
pub fn pack_product(p: &[i64]) -> Vec<u64> { let mut o = vec![0; 4 * PB];
    for j in 0..PB { for (n, c) in p.iter().enumerate() { o[4 * j + n % 4] |= (*c as u64 >> j & 1) << (16 * (n % 16 / 4) + n / 16); } } o }
fn planes(v: &[i128], n: usize) -> Vec<u64> { (0..n).map(|b| v.iter().enumerate().fold(0, |s, (l, x)| s | ((x >> b & 1) as u64) << l)).collect() }
/// The moduli and the powers c^b and c^(16 a), each below 2^42.
#[derive(Clone)] pub struct Table { pub l: [u64; 4], pub lo: [[u64; 16]; 4], pub hi: [[u64; 16]; 4] }
pub const TABLE_WORDS: usize = 2 * FB + 3;
impl Table { pub fn pack(&self) -> Vec<u64> { let f = |x: &[[u64; 16]; 4]| planes(&x.concat().iter().map(|v| *v as i128).collect::<Vec<_>>(), FB); [f(&self.lo), f(&self.hi), pack_values(&[self.l])].concat() } }

/// The constraints, and where their inputs sit. The first four are wired to hash calls, and the rest are hints.
pub struct Product { pub r: Region, pub levels: Vec<usize>, pub p: u32, pub w: Vec<u32>, pub x: u32, pub table: u32, pub q: u32, pub rem: u32, pub q2: u32 }
impl Product {
    /// levels: the number of ring elements in each header of the path
    pub fn new(levels: &[usize]) -> Product { let mut g = Region::new(); let r = &mut g; let n: usize = levels.iter().sum(); assert!(n <= 192);
        let p = words(r, 4 * PB, true); let w: Vec<u32> = levels.iter().map(|&k| words(r, value_words(k), true)).collect();
        let (x, table) = (words(r, value_words(n), true), words(r, TABLE_WORDS, true));
        let (q, rem, q2) = (words(r, QB[0], false), words(r, FB, false), words(r, QB[1], false)); let (lo, hi, lw) = (table, table + FB as u32, table + 2 * FB as u32);
        let l = r.io.len() as u32; for b in 0..FB { let v = pick(r, |k| Some((lw, 4 * b + k / 16))); r.and(0, 0, v); }
        let (lv, lov) = (ids(r, l, FB), ids(r, lo, FB)); let (l3, lo3) = (triple(r, &lv), triple(r, &lov));

        let mut s = Sum::new(MB[0]);
        for b in 0..16 { let a: Vec<N> = (0..PB).map(|j| pick(r, |k| Some((p + (4 * j + b % 4) as u32, 16 * (b / 4) + k % 16)))).collect();
            let mut spread = |w: u32, m: usize| -> Vec<N> { (0..m as u32).map(|i| pick(r, |k| Some((w + i, k / 16 * 16 + b)))).collect() };
            let (z, z3) = (spread(lo, FB), spread(lo3, FB + 2)); s.signed(r, &a, &z, &z3); }
        let (a, z3, rv) = (ids(r, q, QB[0]), ids(r, l3, FB + 2), ids(r, rem, FB)); s.minus(r, &a, &lv, &z3, true); s.sub(r, 1, &rv); s.zero(r, 0, 0);

        let mut s = Sum::new(MB[1]); let z = ids(r, hi, FB); let z3 = triple(r, &z); let z3 = ids(r, z3, FB + 2); s.plus(r, &rv, &z, &z3);
        let place: Vec<(usize, usize)> = levels.iter().enumerate().flat_map(|(j, &k)| (0..k).map(move |e| (j, e))).collect();
        for e0 in (0..n).step_by(16) {
            let a: Vec<N> = (0..FB).map(|b| pick(r, |k| place.get(e0 + k % 16).map(|&(j, e)| (w[j], levels[j] * (4 * b + k / 16) + e)))).collect();
            let z: Vec<N> = (0..FB).map(|b| pick(r, |k| (e0 + k % 16 < n).then(|| (x, n * (4 * b + k / 16) + e0 + k % 16)))).collect();
            let z3 = triple(r, &z); let z3 = ids(r, z3, FB + 2); s.minus(r, &a, &z, &z3, false); }
        // add up the 16 lanes of each point, four at a time
        let (excess, mut t) = (16 * s.k, s.words(r)); let mut s = Sum::new(MB[1]);
        for (step, mask) in [(4, 15 * FIRST), (1, FIRST)] { if step == 1 { t = s.words(r); s = Sum::new(MB[1]); }
            for u in 0..4u8 { let b: Vec<N> = (0..MB[1] as u32).map(|i| r.leaf(t + i, mask << (step * u), (64 - step * u) % 64)).collect(); s.put(0, &b); } }
        let mut first = |w: u32, m: usize| -> Vec<N> { (0..m as u32).map(|i| r.leaf(w + i, FIRST, 0)).collect() };
        let (z, z3) = (first(l, FB), first(l3, FB + 2)); let a = ids(r, q2, QB[1]); s.minus(r, &a, &z, &z3, true); s.zero(r, FIRST, excess);
        Product { r: g, levels: levels.to_vec(), p, w, x, table, q, rem, q2 } }

    /// The input words, with the quotients and remainders that an honest prover computes.
    pub fn inputs(&self, p: &[i64], w: &[[u64; 4]], x: &[[u64; 4]], tb: &Table) -> Vec<u64> { let mut o = vec![0; self.r.io.len()]; o[0] = !0;
        let mut put = |at: u32, v: Vec<u64>| o[at as usize..][..v.len()].copy_from_slice(&v);
        put(self.p, pack_product(p)); put(self.x, pack_values(x)); put(self.table, tb.pack());
        let mut e = 0; for (j, &k) in self.levels.iter().enumerate() { put(self.w[j], pack_values(&w[e..e + k])); e += k; }
        let inner: Vec<i128> = (0..64).map(|k| (0..16).map(|b| p[16 * (k % 16) + b] as i128 * tb.lo[k / 16][b] as i128).sum()).collect();
        let l = |k: usize| tb.l[k / 16] as i128; let rem: Vec<i128> = (0..64).map(|k| inner[k].rem_euclid(l(k))).collect();
        put(self.q, planes(&(0..64).map(|k| inner[k].div_euclid(l(k))).collect::<Vec<_>>(), QB[0])); put(self.rem, planes(&rem, FB));
        let outer = |t: usize| (0..16).map(|a| rem[16 * t + a] * tb.hi[t][a] as i128).sum::<i128>() - w.iter().zip(x).map(|(w, x)| w[t] as i128 * x[t] as i128).sum::<i128>();
        put(self.q2, planes(&(0..64).map(|k| if k % 16 == 0 { outer(k / 16).div_euclid(l(k)) } else { 0 }).collect::<Vec<_>>(), QB[1])); o }
}
/// (S2) on integers
pub fn holds(p: &[i64], w: &[[u64; 4]], x: &[[u64; 4]], tb: &Table) -> bool { (0..4).all(|t| { let l = tb.l[t] as i128;
    let left: i128 = (0..256).map(|n| (p[n] as i128 * tb.lo[t][n % 16] as i128).rem_euclid(l) * tb.hi[t][n / 16] as i128 % l).sum();
    (left - w.iter().zip(x).map(|(w, x)| w[t] as i128 * x[t] as i128 % l).sum::<i128>()) % l == 0 }) }
