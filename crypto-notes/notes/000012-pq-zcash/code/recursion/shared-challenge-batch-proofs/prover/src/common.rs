//! Parameters, transcript, public (challenge-only) data shared by client, aggregator and verifier.
use crate::{block::*, field::*, hash::*};
use std::sync::OnceLock;
pub const M: usize = 25; pub const WU: usize = M + 3; pub const WD: usize = M + 4; pub const ZB: usize = 32; pub const QZ: usize = 64; pub const PI: usize = 64; pub const PAD0: usize = 70; pub const HL: usize = 2 * M + 1;
/// relation identifier; SPOT = private admission positions
pub const REL: u64 = 1; pub const SPOT: usize = 3;
#[derive(Clone, Copy, Debug)]
pub struct Par { pub d3: usize, pub d4: usize, pub t: usize, pub cp: usize, pub e: usize, pub g: u32, pub kap: usize, pub t2: usize, pub e2: usize, pub s0: usize, pub gmax: usize, pub seeded: bool, pub shuffle: bool }
impl Par { pub fn nb(&self) -> usize { 1 << (self.d3 + self.d4) } pub fn lk(&self) -> usize { self.d3 + self.d4 + 3 } pub fn k(&self) -> usize { 1 << self.lk() }
    pub fn sub(&self) -> usize { 3usize.pow(self.e as u32) } pub fn caps(&self) -> usize { self.t * self.cp } pub fn n(&self) -> usize { self.caps() * self.sub() }
    pub fn f(&self) -> usize { let mut f = 0; while 3usize.pow(f) < self.cp { f += 1; } f as usize }
    pub fn ok(&self) -> bool { 3 * self.poff()[4] <= (256 - PAD0) * M && self.gmax <= 128 && self.s0 < self.k() && self.n() < 1 << 30 && self.d3 + self.d4 >= 8 }
    pub fn g1(&self) -> u32 { if self.g >= 16 { 20 } else { self.g } }
    pub fn zl(&self) -> usize { self.k() + self.s0 }
    pub fn lens(&self) -> [usize; 6] { [64, 512, 2 << self.d3, 2 << self.d4, 192, 64] }
    pub fn poff(&self) -> [usize; 5] { let l = self.lens(); [0, l[0], l[0] + l[1], l[0] + l[1] + l[2], l[0] + l[1] + l[2] + l[3]] }
    pub fn words(&self) -> [u64; 8] { [self.d3 as u64 | (self.d4 as u64) << 8 | (self.s0 as u64) << 16, self.t as u64, self.cp as u64, self.e as u64, self.g as u64 | (self.gmax as u64) << 8 | REL << 16, self.kap as u64, self.t2 as u64, self.e2 as u64 | (self.seeded as u64) << 8] } }
pub fn wi(blk: usize, j: usize) -> usize { (blk * 8 + (j & 7)) * WD + (j >> 3) }
pub fn pad_at(q: usize, s: usize) -> (usize, usize) { let w = 3 * q + s; (w % M, PAD0 + w / M) }
pub const YS: [F; 3] = [F::ONE, F::Y, F::Y2];
#[derive(Clone)] pub struct Tr { pub st: Dg, pub c: u64, pub calls: usize }
impl Tr { pub fn new() -> Self { Tr { st: [0; 4], c: 0, calls: 0 } }
    /// every absorb has a length fixed by the parameters and by counts absorbed earlier
    pub fn absorb(&mut self, w: &[u64]) { for ch in w.chunks(8) { let mut m = [0; 8]; m[..ch.len()].copy_from_slice(ch); self.st = h(tweak(T_TR, 0, 0, self.c), &self.st, &m); self.c += 1; self.calls += 1; } }
    pub fn absorb_f(&mut self, v: &[F]) { self.absorb(&v.iter().flat_map(|x| x.0).collect::<Vec<_>>()) }
    pub fn sq(&mut self, i: u64) -> Dg { self.calls += 1; h(tweak(T_TR, 1, i, self.c), &self.st, &[0; 8]) }
    pub fn ch(&mut self, n: usize) -> Vec<F> { (0..n).map(|i| { let d = self.sq(i as u64); F([d[0], d[1], d[2]]) }).collect() }
    pub fn grind(&mut self, g: u32) -> u64 { let n = grind(tweak(T_TR, 0, 0, self.c), &self.st, &[0; 8], g).unwrap(); assert!(self.pow(n, g)); n }
    pub fn pow(&mut self, n: u64, g: u32) -> bool { self.absorb(&[0, 0, 0, 0, 0, 0, 0, n]); self.st[0] & ((1 << g) - 1) == 0 }
    /// one position per stratum
    pub fn pos(&mut self, t: usize, sz: usize) -> Vec<usize> { let mut o = vec![]; for i in 0..(t + 3) / 4 { o.extend(self.sq(i as u64)); } (0..t).map(|j| j * sz + (o[j] % sz as u64) as usize).collect() } }
pub fn dot(a: &[F], b: &[F]) -> F { let mut w = Wide::zero(); for (x, y) in a.iter().zip(b) { w.acc(x.wide(y)); } w.red() }
pub fn dotk(a: &[F], b: &[u64]) -> F { let mut w = Wide::zero(); for (x, y) in a.iter().zip(b) { w.acc(x.widek(*y)); } w.red() }
pub fn kdot(a: &[u64], b: &[u64]) -> u64 { unsafe { use std::arch::x86_64::*; let mut s = _mm_setzero_si128(); for (x, y) in a.iter().zip(b) { s = _mm_xor_si128(s, kwide(*x, *y)); } kred(s) } }
pub fn pows(x: F, n: usize) -> Vec<F> { let mut o = vec![F::ONE; n]; for i in 1..n { o[i] = o[i - 1] * x; } o }
fn allbut(n: usize, z: F) -> Vec<F> { let d: Vec<F> = (0..n).map(|i| z + F::k(omega(i as u64))).collect(); let mut pre = vec![F::ONE; n + 1]; for i in 0..n { pre[i + 1] = pre[i] * d[i]; }
    let mut o = vec![F::ZERO; n]; let mut s = F::ONE; for i in (0..n).rev() { o[i] = pre[i] * s; s = s * d[i]; } o }
/// Lagrange basis on the Cantor subspace of dimension d
pub fn lag(d: usize, z: F) -> Vec<F> { allbut(1 << d, z) }
/// Lagrange basis on w_0..w_{n-1}
pub fn lagp(n: usize, z: F) -> Vec<F> { allbut(n, z).iter().enumerate().map(|(i, a)| a.mulk(kinv((0..n).filter(|&j| j != i).fold(1, |p, j| kmul(p, omega((i ^ j) as u64)))))).collect() }
/// tensor (1, s_b(z)) for z in F
pub fn tens(z: F, m: usize, sc: F) -> Vec<F> { let mut t = vec![sc; 1 << m]; let mut s = z; for b in 0..m { for i in 0..1 << b { t[i + (1 << b)] = t[i] * s; } s = s.sq() + s; } t }
pub struct Fr { tab: Vec<u64>, pub xp: Vec<[u64; 64]>, pub dp: Vec<[u64; 64]> }
/// xp[j][i] = (X^i)^(2^j), dp[j][i] = dual_i^(2^j), tab: byte tables of x -> x^(2^-j) on K
pub fn fr() -> &'static Fr { static C: OnceLock<Fr> = OnceLock::new(); C.get_or_init(|| { let mo = moore(); let mut tab = vec![0u64; 64 * 2048];
    for j in 0..64 { for g in 0..8 { for v in 1..256usize { tab[j * 2048 + g * 256 + v] = tab[j * 2048 + g * 256 + (v & (v - 1))] ^ mo[j][g * 8 + v.trailing_zeros() as usize]; } } }
    let xp: Vec<[u64; 64]> = (0..64).map(|j| mo[(64 - j) % 64]).collect();
    let tr = |x: u64| { let (mut s, mut v) = (0, x); for _ in 0..64 { s ^= v; v = kmul(v, v); } s };
    let mut r: Vec<(u64, u64)> = (0..64).map(|a| ((0..64).fold(0, |s, i| s | tr(kmul(1 << a, 1 << i)) << i), 1u64 << a)).collect();
    for c in 0..64 { let p = (c..64).find(|&i| r[i].0 >> c & 1 == 1).unwrap(); r.swap(c, p); for i in 0..64 { if i != c && r[i].0 >> c & 1 == 1 { let q = r[c]; r[i].0 ^= q.0; r[i].1 ^= q.1; } } }
    let mut dp = vec![[0u64; 64]; 64]; for i in 0..64 { let mut v = r[i].1; for j in 0..64 { dp[j][i] = v; v = kmul(v, v); } }
    Fr { tab, xp, dp } }) }
/// x^(2^-j), 0 <= j < 64
#[inline] pub fn ifrob(j: usize, x: F) -> F { let t = &fr().tab[j * 2048..(j + 1) * 2048];
    let k = |w: u64| (0..8).fold(0, |s, g| s ^ t[g * 256 + (w >> (8 * g) & 255) as usize]);
    let mut a = [k(x.0[0]), k(x.0[1]), k(x.0[2])]; for _ in 0..(3 - j % 3) % 3 { a = [a[0], a[2], a[1] ^ a[2]]; } F(a) }
/// sum_j y_j^(2^j)
pub fn fsum(y: &[F]) -> F { y.iter().rev().fold(F::ZERO, |s, v| s.sq() + *v) }
/// Demo relation: one ternary Merkle path over all real blocks, private positions; x = final digest.
/// Each glue row: XOR of words = constant (Ok) or public word (Err).
pub fn glue(p: &Par) -> Vec<(Vec<(usize, usize)>, Result<u64, usize>)> { let mut g = vec![];
    for b in ZB..p.nb() { g.push((vec![(b, J_T)], Ok(tweak(T_APP, 0, 0, b as u64)))); g.push((vec![(b, J_LF)], Ok(LF)));
        for w in 0..4 { if b + 1 < p.nb() { g.push((vec![(b, J_OUT + w), (b + 1, J_CUR + w)], Ok(0))); } else { g.push((vec![(b, J_OUT + w)], Err(w))); } } } g }
/// Public data after z4.
pub struct Pub4 { pub e: Vec<F>, pub ci: Vec<F>, pub lam: [Vec<F>; 4], pub tau: [Vec<F>; 3] }
pub fn taus(p: &Par, tau: &[F]) -> [Vec<F>; 3] { [eq_table(&tau[..8], F::ONE), eq_table(&tau[8..8 + p.d3], F::ONE), eq_table(&tau[8 + p.d3..], F::ONE)] }
pub fn pub4(p: &Par, tau: &[F], z: &[F]) -> Pub4 { let (l1, l2, l3, l4) = (lag(6, z[0]), lag(8, z[1]), lag(p.d3, z[2]), lag(p.d4, z[3]));
    let e = (0..p.nb()).map(|b| if b < ZB { F::ZERO } else { l3[b & ((1 << p.d3) - 1)] * l4[b >> p.d3] }).collect();
    let mut ci = vec![F::ZERO; 3 * 64 * NW]; // ci[(m*64+j)*NW+word] = c_{word,j}^(2^-j)
    for m in 0..3 { let a = left_mul(m, &l1, &l2);
        for w in 0..NW { let col: [F; 64] = std::array::from_fn(|i| a[ix(w, i)]); if col.iter().all(|x| x.is_zero()) { continue; }
            for j in 0..64 { ci[(m * 64 + j) * NW + w] = dotk(&col, &fr().dp[j]); } }
        for j in 0..64 { for w in 0..NW { let q = (m * 64 + j) * NW + w; ci[q] = ifrob(j, ci[q]); } } }
    Pub4 { e, ci, lam: [lag(7, z[0])[64..].to_vec(), lag(9, z[1]), lag(p.d3 + 1, z[2]), lag(p.d4 + 1, z[3])], tau: taus(p, tau) } }
/// u^T times matrix k, with u = lo(bit) x ew(word)
fn left_mul(k: usize, lo: &[F], ew: &[F]) -> Vec<F> { let m = mats(); let mut o = vec![F::ZERO; 1 << 14];
    for i in 0..64 { for j in 0..RW { let r = ix(j, i); let (s, e) = (m.ptr[k][r] as usize, m.ptr[k][r + 1] as usize); if s < e { let u = lo[i] * ew[j]; for &y in &m.col[k][s..e] { o[y as usize] += u; } } } } o }
/// The client's public abort test after z4 (needed for zero knowledge only).
pub fn zk_ok(q: &Pub4) -> bool { rank_f2(&q.e) == 192 && [J_DX, J_DY, J_DZ].iter().enumerate().all(|(m, &w)| (0..64).all(|j| !q.ci[(m * 64 + j) * NW + w].is_zero())) }
/// Public data after (sigma, tau').
pub struct Pub5 { pub kap: Vec<F>, pub sp: Vec<(usize, usize, F)>, pub mw: Vec<F>, pub sy: Vec<F>, pub v0: F, pub vx: [F; 4] }
pub fn pub5(p: &Par, q: &Pub4, sg: F, tg: F) -> Pub5 { let s = pows(sg, 197); let sy = s[5..].to_vec(); let o = p.poff();
    let mut kap = vec![F::ZERO; 64 * NW]; for m in 0..3 { for j in 0..64 { for w in 0..NW { kap[j * NW + w] += sy[m * 64 + j] * q.ci[(m * 64 + j) * NW + w]; } } }
    let mut mw = vec![F::ZERO; o[4]];
    for r in 0..3 { for (i, l) in q.lam[r].iter().enumerate() { mw[o[r] + i] += s[2 + r] * *l; } for (i, l) in q.tau[r].iter().enumerate() { mw[o[r + 1] + i] += s[2 + r] * *l; } }
    let mut sp = vec![]; for i in 0..o[4] { let w = mw[i] + if i >= o[3] { sy[128] * q.lam[3][i - o[3]] } else { F::ZERO }; for k in 0..3 { let (r, c) = pad_at(i, k); sp.push((r, c, w * YS[k])); } }
    let (mut c, mut v0, mut vx) = (s[1], F::ZERO, [F::ZERO; 4]);
    for (ws, rhs) in glue(p) { for (b, j) in ws { sp.push((j >> 3, b * 8 + (j & 7), c)); } match rhs { Ok(k) => v0 += c.mulk(k), Err(w) => vx[w] += c } c = c * tg; }
    Pub5 { kap, sp, mw, sy, v0, vx } }
/// omega'(r): the weight vector on u
pub fn omega_r(p: &Par, q: &Pub4, s: &Pub5, r: F) -> Vec<F> { let lw = lagp(M, r); let mut o = vec![F::ZERO; p.k()];
    let kr: Vec<Vec<F>> = (0..8).map(|lo| (0..64).map(|j| (0..M).fold(F::ZERO, |a, l| a + lw[l] * s.kap[j * NW + l * 8 + lo])).collect()).collect();
    for b in ZB..p.nb() { let mut ej = [q.e[b]; 64]; for j in 1..64 { ej[j] = ifrob(1, ej[j - 1]); } for lo in 0..8 { o[b * 8 + lo] = dot(&ej, &kr[lo]); } }
    for &(l, c, w) in &s.sp { o[c] += lw[l] * w; }
    let rm = pows(r, M + 1)[M]; for k in 0..3 { o[PI + k] = YS[k]; o[PI + 3 + k] = YS[k] * rm; } o }
/// pin challenge: WU polynomials of degree <= s0 (novel basis), layout [coefficient][32], zero padded to 2^lc coefficients
pub fn pin_c(p: &Par, seed: &Dg) -> (Vec<u64>, usize) { let lc = (p.s0 + 1).next_power_of_two().trailing_zeros() as usize;
    if p.seeded { let r = prg(seed, 77, 2 * (p.s0 + 1)); let mut c = vec![0u64; (32 << lc) + 16]; for j in 0..=p.s0 { let mut v = r[2 * j]; for l in 0..WU { c[j * 32 + l] = v; v = kmul(v, r[2 * j + 1]); } } return (c, lc); }
    let mut c = prg(seed, 77, (p.s0 + 1) * 32); c.resize((32 << lc) + 16, 0); (c, lc) }
/// coefficients folding a 28-word column
pub fn fold_w(r: F) -> Vec<F> { let mut l = lagp(M + 1, r); let g = l[M]; l.push(g * F::Y); l.push(g * F::Y2); l }
#[derive(Clone, Copy)] pub struct Instant(f64);
extern "C" { fn clock_gettime(c: i32, t: *mut [i64; 2]) -> i32; }
impl Instant { pub fn now() -> Self { let mut t = [0i64; 2]; unsafe { clock_gettime(2, &mut t); } Instant(t[0] as f64 + t[1] as f64 * 1e-9) }
  pub fn elapsed(&self) -> std::time::Duration { std::time::Duration::from_secs_f64(Self::now().0 - self.0) } }
