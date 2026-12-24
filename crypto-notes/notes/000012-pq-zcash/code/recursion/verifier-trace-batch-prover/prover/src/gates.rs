//! Steps 6 and 7 on the prover's side: the cubic rounds on the gates, and the weights Omega_1.
use crate::{bases::*, block::*, buf::Buf, embed::*, f8::*, shape::*, sumcheck::*, weights::*, *};
use std::arch::x86_64::*;
/// On the variables not yet bound, Omega is a sum over the keys B of L_B(k_B(pos) X^(b + shift)), where L_B(k) = sum_j lc[B][j] k^(2^j) is linear over F2.
/// So the 64 values for b < 64 are sums of windows of the table s -> L_B(X^s), one window for each bit of the key, looked up four bits at a time.
pub struct Omega { lc: [[F; 8]; 8], xs: Vec<[u64; 8]>, nib: Buf<[[[u64; 144]; 32]; 3]> }
impl Omega {
    pub fn new() -> Omega { let mut x = 1; Omega { lc: [[F::ZERO; 8]; 8], xs: (0..144).map(|_| { let r = std::array::from_fn(|j| ksq(x, j)); x = kmul(x, 2); r }).collect(), nib: Buf::new(8) } }
    pub fn start(&mut self, wt: &Weights, gz: &[F; 8]) { for j in 0..8 { for (b, mu) in wt.mu(j).iter().enumerate() { self.lc[b][j] = gz[j] * *mu; } } self.tables(); }
    /// Binds coordinate s of pos to r.
    pub fn bind(&mut self, wt: &Weights, s: usize, r: F) { for b in 0..8 { for j in 0..8 { self.lc[b][j] = self.lc[b][j] * eq1(r, F::k(wt.rho[b][s + j])); } } self.tables(); }
    fn tables(&mut self) { for b in 0..8 { let t: Vec<F> = self.xs.iter().map(|x| { let mut w = Wide::zero(); for j in 0..8 { w.acc(self.lc[b][j].widek(x[j])); } w.red() }).collect();
        for l in 0..3 { let n = &mut self.nib[b][l]; for v in 1..16usize { let s0 = v.trailing_zeros() as usize; for s in 0..140 { n[v][s] = n[v & (v - 1)][s] ^ t[s + s0].0[l]; } for s in 0..136 { n[16 + v][s] = n[v][s + 4]; } } } } }
    /// keys[B][2 u + half] for N / 2 blocks u; out[u][column][4 iota + i] receives the weights of the bits 8 i to 8 i + 7.
    #[inline(never)] unsafe fn fill<const N: usize>(&self, keys: &[[u64; N]; 8], out: *mut [[F8; 24]; 4]) { let mut par = [[[[0u64; 72]; 3]; N]; 2];
        for b in (0..8).rev() { for l in 0..3 { let n = &self.nib[b][l]; for e in 0..N { let (mut k, mut a) = (keys[b][e], [zero(); 9]);
            if b < 6 { for i in 0..8 { a[i] = x2(_mm512_loadu_si512(par[0][e][l].as_ptr().add(8 * i) as _), _mm512_loadu_si512(par[1][e][l].as_ptr().add(8 * i + 5 - b) as _)); } }
            for s in 0..8 { let (p, q) = ((n[k as usize & 15].as_ptr() as *const V).add(s), (n[16 + (k as usize >> 4 & 15)].as_ptr() as *const V).add(s)); k >>= 8;
                for i in 0..8 { a[i] = x3(a[i], *p.add(i), *q.add(i)); } if b == 7 { a[8] = x3(a[8], *p.add(8), *q.add(8)); } }
            if b < 6 { for i in 0..8 { (*out.add(e / 2))[2 * (e % 2) + i / 4][4 * b + i % 4].0[l] = a[i]; } } else { for i in 0..9 { _mm512_storeu_si512(par[b - 6][e][l].as_mut_ptr().add(8 * i) as _, a[i]); } } } } } }
}
fn keys<const N: usize>(low: &[Vec<u64>], tile: impl Fn(usize, usize) -> u64, e_in: impl Fn(usize) -> usize, g: usize) -> [[u64; N]; 8] {
    std::array::from_fn(|b| std::array::from_fn(|i| kmul(tile(b, i / 2), low[b][i % 2 + 2 * e_in(i / 2) + 8 * g]))) }
type Abc = [[F8; 24]; 3];
/// The a, b and c of column c in half-round h (or group 14 if h = 14, which also starts the state), from the row f.
#[inline(always)] unsafe fn column(f: &[F8], st: &mut [[[V; 4]; 16]; 3], h: usize, c: usize, o: &mut Abc) { let z = zero();
    for l in 0..3 { let w = |q: usize| -> [V; 4] { std::array::from_fn(|i| f.get_unchecked(4 * q + i).0[l]) }; let s = &mut st[l];
        if h == 14 { let q: [u64; 8] = std::mem::transmute(w(4 * S_CTR + 3)[3]); let t = w(4 * S_CTR + c);
            (s[c], s[4 + c], s[12 + c]) = (w(4 * S_CV + c), w(4 * S_CV + 4 + c), if c < 2 { t } else { [t[0], z, z, z] });
            s[8 + c] = std::array::from_fn(|i| _mm512_maskz_set1_epi64((IV[c] >> (8 * i)) as u8, (l == 0) as i64));
            for j in 0..6 { let (x, y) = (w(4 * SEL[j] + c), w(4 * (S_CUR + j % 2) + c)); for i in 0..4 { o[0][4 * j + i].0[l] = bc(q[1 + j]); o[1][4 * j + i].0[l] = x2(x[i], y[i]); o[2][4 * j + i].0[l] = z; } } continue; }
        let (r, m) = wires(h, c); let [mut a, mut b, mut cc, mut d] = r.map(|i| s[i]); let m = m.map(|i| w(4 * S_MSG + i));
        macro_rules! add { ($j:expr, $x:ident, $y:expr) => {{ let k = w(24 * h + 4 * $j + c); for i in 0..4 { let up = _mm512_alignr_epi64(k[i], if i > 0 { k[i - 1] } else { z }, 7); let u = x2($x[i], up);
            o[0][4 * $j + i].0[l] = u; o[1][4 * $j + i].0[l] = x2($y[i], up); o[2][4 * $j + i].0[l] = x2(k[i], up); $x[i] = x2(u, $y[i]); } }} }
        macro_rules! rot { ($x:ident, $y:ident, $r:literal) => {{ let t: [V; 4] = std::array::from_fn(|i| x2($x[i], $y[i])); $x = std::array::from_fn(|i| _mm512_alignr_epi64(t[(i + $r / 8 + 1) & 3], t[(i + $r / 8) & 3], $r & 7)); }} }
        add!(0, a, b); add!(1, a, m[0]); rot!(d, a, 16); add!(2, cc, d); rot!(b, cc, 12); add!(3, a, b); add!(4, a, m[1]); rot!(d, a, 8); add!(5, cc, d); rot!(b, cc, 7);
        (s[r[0]], s[r[1]], s[r[2]], s[r[3]]) = (a, b, cc, d); } }
/// The sums for the cubic round on tile variable k. f holds 2^(tau - k) tiles of four rows.
pub fn tile_round(om: &Omega, wt: &Weights, f: &[F8], k: usize) -> Cubic { unsafe {
    let (low, tile): (Vec<_>, Vec<_>) = wt.rho.iter().map(|r| (eq_k(&r[..7]), eq_k(&r[7 + k..7 + wt.tau]))).unzip();
    let (mut cu, mut st, mut ab, mut w) = (Cubic::new(), [[[[zero(); 4]; 16]; 3]; 4], [[[F8::zero(); 24]; 3]; 2], [[[F8::zero(); 24]; 4]; 4]);
    for (t, f) in f.chunks(8 * ROW).enumerate() { for m in 0..2 { for h in [14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] { // block u = 2 n + side
        om.fill::<8>(&keys(&low, |b, u| tile[b][2 * t + u % 2], |u| 2 * m + u / 2, h), w.as_mut_ptr());
        for n in 0..2 { for c in 0..4 { for s in 0..2 { column(&f[ROW * (4 * s + 2 * m + n)..][..ROW], &mut st[2 * n + s], h, c, &mut ab[s]); }
            let mut x = cu; for i in 0..24 { x.acc([&ab[0][0][i], &ab[1][0][i]], [&ab[0][1][i], &ab[1][1][i]], [&ab[0][2][i], &ab[1][2][i]], [&w[2 * n][c][i], &w[2 * n + 1][c][i]]); } cu = x; } } } } }
    cu } } // group 15 adds nothing on a valid trace
/// Folds pairs of tiles in place.
pub fn fold_tiles(f: &mut [F8], r: F) { let r = F8::splat(r); for t in 0..f.len() / (8 * ROW) { for i in 0..4 * ROW { f[4 * ROW * t + i] = f[8 * ROW * t + i].fold(&f[8 * ROW * t + 4 * ROW + i], &r); } } }
/// The tables a, b, c, Omega over gate + 2^14 e_in, once the tile variables are bound.
pub fn gate_tables(om: &Omega, wt: &Weights, f: &[F8]) -> [Vec<F8>; 4] { let mut o: [Vec<F8>; 4] = Default::default();
    for r in f.chunks(ROW) { for (t, v) in o.iter_mut().zip(forward(&unpack(r), F::ONE)) { t.extend(pack(&v)); } }
    let low: Vec<_> = wt.rho.iter().map(|r| eq_k(&r[..7])).collect(); o[3] = vec![F8::zero(); 4 * GATES / 8]; let mut w = [[[F8::zero(); 24]; 4]; 4];
    for g in 0..16 { unsafe { om.fill::<8>(&keys(&low, |_, _| 1, |u| u, g), w.as_mut_ptr()); }
        for u in 0..4 { for c in 0..4 { for i in 0..if g < 15 { 24 } else { 8 } { o[3][2048 * u + 128 * g + 16 * (i / 4) + 4 * c + i % 4] = w[u][c][i]; } } } } o }
/// For each conjugate j and tile, the sum of Omega' f_0 over the other variables, less the factor for the tile: flat[(j << tau) + tile].
pub fn wired_sums(wt: &Weights, f0: &[F8]) -> Vec<F> { let t = wt.tau; let mut o = vec![F::ZERO; 8 << t];
    for j in 0..8 { let xp = x_table(j); let e = eq_table(&[wt.s_at(j, 0, 6), wt.s_at(j, 16 + t, 18 + t)].concat(), F::ONE);
        for (i, r) in f0.chunks(ROW).enumerate() { let mut s = Wide::zero();
            for (wd, x) in r[16 * WIRED..].chunks(8).enumerate() { let mut a = Sum::zero(); for q in 0..8 { a.acc(&x[q].widek(xp[q])); } s.acc(a.get().wide(&e[64 * (i % 4) + wd])); }
            o[(j << t) + i / 4] += s.red(); } } o }
fn x_table(j: usize) -> [V; 8] { let a: [u64; 64] = std::array::from_fn(|b| ksq(1 << b, j)); unsafe { std::mem::transmute(a) } }
/// Omega_1 in the order of level-0 messages, over all 2^(m_0) indices. ej[j] is the factor of conjugate j of Omega' from z and the tile variables.
pub fn omega1(sh: &Shape, wt: &Weights, mg: &[F], al: F, ej: &[F], hi: &[F], e_in: &[F], o: &mut [F8]) { let (t, mg, a3) = (wt.tau, pack(mg), al * al.sq());
    let mut d: Vec<F8> = eq_table(e_in, F::ONE).iter().flat_map(|e| { let e = F8::splat(*e); mg.iter().map(move |m| m.mul(&e)) }).collect();
    for j in 0..8 { let xp = x_table(j); let e = eq_table(&[wt.s_at(j, 0, 6), wt.s_at(j, 16 + t, 18 + t)].concat(), a3 * ej[j]);
        for u in 0..4 { for wd in 0..40 { let c = F8::splat(e[64 * u + wd]); for q in 0..8 { let x = &mut d[ROW * u + 16 * WIRED + 8 * wd + q]; *x = x.add(&c.mulk(xp[q])); } } } }
    let eh: Vec<F8> = eq_table(hi, F::ONE).iter().map(|e| F8::splat(*e)).collect(); let n = 64 << sh.ups;
    for s in 0..SLOTS { for (h, e) in eh.iter().enumerate() { for i in 0..64 { o[n * s + 64 * h + i] = d[ROW * (i / 16) + 16 * s + i % 16].mul(e); } } }
    o[n * SLOTS..].fill(F8::zero()); }
/// f_1 in the order of level-0 messages.
pub fn message(f: &[F8], o: &mut [F8]) { let n = f.len() / ROW; for (e, r) in f.chunks(ROW).enumerate() { for s in 0..SLOTS { o[16 * (n * s + e / 4 * 4 + e % 4)..][..16].copy_from_slice(&r[16 * s..][..16]); } } }
