//! The wallet side of the shared-challenge batch proof.
use crate::{block::*, common::*, field::*, hash::*, pcs::*};
pub const LV0: u64 = 0;
#[derive(Clone)] pub struct Open { pub col: Vec<u64>, pub salt: [Dg; 2], pub path: Vec<Dg> }
pub struct Client { pub p: Par, pub x: Dg, pub w: Vec<u64>, hi: Vec<u64>, a: Vec<u64>, b: Vec<u64>, seed: Dg, lv: Vec<Vec<Dg>>, tau: Vec<F>, z: Vec<F>, tb: [Vec<F>; 3], pub4v: Option<Pub4>, zi: Vec<F>, step: usize, opened: usize }
struct G8 { ext: Vec<[u8; 64]>, mul: Vec<u8> }
fn g8() -> &'static G8 { static C: std::sync::OnceLock<G8> = std::sync::OnceLock::new(); C.get_or_init(|| {
    let inv: std::collections::HashMap<u64, u8> = (0..256u64).map(|i| (omega(i), i as u8)).collect();
    let mul = (0..65536u64).map(|i| inv[&kmul(omega(i >> 8), omega(i & 255))]).collect();
    let l: Vec<Vec<F>> = (0..64).map(|t| lag(6, F::k(omega(64 + t)))).collect(); let mut ext = vec![[0u8; 64]; 2048];
    for g in 0..8 { for v in 1..256usize { let i = g * 8 + v.trailing_zeros() as usize; let p = ext[g * 256 + (v & (v - 1))]; ext[g * 256 + v] = std::array::from_fn(|t| p[t] ^ inv[&l[t][i].0[0]]); } }
    G8 { ext, mul } }) }
/// a witness of the demo relation: 200 words per real block
pub fn witness(p: &Par, s: &Dg) -> (Vec<u64>, Dg) { let mut z = prg(s, 9, p.nb() * 256); let mut cur: Dg = [z[0], z[1], z[2], z[3]]; let (mut a, mut b) = ([0; RW], [0; RW]);
    for k in ZB..p.nb() { let y = &mut z[k * 256..(k + 1) * 256]; let d = (y[255] % 3) as usize; y[J_CTL] = 1 | 2 << d; y[J_T] = tweak(T_APP, 0, 0, k as u64); y[J_LF] = LF;
        y[J_CUR..J_CUR + 4].copy_from_slice(&cur); let c = [J_K, J_M, J_M + 4][d]; y[c..c + 4].copy_from_slice(&cur); trace(y, &mut a, &mut b); cur.copy_from_slice(&y[J_OUT..J_OUT + 4]); } (z, cur) }
impl Client {
    /// message 0: the cap digests. tamper flips a committed word after tracing (negative tests).
    pub fn new(p: Par, x: Dg, mut z: Vec<u64>, seed: Dg, tamper: Option<(usize, usize)>) -> (Client, Vec<Dg>) { let nb = p.nb(); assert!(p.ok());
        let mut w = prg(&seed, 1, p.k() * WD + 16); let (mut a, mut b) = (vec![0u64; nb * RW], vec![0u64; nb * RW]);
        for k in ZB..nb { let y = &mut z[k * 256..(k + 1) * 256]; for j in [J_DX, J_DY, J_DZ] { y[j] = w[wi(k, j)]; }
            trace(y, (&mut a[k * RW..(k + 1) * RW]).try_into().unwrap(), (&mut b[k * RW..(k + 1) * RW]).try_into().unwrap()); for j in 0..NW { w[wi(k, j)] = y[j]; } }
        if let Some((k, j)) = tamper { if k < nb { w[wi(k, j)] ^= 1; } }
        for s in 0..3 { let mut o = 0; for l in 1..M { let pm = (0..M).fold(1, |q, _| kmul(q, omega(l as u64))); o ^= w[(PI + s) * WD + l] ^ kmul(pm, w[(PI + 3 + s) * WD + l]); } w[(PI + s) * WD] = o; } if tamper == Some((9999, 0)) { w[PI * WD] ^= 1; }
        let hi = prg(&seed, 2, p.s0); let mut lv = tern(leaf_layer(&w, WD, p.lk(), p.n(), LV0, Some((&seed, &x)), &hi), p.e, LV0, 0); let caps = lv.last().unwrap().clone(); lv.shrink_to_fit();
        (Client { p, x, w, hi, a, b, seed, lv, tau: vec![], z: vec![], tb: Default::default(), pub4v: None, zi: vec![], step: 100, opened: 0 }, caps) }
    fn pad(&self, q: usize) -> F { F(std::array::from_fn(|s| { let (r, c) = pad_at(q, s); self.w[c * WD + r] })) }
    fn padded(&self, r: usize, mut m: Vec<F>) -> Vec<F> { let o = self.p.poff()[r]; for i in 0..m.len() { m[i] += self.pad(o + i); } m }
    /// the pin z = G0 + sum c_l f_l (k + s0 coefficients in K); answered once, before round 1
    pub fn pin(&mut self, seed: &Dg) -> Option<Vec<u64>> { if self.step != 100 { return None; } self.step = 0; let p = self.p; let (c, lc) = pin_c(&p, seed); let k = p.k(); let mut z = vec![0u64; 2 * k + 16];
        let (mut bw, mut bc) = (vec![0u64; WD * k + 16], vec![0u64; (32 << lc) + 16]);
        unsafe { for h in 0..2 { coset(&mut bw, &self.w, WD, p.lk(), (h * k) as u64, u64::MAX, &self.hi);
            for s in (0..k).step_by(1 << lc) { ntt(bc.as_mut_ptr(), c.as_ptr(), 32, lc, (h * k + s) as u64, u64::MAX);
                for i in 0..1 << lc { z[h * k + s + i] = kdot(&bc[i * 32..i * 32 + WU], &bw[(s + i) * WD..]) ^ bw[(s + i) * WD + WU]; } } }
            intt(z.as_mut_ptr(), 1, p.lk() + 1, 0); }
        debug_assert!(z[p.zl()..2 * k].iter().all(|&v| v == 0)); z.truncate(p.zl()); Some(z) }
    /// rounds 1..7; each challenge is answered once. None = public abort.
    pub fn round(&mut self, ch: &[F]) -> Option<Vec<F>> { let p = self.p; if self.step >= 7 || ch.len() != match self.step { 0 => 8 + p.d3 + p.d4, 5 => 2, _ => 1 } { return None; } self.step += 1; let nb = p.nb();
        match self.step {
        1 => { self.tau = ch.to_vec(); let t2 = eq_table(&ch[..8], F::ONE); let t34 = eq_table(&ch[8..], F::ONE); let g = g8(); let mut acc = vec![[0u64; 4]; 64 * 256];
            let ex = |w: u64| { let mut o = g.ext[(w & 255) as usize]; for i in 1..8 { let t = &g.ext[i * 256 + (w >> (8 * i) & 255) as usize]; for q in 0..64 { o[q] ^= t[q]; } } o };
            for k in ZB..nb { for j in 0..RW { let (a, b) = (self.a[k * RW + j], self.b[k * RW + j]); if a == 0 || b == 0 { continue; }
                let (ea, eb, ec) = (ex(a), ex(b), ex(a & b)); let t = (t2[j] * t34[k]).0;
                for q in 0..64 { unsafe { let v = g.mul.get_unchecked((ea[q] as usize) << 8 | eb[q] as usize) ^ ec[q]; let s = acc.get_unchecked_mut(q << 8 | v as usize); s[0] ^= t[0]; s[1] ^= t[1]; s[2] ^= t[2]; } } } }
            let m = (0..64).map(|q| (0..256).fold(F::ZERO, |s, v| { let a = acc[q << 8 | v]; s + F([a[0], a[1], a[2]]).mulk(omega(v as u64)) })).collect(); Some(self.padded(0, m)) }
        2 => { self.z.push(ch[0]); let lm = LinMap::new(&lag(6, ch[0])); let mut tb: [Vec<F>; 3] = std::array::from_fn(|_| vec![F::ZERO; 256 * nb]);
            // tiles of 16 blocks: [tile][j][16]
            for k in ZB..nb { for j in 0..RW { let (a, b) = (self.a[k * RW + j], self.b[k * RW + j]); let i = (k >> 4 << 12) + j * 16 + (k & 15); tb[0][i] = lm.word(0, a); tb[1][i] = lm.word(0, b); tb[2][i] = lm.word(0, a & b); } }
            self.a = vec![]; self.b = vec![]; self.tb = tb; let m = uni(&self.tb, 8, 16, &eq_table(&self.tau[8..], F::ONE)); Some(self.padded(1, m)) }
        3 => { self.z.push(ch[0]); let n4 = 1 << p.d4; let l = lag(8, ch[0]);
            self.tb = std::array::from_fn(|s| { let f = fold(&self.tb[s], 8, 16, &l); (0..nb).map(|i| f[(i % n4) << p.d3 | i / n4]).collect() });
            let m = uni(&self.tb, p.d3, n4, &eq_table(&self.tau[8 + p.d3..], F::ONE)); Some(self.padded(2, m)) }
        4 => { self.z.push(ch[0]); let l = lag(p.d3, ch[0]); self.tb = std::array::from_fn(|s| fold(&self.tb[s], p.d3, 1 << p.d4, &l)); let m = uni(&self.tb, p.d4, 1, &[F::ONE]); Some(self.padded(3, m)) }
        5 => { self.z.push(ch[0]); let q = pub4(&p, &self.tau, &self.z); if !zk_ok(&q) { self.step = 99; return None; } const NX: usize = WU * 8;
            let mut zf = vec![F::ZERO; NX * 64];
            for k0 in (0..nb).step_by(64) { let lm = LinMap::new(&q.e[k0..k0 + 64]);
                for lo in 0..8 { for r0 in (0..WU).step_by(8) { unsafe { use std::arch::x86_64::*;
                    let mut t: [__m512i; 64] = std::array::from_fn(|i| _mm512_loadu_si512(self.w.as_ptr().add(((k0 + i) * 8 + lo) * WD + r0) as *const _)); transpose64(&mut t);
                    let t: [[u64; 8]; 64] = std::mem::transmute(t); for r in r0..WU.min(r0 + 8) { for i in 0..64 { zf[(r * 8 + lo) * 64 + i] += lm.word(0, t[i][r - r0]); } } } } } }
            let mut zi = vec![F::ZERO; 64 * NX]; for j in 0..64 { for w in 0..NX { zi[j * NX + w] = ifrob(j, dotk(&zf[w * 64..w * 64 + 64], &fr().xp[j])); } }
            let mut y: Vec<F> = (0..192).map(|i| dot(&q.ci[i * NW..(i + 1) * NW], &zi[(i & 63) * NX..])).collect();
            let o = p.poff()[3]; for i in 0..2 << p.d4 { y[128] += q.lam[3][i] * self.pad(o + i); }
            self.tb = Default::default(); self.pub4v = Some(q); self.zi = zi; Some(y) }
        6 => { let s = pub5(&p, self.pub4v.as_ref().unwrap(), ch[0], ch[1]); let mut mx = vec![Wide::zero(); WD * M];
            for j in 0..64 { for l in 0..WU { for l2 in 0..M { for lo in 0..8 { mx[l2 * WD + l].acc(s.kap[j * NW + l2 * 8 + lo].wide(&self.zi[j * WU * 8 + l * 8 + lo])); } } } }
            for &(l2, c, wt) in &s.sp { for l in 0..WU { mx[l2 * WD + l].acc(wt.widek(self.w[c * WD + l])); } }
            let mx: Vec<F> = mx.into_iter().map(|v| v.red()).collect(); let mut hh = vec![F::ZERO; 64];
            for i in 0..HL { let x = F::k(omega(i as u64)); let (fw, lw) = (fold_w(x), lagp(M, x)); let xm = pows(x, M + 1)[M];
                for l2 in 0..M { hh[i] += lw[l2] * dot(&fw, &mx[l2 * WD..]); } for k in 0..3 { hh[i] += YS[k] * (dotk(&fw, &self.w[(PI + k) * WD..]) + xm * dotk(&fw, &self.w[(PI + 3 + k) * WD..])); } }
            self.pub4v = None; self.zi = vec![]; Some(hh) }
        7 => { let fw = fold_w(ch[0]); if fw[M].is_zero() { self.step = 99; return None; } Some((0..p.k()).map(|c| dotk(&fw, &self.w[c * WD..])).collect()) }
        _ => None } }
    /// last message; may be repeated while the mask budget lasts
    pub fn open(&mut self, pos: &[usize]) -> Option<Vec<Open>> { if self.step != 7 || self.opened + pos.len() > QZ || pos.iter().any(|&x| x >= self.p.n()) { return None; } self.opened += pos.len();
        Some(pos.iter().map(|&x| { let t = tensor(x as u64, self.p.lk()); let mut col = column(&self.w, WD, &t); col[WU] ^= kmul(omega(x as u64 >> self.p.lk()), kdot(&self.hi, &t)); Open { col, salt: salts(&self.seed, x as u64), path: tpath(&self.lv, x) } }).collect()) }
}
/// tables in tiles [tile][2^d][c]; returns sum_rest tau (a b + c)(T, rest) on the 2^(d+1) points
fn uni(tb: &[Vec<F>; 3], d: usize, c: usize, tau: &[F]) -> Vec<F> { let n = 1 << d; let ts = n * c; let mut o = vec![Wide::zero(); 2 * n]; let mut cs = vec![Wide::zero(); n];
    let (mut a, mut b) = (vec![F::ZERO; ts + 8], vec![F::ZERO; ts + 8]);
    let ext = |v: &mut [F], w: usize| unsafe { let q = v.as_mut_ptr() as *mut u64; intt(q, 3 * w, d, 0); ntt(q, q, 3 * w, d, n as u64, u64::MAX); };
    for t in 0..tb[0].len() / ts { for i in 0..ts { let ta = &tau[t * c + i % c]; a[i] = tb[0][t * ts + i] * *ta; b[i] = tb[1][t * ts + i]; o[i / c].acc(a[i].wide(&b[i])); cs[i / c].acc(tb[2][t * ts + i].wide(ta)); }
        ext(&mut a, c); ext(&mut b, c); for i in 0..ts { o[n + i / c].acc(a[i].wide(&b[i])); } }
    let mut cs: Vec<F> = cs.into_iter().map(|v| v.red()).collect(); let mut o: Vec<F> = o.into_iter().map(|v| v.red()).collect();
    for i in 0..n { o[i] += cs[i]; } cs.resize(n + 8, F::ZERO); ext(&mut cs, 1); for i in 0..n { o[n + i] += cs[i]; } o }
fn fold(t: &[F], d: usize, c: usize, l: &[F]) -> Vec<F> { let ts = c << d; let mut o = vec![Wide::zero(); t.len() >> d];
    for (i, v) in t.iter().enumerate() { o[i / ts * c + i % c].acc(v.wide(&l[i % ts / c])); } o.into_iter().map(|v| v.red()).collect() }
