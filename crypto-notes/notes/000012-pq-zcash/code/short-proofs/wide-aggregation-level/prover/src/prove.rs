//! The prover for shapes that do not hide: narrow shapes here, wide ones in wide.rs, and the opening phase of both.
use crate::block::*; use crate::circuit::*; use crate::fast::{F8, W8}; use crate::field::*; use crate::hash::*; use crate::pcs::*; use crate::verify::*;
use rayon::prelude::*;
use std::arch::x86_64::*; use std::sync::OnceLock; use std::time::Instant;
pub struct Ch { pub c: Cx, pub tr: Tr, pub p: Vec<u64> }
impl Ch { pub fn new(key: &Dg, sid: u64) -> Ch { let c = Cx::native(); Ch { tr: Tr::new(c.cd(key), T_TR, sid, &Kv::default()), c, p: vec![] } }
    pub fn words(&mut self, w: &[u64]) { self.p.extend(w); self.tr.fresh(&mut self.c, w); }
    pub fn send(&mut self, e: &[F]) -> F { self.words(&e.iter().flat_map(|x| x.0).collect::<Vec<_>>()); self.tr.chal().v }
    /// send w with the least nonce that clears g bits
    pub fn nonce(&mut self, w: &[u64], g: u32) -> Option<()> { let cut = w.len() - w.len() % 8; self.words(&w[..cut]); let mut b = [0u64; 8]; b[..w.len() - cut].copy_from_slice(&w[cut..]);
        b[7] = grind(self.tr.next_tweak(), &std::array::from_fn(|i| self.tr.st[i].v()), &b, if on("grinding") { g } else { 0 })?; self.p.extend(&w[cut..]); self.p.push(b[7]); self.tr.fresh(&mut self.c, &b); Some(()) } }
pub struct Skip { ix: Vec<[u8; 16]>, gp: [u64; 8], lag: [u64; 64], inv: Vec<[u64; 64]>, pub fb: Vec<[F; 64]> }
pub fn skip() -> &'static Skip { static S: OnceLock<Skip> = OnceLock::new(); S.get_or_init(|| {
    let pw = |g: u64| { let mut p = [1u64; 9]; for i in 1..9 { p[i] = kmul(p[i - 1], g); } p };
    let gp = (2..256).map(|x| pw(omega(x))).find(|p| p[8] ^ p[4] ^ p[3] ^ p[1] ^ 1 == 0).unwrap();
    let co: std::collections::HashMap<u64, u8> = (0..256usize).map(|v| ((0..8).fold(0, |s, p| if v >> p & 1 == 1 { s ^ gp[p] } else { s }), v as u8)).collect();
    let lag: [u64; 64] = std::array::from_fn(|i| kinv(omega(64 + i as u64)));
    let ix = (0..512).map(|o| std::array::from_fn(|g| (16 * g + (0..4).fold(0, |s, u| s | ((co[&lag[(o / 8) ^ (4 * g + u)]] >> (o % 8) & 1) as usize) << u)) as u8)).collect();
    let inv = (0..64).map(|z| { let w = omega(64 + z); let mut q = [0u64; 64]; q[63] = 1; for k in (1..64).rev() { q[k - 1] = kmul(w, q[k]) ^ [1, 4, 16].contains(&k) as u64; } q }).collect();
    let fb = (0..192).map(|i| { let mut e = F::ZERO; e.0[i / 64] = 1 << (i % 64); let mut o = [e; 64]; for j in 1..64 { o[j] = o[j - 1].sq(); } o }).collect();
    Skip { ix, gp: gp[..8].try_into().unwrap(), lag, inv, fb } }) }
unsafe fn extend(t: &[V; 64], out: &mut [V]) { let mut tb = [_mm512_setzero_si512(); 256];
    for g in 0..16 { for v in 1..16usize { tb[16 * g + v] = _mm512_xor_si512(tb[16 * g + (v & (v - 1))], t[4 * g + v.trailing_zeros() as usize]); } }
    for (o, ix) in out.iter_mut().zip(&skip().ix) { let l = |i: usize| tb[ix[i] as usize]; let x = |a, b, c| _mm512_ternarylogic_epi64(a, b, c, 0x96);
        *o = _mm512_xor_si512(x(x(l(0), l(1), l(2)), x(l(3), l(4), l(5)), x(l(6), l(7), l(8))), x(x(l(9), l(10), l(11)), x(l(12), l(13), l(14)), l(15))); } }
#[inline(always)] unsafe fn lanes(v: V, e: &[F; 8], acc: &mut Wide) { let w: [u64; 8] = std::mem::transmute(v); let mut s = *acc; for l in 0..8 { s.acc(e[l].widek(w[l])); } *acc = s; }
fn wsum(mut a: Vec<Wide>, b: Vec<Wide>) -> Vec<Wide> { for (x, y) in a.iter_mut().zip(b) { x.acc(y); } a }
fn fsum(mut a: Vec<F>, b: Vec<F>) -> Vec<F> { for (x, y) in a.iter_mut().zip(b) { *x += y; } a }
pub fn fold1(v: &[F], x: F) -> Vec<F> { v.par_chunks(2).with_min_len(2048).map(|p| if p.len() == 2 { p[0] + x * (p[0] + p[1]) } else { p[0] + x * p[0] }).collect() }
/// (sum a0 b0, sum da db) over pairs
pub fn sc_msg(a: &[F], b: &[F]) -> [F; 2] { if a.len() == 1 || b.len() == 1 { let d = |v: &[F]| v[0] + *v.get(1).unwrap_or(&F::ZERO); return [a[0] * b[0], d(a) * d(b)]; }
    let r = a.par_chunks(4096).zip(b.par_chunks(4096)).map(|(a, b)| { let (mut s, mut t) = (Wide::zero(), Wide::zero());
    for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) { s.acc(p[0].wide(&q[0])); t.acc((p[0] + p[1]).wide(&(q[0] + q[1]))); } vec![s, t] }).reduce(|| vec![Wide::zero(); 2], wsum); [r[0].red(), r[1].red()] }
pub type T3 = [F; 3];
#[inline(always)] pub fn pair(p: &[T3]) -> (F, F) { let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] }; (p[0][0] * p[0][1] + p[0][2], (p[0][0] + q[0]) * (p[0][1] + q[1])) }
pub fn fold3(v: &[T3], x: F) -> Vec<T3> { v.par_chunks(2).with_min_len(1024).map(|p| { let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] }; std::array::from_fn(|i| p[0][i] + x * (p[0][i] + q[i])) }).collect() }
/// sum_blk wt[blk] * bit(blk, j, i), index i*256+j
fn bit_sum(w: &[u64], st: usize, wt: &[F], n: usize) -> Vec<F> {
    (0..(n + 63) / 64).into_par_iter().fold(|| vec![F::ZERO; 1 << 14], |mut o, g| unsafe { let lm = LinMap::new(&wt[64 * g..64 * g + 64]);
        for j in (0..st).step_by(8) { let mut t: [V; 64] = std::array::from_fn(|u| _mm512_loadu_si512(w.as_ptr().add((64 * g + u) * st + j) as *const _)); transpose64(&mut t);
            for i in 0..64 { let x: [u64; 8] = std::mem::transmute(t[i]); for l in 0..8 { o[i * 256 + j + l] += lm.word(0, x[l]); } } } o }).reduce_with(fsum).unwrap() }

thread_local!(/** the last proof's steps, with their seconds */ pub static LAPS: std::cell::RefCell<Vec<(&'static str, f64)>> = const { std::cell::RefCell::new(vec![]) });
pub fn laps() -> impl FnMut(&'static str) { LAPS.take(); let mut t = Instant::now(); move |s| { LAPS.with_borrow_mut(|v| v.push((s, t.elapsed().as_secs_f64()))); t = Instant::now(); } }
pub fn prove(ci: &Circuit, key: &Dg, wit: Witness) -> Option<Vec<u64>> { if wit.ok { force(ci, key, wit, None) } else { None } }
/// Proves whatever the witness holds; flip (block << 14 | word << 6 | bit) changes one bit of a wide trace.
pub fn force(ci: &Circuit, key: &Dg, mut wit: Witness, flip: Option<u64>) -> Option<Vec<u64>> { if ci.sh.wide() { return crate::wide::prove_wide(ci, key, wit, flip); }
    let sh = &ci.sh; assert!(!sh.zk); let (nb, ng, ln, k0, lo, st) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.stride());
    let mut lap = laps();
    let sk = skip(); let n8 = (wit.used + 7) / 8; let m0 = sh.m(0);
    let mut ab = vec![0u64; n8 * 2 * RW * 8];
    wit.w.par_chunks_mut(8 * st).zip(ab.par_chunks_mut(2 * RW * 8)).for_each(|(w, o)| { let (mut a, mut b) = ([0; RW], [0; RW]);
        for l in 0..8 { trace(&mut w[l * st..(l + 1) * st], &mut a, &mut b); for j in 0..RW { o[8 * j + l] = a[j]; o[8 * (RW + j) + l] = b[j]; } } });
    let lvl = wit.x[6] << LEVEL_AT; assert!(wit.x[6] < 16, "public word 6 is the recursion level"); let fmt = |s: &Shape, l: usize| { let mut f = fmt(s, l); f.sid |= lvl; f }; let f0 = fmt(sh, 0); let mut msg = vec![0u64; (f0.w << m0) + 8];
    msg[..f0.w << m0].par_chunks_mut(f0.w).with_min_len(256).enumerate().for_each(|(p, o)| { let s = (p >> lo) * st + (p & ((1 << lo) - 1));
        for r in 0..sh.rows { o[r] = wit.w[s + (r << lo)]; } });
    lap("trace");
    let cm = commit(&msg[..f0.w * sh.dim(0) + 8], f0, m0, sh.lv[0].d, sh.lv[0].t); lap("commit0");
    let mut ch = Ch::new(key, sh.sid() | lvl);
    ch.tr.fresh(&mut ch.c, &wit.x); ch.words(&cm.root);
    let mut r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).collect(); let mut p = ch.tr.chal().v; for _ in 0..ng { r.push(p); p = p.sq(); }
    let mut mu = vec![F::ONE, p]; for l in 1..=ln { mu.push(mu[l] * p); }
    let mut eh = eq_table(&r[6..], F::ONE);
    // univariate skip
    let acc = ab.par_chunks(2 * RW * 8).enumerate().fold(|| (vec![Wide::zero(); 576], vec![unsafe { _mm512_setzero_si512() }; 1024]), |(mut acc, mut ex), (gi, o)| unsafe {
        { for q in 0..3 { let e: [F; 8] = std::array::from_fn(|l| eh[q + 4 * (8 * gi + l)]);
            let ld = |s: usize| { let mut t: [V; 64] = std::array::from_fn(|j| _mm512_loadu_si512(o.as_ptr().add(8 * (s + 64 * q + j)) as *const _)); transpose64(&mut t); t };
            let (ta, tb) = (ld(0), ld(RW)); for i in 0..64 { lanes(_mm512_and_si512(ta[i], tb[i]), &e, &mut acc[512 + i]); }
            let (ea, eb) = ex.split_at_mut(512); extend(&ta, ea); extend(&tb, eb);
            for z in 0..64 { let mut pl = [_mm512_setzero_si512(); 15];
                for i in 0..8 { for j in 0..8 { pl[i + j] = _mm512_ternarylogic_epi64(pl[i + j], ea[8 * z + i], eb[8 * z + j], 0x78); } }
                for k in (8..15).rev() { for d in [4, 5, 7, 8] { pl[k - d] = _mm512_xor_si512(pl[k - d], pl[k]); } }
                for i in 0..8 { lanes(pl[i], &e, &mut acc[8 * z + i]); } } } } (acc, ex) }).map(|x| x.0).reduce_with(wsum).unwrap();
    let kap = |b: usize| (b..6).fold(1, |s, i| kmul(s, 1 ^ fixed_r(i)));
    let av: Vec<F> = acc.iter().map(|w| w.red()).collect();
    let rv: Vec<F> = (0..64).map(|z| { let mut s = Wide::zero(); for p in 0..8 { s.acc(av[8 * z + p].widek(sk.gp[p])); } for i in 0..64 { s.acc(av[512 + i].widek(sk.lag[z ^ i])); } s.red().mulk(kap(0)) }).collect();
    let rc: Vec<F> = (0..63).map(|k| { let mut s = Wide::zero(); for z in 0..64 { s.acc(rv[z].widek(sk.inv[z][k])); } s.red() }).collect();
    let z = ch.send(&rc); let s6 = z + z.frob(2) + z.frob(4) + z.frob(6);
    if s6.is_zero() { return None; } let mut claim = F::ZERO; let mut p = s6; for k in 0..63 { claim += p * rc[k]; p = p * z; }
    lap("skip");
    let lz = lagrange(z); let lm = LinMap::new(&lz);
    // in the first six rounds each fold is fused with the next message
    let gmsg = |c: &[T3], b: usize, e: &F, s: &mut Vec<Wide>| { let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
        for (i, p) in c.chunks_exact(2).enumerate() { let (u, w) = pair(p); let k = 1u64 << (i << (b + 1)); s0.acc(u.widek(k)); s2.acc(w.widek(k)); } s[0].acc(s0.red().wide(e)); s[1].acc(s2.red().wide(e)); };
    let mut v: Vec<T3> = zeroed(n8 * 8 * RW);
    let mut nxt = v.par_chunks_mut(64).with_min_len(24).enumerate().fold(|| vec![Wide::zero(); 2], |mut s, (gi, c)| { let o = (gi / 24) * 2 * RW * 8 + 512 * (gi % 3) + gi / 3 % 8;
        for (j, e) in c.iter_mut().enumerate() { let (a, b) = (ab[o + 8 * j], ab[o + 8 * (j + RW)]); *e = [lm.word(0, a), lm.word(0, b), lm.word(0, a & b)]; } gmsg(c, 0, &eh[gi % 3 + 4 * (gi / 3)], &mut s); s }).reduce_with(wsum).unwrap();
    drop(ab); lap("fold");
    let dw: Vec<u64> = (0..8).map(dot_w).collect(); let mut dl: Vec<T3> = wit.ab[ln].par_chunks(8).flat_map_iter(|g| { let s = g.iter().fold(F::ZERO, |s, x| s + x.0 * x.1).mulk(dw[0]); let dw = &dw;
        g.iter().enumerate().map(move |(i, x)| [x.0.mulk(dw[i]), x.1, if i == 0 { s } else { F::ZERO }]) }).collect();
    let mut xz = vec![]; let mut cols: Vec<Vec<T3>> = vec![];
    for b in 0..nb + 8 { let hh;
        if b < 6 { let g = if b < 3 { vec![Wide::zero(); 2] } else { dl.par_chunks(64 >> b).with_min_len(256).zip(&eh).fold(|| vec![Wide::zero(); 2], |mut s, (c, e)| { gmsg(c, b, e, &mut s); s }).reduce(|| vec![Wide::zero(); 2], wsum) };
            hh = [0, 1].map(|i| (nxt[i].red() + mu[ln + 1] * g[i].red()).mulk(kap(b + 1))); }
        else { if b == 6 { cols.push(v.chunks(3).flat_map(|c| [c[0], c[1], c[2], [F::ZERO; 3]]).collect());
                for l in 0..=ln { let mut u: Vec<T3> = if l == ln { std::mem::take(&mut dl) } else { wit.ab[l].par_iter().map(|&(a, b)| [a, b, a * b]).collect() }; if u.is_empty() { u.push([F::ZERO; 3]); } cols.push(u); } }
            eh = eh.chunks(2).map(|p| p[0] + p[1]).collect(); let mut h = [F::ZERO; 2];
            for (c, m) in cols.iter().zip(&mu) { let s = c.par_chunks(2).with_min_len(1024).zip(&eh).fold(|| vec![Wide::zero(); 2], |mut s, (p, e)| { let (u, w) = pair(p); s[0].acc(u.wide(e)); s[1].acc(w.wide(e)); s }).reduce(|| vec![Wide::zero(); 2], wsum);
                h[0] += *m * s[0].red(); h[1] += *m * s[1].red(); } hh = h; }
        if r[b].is_zero() { return None; }
        let h1 = (claim + hh[0]) * r[b].inv() + hh[1]; let x = ch.send(&[h1, hh[1]]);
        claim = hh[0] + x * (h1 + x * hh[1]); xz.push(x);
        if b < 6 { let mut u: Vec<T3> = zeroed(v.len() / 2);
            nxt = u.par_chunks_mut(32 >> b).zip(v.par_chunks(64 >> b)).with_min_len(64).enumerate().fold(|| vec![Wide::zero(); 2], |mut s, (gi, (o, c))| {
                for (e, p) in o.iter_mut().zip(c.chunks_exact(2)) { *e = std::array::from_fn(|i| p[0][i] + x * (p[0][i] + p[1][i])); } if b < 5 { gmsg(o, b + 1, &eh[gi % 3 + 4 * (gi / 3)], &mut s); } s }).reduce_with(wsum).unwrap();
            v = u; if b >= 3 { dl = fold3(&dl, x); } } else { for c in cols.iter_mut() { *c = fold3(c, x); } } }
    lap("zero");
    let ev: Vec<F> = cols.iter().flat_map(|c| [c[0][0], c[0][1]]).collect();
    let al = ch.send(&ev); let mut ap = vec![F::ONE]; for i in 0..5 + 3 * ln { ap.push(ap[i] * al); }
    let coef = { let w = |v: &[F]| -> Vec<Fv> { v.iter().map(|x| ch.c.cf(*x)).collect() }; let (a, m, x) = (w(&ap), w(&mu), w(&xz[3..6])); vals(&slot_coef(&mut ch.c, ln, &a, &m, &x)) };
    // lincheck
    let mut mm = left_mul([ap[1], ap[2], F::ONE], &lz, &eq_table(&xz[..8], F::ONE));
    let eb = eq_table(&xz[8..], F::ONE);
    let mut zz = bit_sum(&wit.w, st, &eb, wit.used); let mut zlo = vec![]; let mut rl = vec![];
    for b in 0..14 { if b == lo { zlo = zz.clone(); } let r = ch.send(&sc_msg(&mm, &zz)); mm = fold1(&mm, r); zz = fold1(&zz, r); rl.push(r); }
    let er = eq_table(&rl[lo..8], F::ONE); let nr = 1 << k0;
    let s0 = ch.send(&zlo.chunks(nr).map(|c| dot(c, &er)).collect::<Vec<_>>()); let s1 = Fv::pack(&ch.tr.more(&mut ch.c)).v;
    lap("lin");
    // row rounds on the Gram matrix
    let cw = sh.words() - J_IO; let mut ag = vec![F::ZERO; cw << nb]; let sc = rl.iter().fold(F::ONE, |s, x| s * *x); let eg = eq_table(&xz[6..], F::ONE);
    { let (rh, rl) = marg(&eg, ci.kb); let (kb, mut al) = (ci.kb, vec![F::ZERO; if ci.tb > 0 { cw * sh.cap() >> ci.kb } else { 0 }]);
        for s in 0..NS { left(ci, s, coef[s] * sc, &eg, &rh, |v, loc, u| if loc { al[cix(cw, v >> 8 >> kb << 8 | v & 255)] += u } else { ag[cix(cw, v)] += u }); }
        ag.par_chunks_mut(cw << kb).zip(al.par_chunks(cw)).for_each(|(o, a)| for (o, e) in o.chunks_mut(cw).zip(&rl) { for (x, y) in o.iter_mut().zip(a) { *x += *y * *e; } }); }
    for (i, e) in eq_table(&xz[..3], sc * ap[5 + 3 * ln]).iter().enumerate() { ag[cix(cw, sh.one() + i as u32)] += *e; }
    // glue part: per position, the row groups [ga, gb) on which the weights live, as (weight, witness) pairs
    let (mut ga, mut gb) = ((J_IO >> lo) & !1, sh.rows); let d0 = sh.dim(0);
    let mut aw: Vec<[F; 2]> = (0..d0 * (gb - ga)).into_par_iter().with_min_len(4096).map(|i| { let (p, q) = (i / (gb - ga), ga + i % (gb - ga)); let j = (q << lo) + (p & ((1 << lo) - 1));
        [if j >= J_IO { ag[(p >> lo) * cw + j - J_IO] } else { F::ZERO }, F::k(msg[p * f0.w + q])] }).collect(); drop(ag);
    let ee: Vec<Vec<F>> = (0..nr).map(|q| { let (mut a, mut b) = (s0 * er[q], s1 * er[q]); (0..64).map(|j| { let o = if j < 32 { a } else { b }; a = a.sq(); b = b.sq(); o }).collect() }).collect();
    let uu: Vec<Vec<F>> = (0..sh.rows).into_par_iter().map(|q| (0..64).map(|j| { let mut s = Wide::zero(); for i in 0..64 { s.acc(zlo[i * nr + q].widek(moore()[j][i])); } s.red().frob(j) }).collect()).collect();
    let mut gm: Vec<F> = (0..nr * nr).map(|i| if i % nr < sh.rows { dot(&ee[i / nr], &uu[i % nr]) } else { F::ZERO }).collect(); let mut rr = vec![];
    for b in 0..k0 { let n = nr >> b; let mut h = [F::ZERO; 2]; for p in (0..n).step_by(2) { h[0] += gm[p * n + p]; h[1] += gm[p * n + p] + gm[p * n + p + 1] + gm[(p + 1) * n + p] + gm[(p + 1) * n + p + 1]; }
        let s = aw.par_chunks(gb - ga).with_min_len(512).fold(|| vec![Wide::zero(); 2], |mut s, c| { for p in c.chunks(2) { let q = *p.get(1).unwrap_or(&[F::ZERO; 2]);
            s[0].acc(p[0][0].wide(&p[0][1])); s[1].acc((p[0][0] + q[0]).wide(&(p[0][1] + q[1]))); } s }).reduce_with(wsum).unwrap();
        let r = ch.send(&[h[0] + s[0].red(), h[1] + s[1].red()]); rr.push(r); let (w0, odd, e) = (gb - ga, ga / 2 % 2, eq_table(&rr, F::ONE)); (ga, gb) = (ga / 2 - odd, (gb + 1) / 2);
        let mut nw: Vec<[F; 2]> = zeroed(d0 * (gb - ga));
        nw.par_chunks_mut(gb - ga).zip(aw.par_chunks(w0)).with_min_len(512).enumerate().for_each(|(p, (o, c))| {
            if odd == 1 { let mut s = Wide::zero(); for (x, k) in e.iter().zip(&msg[p * f0.w + (ga << (b + 1))..]) { s.acc(x.widek(*k)); } o[0] = [F::ZERO, s.red()]; }
            for (o, p) in o[odd..].iter_mut().zip(c.chunks(2)) { let q = *p.get(1).unwrap_or(&[F::ZERO; 2]); *o = [p[0][0] + r * (p[0][0] + q[0]), p[0][1] + r * (p[0][1] + q[1])]; } });
        aw = nw; let u = fold1(&gm, r); let m = n / 2; gm = (0..m * m).map(|i| { let (a, c) = (u[2 * (i / m) * m + i % m], u[(2 * (i / m) + 1) * m + i % m]); a + r * (a + c) }).collect(); }
    let comb = eq_table(&rr, F::ONE);
    let mut f: Vec<F> = aw.iter().map(|x| x[1]).collect(); f.resize(1 << m0, F::ZERO);
    let kj: Vec<F> = (0..64).map(|j| (0..nr).fold(F::ZERO, |s, q| s + comb[q] * ee[q][j])).collect();
    let phi = LinMap::new(&sk.fb.iter().map(|e| dot(e, &kj)).collect::<Vec<_>>()); let el = eq_table(&rl[..lo], F::ONE);
    let a: Vec<F> = (0..1usize << m0).into_par_iter().with_min_len(256).map(|p| { let (b, l) = (p >> lo, p & ((1 << lo) - 1)); let u = el[l] * eb[b];
        aw.get(p).map_or(F::ZERO, |x| x[0]) + phi.word(0, u.0[0]) + phi.word(1, u.0[1]) + phi.word(2, u.0[2]) }).collect();
    drop(aw); drop(wit); lap("rows");
    tail(&mut ch, sh, lvl, f, a, cm, &mut |xs, cm| open_columns(cm, &msg, f0.w, m0, xs, sh.dim(0)), &mut lap)?; Some(ch.p) }
/// Opening phase; open0 gives the hashed strings of the level-0 leaves.
pub fn tail(ch: &mut Ch, sh: &Shape, lvl: u64, mut f: Vec<F>, mut a: Vec<F>, mut cm: Commit, open0: &mut dyn FnMut(&[u64], &Commit) -> Vec<Vec<u64>>, lap: &mut dyn FnMut(&'static str)) -> Option<()> {
    let nl = sh.lv.len(); let fmt = |s: &Shape, l: usize| { let mut f = fmt(s, l); f.sid |= lvl; f }; let mut msg = vec![];
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let fw: Vec<u64> = f.iter().flat_map(|x| x.0).take(3 * sh.dim(l)).chain([0; 12296]).collect(); let mut next = None; let (mut tz, mut sm, mut t8) = (vec![], (vec![], vec![]), vec![]);
        let w = if l + 1 < nl { let n = sh.lv[l + 1]; let c = commit(&fw[..3 * sh.dim(l) + 8], fmt(sh, l + 1), sh.m(l + 1), n.d, n.t); ch.words(&c.root); next = Some(c);
            // rows of 2^k entries, 8 rows per vector; rank-one weights are summed over the rows first
            let (mut s, nf) = (ch.tr.chal().v, sh.dim(l + 1)); let mut tn = |n: usize| { let mut t = vec![F::ONE; 1 << n]; for b in 0..n { for i in 0..1 << b { t[i + (1 << b)] = t[i] * s; } s = s * s + s; } t };
            t8 = (0..nf.div_ceil(8) << n.k).into_par_iter().with_min_len(256).map(|i| [rows8(&a, n.k, i, nf), rows8(&f, n.k, i, nf)]).collect();
            sm.0 = tn(n.k); tz = tn(m - n.k); let z8 = F8::pack(&tz);
            sm.1 = t8.par_chunks(1 << n.k).zip(&z8).with_min_len(64).fold(|| vec![W8::zero(); 1 << n.k], |mut w, (c, z)| { for (w, c) in w.iter_mut().zip(c) { w.fma(c[1], *z); } w }).map(|w| w.iter().map(|x| x.sum()).collect()).reduce_with(fsum).unwrap(); dot(&sm.0, &sm.1).0.to_vec() }
        else { fw[..3 * sh.nfin].to_vec() };
        lap("commit");
        ch.nonce(&w, lv.g)?;
        lap("grind");
        let (bits, gam) = query_bits(&mut ch.c, &mut ch.tr, &lv); let ff = fmt(sh, l);
        let xs: Vec<u64> = (0..lv.t).map(|j| (0..lv.d).fold((j as u64) << lv.d, |s, i| s | bits[j * lv.d + i].v() << i)).collect();
        let cs = if l == 0 { open0(&xs, &cm) } else { open_columns(&cm, &msg, ff.w, m, &xs, sh.dim(l)) };
        for (j, col) in cs.iter().enumerate() { ch.p.extend(col); cm.path(j, xs[j] as usize & ((1 << lv.d) - 1), &mut ch.p); }
        let mut gp = vec![gam.v]; for i in 0..lv.t { gp.push(gp[i] * gam.v); }
        if let Some(c) = &next { let (n, nf) = (sh.lv[l + 1], sh.dim(l + 1)); let k = n.k; let x1: Vec<u64> = xs.iter().map(|x| x >> k).collect(); for e in &mut sm.0 { *e = *e * gp[0]; }
            let cs = if x1[lv.t - 1] < (n.t << n.d) as u64 { open_columns(c, &fw, 3 << k, m - k, &x1, nf) } else { columns(&fw, 3 << k, &x1.iter().map(|&x| tensor(x, m - k)).collect::<Vec<_>>().iter().map(|t| &t[..]).collect::<Vec<_>>(), nf) };
            for ((x, c), g) in xs.iter().zip(cs).zip(&gp[1..]) { sm.0.extend(tensor(*x, k).iter().map(|t| g.mulk(*t))); sm.1.extend(c.chunks(3).map(|e| F([e[0], e[1], e[2]]))); } let mut rs = vec![];
            for b in 0..k { let h = t8.par_chunks(2 << b).with_min_len(256).fold(|| [W8::zero(); 2], |mut w, p| { let (p, q) = (p[0], p[1 << b]); w[0].fma(p[0], p[1]); w[1].fma(p[0].add(q[0]), p[1].add(q[1])); w }).map(|w| vec![w[0].sum(), w[1].sum()]).reduce_with(fsum).unwrap();
                let r = ch.send(&fsum(h, sc_msg(&sm.0, &sm.1).to_vec())); if r.is_zero() || r == F::ONE { return None; } rs.push(r); sm = (fold1(&sm.0, r), fold1(&sm.1, r)); let r = F8::all(&r);
                t8.par_chunks_mut(2 << b).with_min_len(256).for_each(|p| { let q = p[1 << b]; for i in 0..2 { p[0][i] = p[0][i].add(p[0][i].add(q[i]).mul(r)); } }); }
            let (e, rest) = (eq_table(&rs, F::ONE), &a[nf << k..]); let nt = rest.len() >> k; f = t8.chunks(1 << k).flat_map(|c| c[0][1].un()).take(nf).collect();
            a = t8.chunks(1 << k).flat_map(|c| c[0][0].un()).take(nf).chain((0..nt.div_ceil(8)).flat_map(|g| { let mut w = W8::zero(); for (i, e) in e.iter().enumerate() { w.fma(rows8(rest, k, g << k | i, nt), F8::all(e)); } w.red().un() }).take(nt)).collect();
            if lv.d >= k { for (e, u) in a.iter_mut().zip(weights(&x1, &sm.0[1..], m - k, lv.d - k)) { *e += u; } } else { for (x, g) in x1.iter().zip(&sm.0[1..]) { for (e, t) in a.iter_mut().zip(tensor(*x, m - k)) { *e += g.mulk(t); } } }
            for (e, t) in a.iter_mut().zip(&tz) { *e += sm.0[0] * *t; } }
        else { f.resize(1 << m, F::ZERO); for (e, u) in a.iter_mut().zip(weights(&xs, &gp, m, lv.d)) { *e += u; } for _ in 0..m { let r = ch.send(&sc_msg(&a, &f)); if r.is_zero() { return None; } a = fold1(&a, r); f = fold1(&f, r); } }
        if let Some(c) = next { cm = c; msg = fw; } lap("open"); }
    Some(())
}
/// entry i mod 2^k of the rows 8 (i >> k).. of v (n rows of 2^k)
#[inline(always)] fn rows8(v: &[F], k: usize, i: usize, n: usize) -> F8 { let g = i >> k << 3; assert!(v.len() >= n << k); unsafe { F8::gather(v.as_ptr().add((g << k) + (i & ((1 << k) - 1))) as _, _mm512_sllv_epi64(_mm512_setr_epi64(0, 3, 6, 9, 12, 15, 18, 21), _mm512_set1_epi64(k as i64)), ((1u32 << (n - g).min(8)) - 1) as u8) } }
