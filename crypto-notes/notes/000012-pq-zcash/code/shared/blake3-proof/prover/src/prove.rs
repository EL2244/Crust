//! The prover.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::pcs::*; use crate::verify::*; use crate::product::*;
use rayon::prelude::*;
use crate::arch::*; use std::sync::OnceLock; use std::time::Instant;
pub struct Ch<'a> { pub c: Cx, pub tr: Tr, pub p: Vec<u64>, replay: &'a [u64] }
#[doc(hidden)]
/// Test hooks: explicit masks, challenges replayed from another proof, and internals.
#[derive(Default)] pub struct Dbg { /** the bound seed */ pub sd: Dg, pub selp: Vec<F>, pub selo: usize, /** the gate's pads, its part of the tape and the offset of its messages */ pub gatep: Vec<F>, pub gtape: Vec<u64>, pub gato: usize, pub nogrind: usize, pub force: bool, pub tape: Vec<u64>, pub rnd: Option<(Vec<u64>, Vec<F>)>, pub replay: Vec<u64>, pub pads: Vec<(usize, usize, F)>, pub s_off: usize, pub mw: Vec<F>, pub comb: Vec<F>, pub astar: F, pub inner: F, pub l3: F,
    pub f: Vec<F>, pub xs: Vec<u64>, pub cols: Vec<Vec<u64>>, pub open0: (usize, usize), pub wpads: Vec<(usize, usize, F)> }
impl Ch<'_> { pub fn words(&mut self, w: &[u64]) { let o = self.p.len(); self.p.extend(w); self.tr.fresh(&mut self.c, self.replay.get(o..o + w.len()).unwrap_or(w)); }
    pub fn send(&mut self, e: &[F]) -> F { self.words(&e.iter().flat_map(|x| x.0).collect::<Vec<_>>()); self.tr.chal().v } }
struct Skip { ix: Vec<[u8; 16]>, gp: [u64; 8], lag: [u64; 64], inv: Vec<[u64; 64]>, fb: Vec<[F; 64]> }
fn skip() -> &'static Skip { static S: OnceLock<Skip> = OnceLock::new(); S.get_or_init(|| {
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
type T3 = [F; 3];
#[inline(always)] fn pair(p: &[T3]) -> (F, F) { let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] }; (p[0][0] * p[0][1] + p[0][2], (p[0][0] + q[0]) * (p[0][1] + q[1])) }
fn fold3(v: &[T3], x: F) -> Vec<T3> { v.par_chunks(2).with_min_len(1024).map(|p| { let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] }; std::array::from_fn(|i| p[0][i] + x * (p[0][i] + q[i])) }).collect() }
/// sum_blk wt[blk] * bit(blk, j, i), index i*256+j
fn bit_sum(w: &[u64], st: usize, wt: &[F], n: usize) -> Vec<F> {
    (0..(n + 63) / 64).into_par_iter().fold(|| vec![F::ZERO; 1 << 14], |mut o, g| unsafe { let lm = LinMap::new(&wt[64 * g..64 * g + 64]);
        for j in (0..st).step_by(8) { let mut t: [V; 64] = std::array::from_fn(|u| _mm512_loadu_si512(w.as_ptr().add((64 * g + u) * st + j) as *const _)); transpose64(&mut t);
            for i in 0..64 { let x: [u64; 8] = std::mem::transmute(t[i]); for l in 0..8 { o[i * 256 + j + l] += lm.word(0, x[l]); } } } o }).reduce_with(fsum).unwrap() }

pub fn prove(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool) -> Option<Vec<u64>> { checked(ci, key, wit, seed, log, Dbg::default()) }
/// Words of true randomness one proof consumes.
pub fn tape_len(sh: &Shape) -> usize { (8 * sh.lv[0].t << sh.lv[0].d) + 128 + sh.zb() * sh.stride() + (3 << sh.m(0)) }
/// Prover whose coins all come from a one-time tape XORed with the seeded stream:
/// statistical hiding if the tape is uniform and used once, hiding as in prove otherwise.
pub fn prove_tape(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, mut tape: Vec<u64>) -> Option<Vec<u64>> { let sh = &ci.sh; let k = 3 * ci.gate.as_ref().map_or(0, |g| g.r.len()); assert!(sh.zk && sh.ns > 0 && tape.len() == tape_len(sh) + k); // a gate takes 3 more words per coordinate
    let gtape = tape.split_off(tape.len() - k);
    let g = tape.split_off(tape.len() - (3 << sh.m(0))); let z = tape.split_off(tape.len() - sh.zb() * sh.stride());
    checked(ci, key, wit, seed, false, Dbg { tape, gtape, rnd: Some((z, g.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect())), ..Default::default() }) }
/// Digest of the running executable: two builds never share coins.
pub fn build_id() -> Dg { static B: std::sync::OnceLock<Dg> = std::sync::OnceLock::new(); *B.get_or_init(|| { let mut b = std::fs::read("/proc/self/exe").unwrap(); let n = b.len(); b.resize(n.div_ceil(64) * 64, 0);
    b.chunks(64).enumerate().fold([n as u64, 0, 0, 0], |k, (i, c)| h(tweak(T_PRG, 5, 0, i as u64), &k, &std::array::from_fn(|j| u64::from_le_bytes(c[8 * j..8 * j + 8].try_into().unwrap())))) }) }
fn checked(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool, mut dbg: Dbg) -> Option<Vec<u64>> {
    // a proof of an invalid witness leaks the violated constraint: refuse it, and check a hiding proof before release
    if !wit.ok { return None; } let mut os = [0u8; 32]; if ci.sh.zk && !cfg!(feature = "fixed-draws") { std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").ok()?, &mut os).ok()?; }
    let seed = &h3(tweak(T_PRG, 3, 0, ci.sh.sid() >> if TOWER { 42 } else { 0 }), seed, &std::array::from_fn(|i| u64::from_le_bytes(os[8 * i..8 * i + 8].try_into().unwrap())), &ci.vk); let seed = &h3(tweak(T_PRG, 3, 1, 0), seed, &if ci.sh.zk && !cfg!(feature = "fixed-draws") { build_id() } else { [0; 4] }, &[0; 4]); let x = wit.x; let p = prove_dbg(ci, key, wit, seed, log, &mut dbg)?;
    if ci.sh.zk { let mut c = Cx::native(); let (k, x) = (c.cd(key), std::array::from_fn(|i| c.ck(x[i + 1]))); verify_in(&mut c, ci, k, &x, &p); if !c.ok { return None; } } Some(p) }
/// Prover without the release check, with test hooks; never release its output.
pub fn prove_dbg(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool, dbg: &mut Dbg) -> Option<Vec<u64>> { rayon::scope(|_| inner(ci, key, wit, seed, log, dbg)) }
fn inner(ci: &Circuit, key: &Dg, mut wit: Witness, seed: &Dg, log: bool, dbg: &mut Dbg) -> Option<Vec<u64>> {
    let sh = &ci.sh; let (nb, ng, ln, k0, lo, zk, st, zb) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk, sh.stride(), sh.zb());
    let mut t0 = Instant::now(); let mut lap = |s: &str| { if log { eprint!("{} {:.1} | ", s, t0.elapsed().as_secs_f64() * 1e3); } t0 = Instant::now(); };
    let rg = ci.reg.as_ref().map_or(0..0, |r| r.base..r.base + r.nblk); let rab = std::mem::take(&mut wit.rab); let mut per = vec![]; let sk = skip(); let n8 = (wit.used + 7) / 8; let m0 = sh.m(0); assert!(!zk || sh.lv[0].t <= 64);
    // bind the coins to key, statement and witness, so that a repeated seed cannot reuse masks on different data
    let mut sd = h3(tweak(T_PRG, 2, 0, 0), seed, key, &ci.own); sd = h(tweak(T_PRG, 2, 2, wit.used as u64), &sd, &wit.x); if zk { for (i, c) in wit.w.chunks(st).take(wit.used).enumerate().flat_map(|(i, b)| b[if rg.contains(&i) { 0 } else { 160 }..].chunks(8)).enumerate() { sd = h(tweak(T_PRG, 2, 1, i as u64), &sd, c.try_into().unwrap()); } } dbg.sd = sd; let seed = &sd;
    if !dbg.tape.is_empty() { let (z, g) = dbg.rnd.as_mut().unwrap(); let n = tape_len(sh); for (a, b) in dbg.tape.iter_mut().chain(z).chain(g.iter_mut().flat_map(|e| &mut e.0)).zip(prg(seed, 3, n)) { *a ^= b; } }
    let kp = ci.kappa(); let at = |v: u32| (v as usize >> 8) * st + (v as usize & 255); let mut sb = vec![];
    if kp > 0 { let a = &ci.alt[0]; if dbg.selp.is_empty() { dbg.selp = (if dbg.tape.is_empty() { prg(seed, 7, 3 * kp) } else { dbg.tape[dbg.tape.len() - 32..][..3 * kp].to_vec() }).chunks(3).map(|c| if zk { F([c[0], c[1], c[2]]) } else { F::ZERO }).collect(); }
        sb = (0..kp).map(|j| F::k(wit.w[at(a.top[S_SEL + 2 * j + 1].ent[0].0)])).collect(); let q = dot(&sb, &dbg.selp);
        for (s, v) in (0..kp).map(|j| (S_SEL + 2 * j, dbg.selp[j])).chain([(S_Q, q)]) { for e in &a.top[s].ent { wit.w[at(e.0)] = v.0[e.1.0.iter().position(|x| *x == 1).unwrap()]; } } }
    let gr: Vec<F> = ci.gate.iter().flat_map(|g| &g.r).map(|p| F(p.map(|v| wit.w[at(v)]))).collect();
    if let Some(g) = &ci.gate { if dbg.gatep.is_empty() { let mut t = prg(seed, 8, 3 * gr.len()); for (a, b) in t.iter_mut().zip(&dbg.gtape) { *a ^= b; } dbg.gatep = t.chunks(3).map(|c| if zk { F([c[0], c[1], c[2]]) } else { F::ZERO }).collect(); }
        let u = dot(&gr, &dbg.gatep); for (p, v) in g.p.iter().zip(&dbg.gatep).chain([(&g.u, &u)]) { for i in 0..3 { wit.w[at(p[i])] = v.0[i]; } } }
    let mut ab = vec![0u64; n8 * 2 * RW * 8];
    wit.w.par_chunks_mut(8 * st).zip(ab.par_chunks_mut(2 * RW * 8)).enumerate().for_each(|(g, (w, o))| { let (mut a, mut b) = ([0; RW], [0; RW]);
        for l in 0..8 { if rg.contains(&(8 * g + l)) { for j in 0..RW { (o[8 * j + l], o[8 * (RW + j) + l]) = rab[(8 * g + l - rg.start) * RW + j]; } } else if 8 * g + l >= zb { trace(&mut w[l * st..(l + 1) * st], &mut a, &mut b); for j in 0..RW { o[8 * j + l] = a[j]; o[8 * (RW + j) + l] = b[j]; } } } });
    let mut g: Vec<F> = vec![];
    if zk { let r; (r, g) = dbg.rnd.clone().unwrap_or_else(|| (prg(seed, 0, zb * st), prg(seed, 1, 3 << m0).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()));
        for e in g[sh.dim(0)..].iter_mut() { *e = F::ZERO; }
        for b in 0..zb { for j in 0..sh.words() { wit.w[b * st + j] = r[b * st + j]; } } }
    let lv28 = wit.x[6] << LEVEL_AT; assert!(wit.x[6] < 16, "public word 6 is the recursion level"); let fmt = |s: &Shape, l: usize| { let mut f = fmt(s, l); f.sid |= lv28; f }; let f0 = fmt(sh, 0); let mut msg = vec![0u64; (f0.w << m0) + 8];
    msg[..f0.w << m0].par_chunks_mut(f0.w).with_min_len(256).enumerate().for_each(|(p, o)| { let s = (p >> lo) * st + (p & ((1 << lo) - 1));
        for r in 0..sh.rows { o[r] = wit.w[s + (r << lo)]; } if zk { o[sh.rows..].copy_from_slice(&g[p].0); } });
    let tape = &dbg.tape[..]; let mut ha = if tape.is_empty() { prg(seed, 2, f0.w + f0.ns - 1) } else { tape[tape.len() - 128..][..f0.w + f0.ns - 1].to_vec() }; ha.resize(f0.w + 8, 0); lap("trace");
    let mut cm = commit(&msg, f0, m0, sh.lv[0].d, sh.lv[0].t, &ha, seed, tape); lap("commit0");
    let c = Cx::native(); let mut ch = Ch { tr: Tr::new(c.cd(key), T_TR, sh.sid() | lv28), c, p: vec![], replay: &dbg.replay };
    ch.tr.fresh(&mut ch.c, &wit.x); ch.words(&[&cm.root[..], &ha[..if sh.ns > 0 { f0.w + f0.ns - 1 } else { 0 }]].concat());
    macro_rules! mark { ($p:expr, $c:expr) => { let o = ch.p.len(); dbg.pads.extend($p.iter().enumerate().map(|(i, &p)| (o + 3 * i, p, $c))); } }
    let mut pp = PadPos(P_STAR); let mut bw = vec![F::ZERO; 256]; let pad = |p: usize| if zk { g[p] } else { F::ZERO };
    let mut nx = || if zk { pp.next() } else { 0 };
    let mut r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).collect(); let mut p = ch.tr.chal().v;
    let xl = ci.reg.as_ref().and_then(|g| g.x.as_ref()); let wp = |i: usize| if zk { let (q, p) = wpad(i); F([0, 1, 2].map(|k| msg[p * f0.w + q + k])) } else { F::ZERO };
    let (mut ww, mut gt, mut xq, mut xe, mut x1) = (vec![F::ZERO; NPAD], vec![], vec![], 0, vec![]);
    macro_rules! wsend { ($h:expr, $r:expr) => {{ let (h, n, o) = ($h, ww.len(), ch.p.len()); dbg.wpads.extend((0..h.len()).map(|i| (o + 3 * i, n + i, F::ONE))); let x = ch.send(&h.iter().enumerate().map(|(i, h)| *h + wp(n + i)).collect::<Vec<_>>());
        let mut y = x; for _ in 0..h.len() { ww.push($r + y); y = y * x; } x }} }
    if let Some(xl) = xl { let rg = ci.reg.as_ref().unwrap(); xe = xl.e(); let mut g8 = xl.fill(|i| { let p = rg.pos[i as usize] as usize; wit.w[(p >> 8) * st + (p & 255)] }, &(0..NPAD).map(wp).collect::<Vec<_>>()); lap("xfill");
        let mut t: Vec<[F; 10]> = mids(&g8); let rho: Vec<F> = (0..xe).map(|b| p.frob(b)).collect();
        if !dbg.force && t.iter().any(|v| v[0] * v[2] * v[4] * v[6] * v[8] != v[1] * v[3] * v[5] * v[7] * v[9]) { return None; }
        for b in 0..xe { even(&mut t); let x = wsend!(top_msg(&t, &eq_table(&rho[b + 1..], F::ONE)), rho[b]); t = row_fold(&t, x); x1.push(x); }
        let (o, er) = (ch.p.len(), eq_table(&x1, F::ONE)); dbg.wpads.extend((0..10).map(|i| (o + 3 * i, i, er[dummy(i).0]))); if er[0].is_zero() || er[1].is_zero() { return None; }
        let ga = ch.send(&t[0]); let gr: Vec<F> = (0..5).map(|b| ga.frob(b)).collect(); for u in ww.iter_mut() { *u = *u * gr[4]; } lap("x1");
        let e8 = F8::pack(&er); for b in 0..4 { let mut w = if b < 3 { eq_table(&gr[b + 1..3], F::ONE + gr[3]) } else { vec![F::ONE] }; if b == 0 { w.push(gr[3]); }
            let x = wsend!(gate_msg(&g8, 10, 1 << b, &w, &e8), gr[b]); gate_fold(&mut g8, 1 << b, x); xq.push(x); }
        gt = g8.chunks(10).flat_map(|g| (0..8).map(|l| g[0].map(|x| x.get(l)))).collect();
        for b in 0..xe.saturating_sub(ng) { let x = wsend!(gate_msg(&gt, 2, 1, &[F::ONE], &eq_table(&x1[b + 1..], F::ONE)), x1[b]); gt = row_fold(&gt, x); xq.push(x); }
        p = *xq.last().unwrap(); r.extend(&x1[xq.len() - 4..]); lap("x2"); }
    while r.len() < ng + 6 { r.push(p); p = p.sq(); }
    let mut mu = vec![F::ONE, p]; for l in 1..=ln + 1 { mu.push(mu[l] * p); } let mx = mu.pop().unwrap(); for u in ww.iter_mut() { *u = *u * mx; }
    let mut eh = eq_table(&r[6..], F::ONE);
    // univariate skip
    let acc = ab.par_chunks(2 * RW * 8).enumerate().fold(|| (vec![Wide::zero(); 576], vec![unsafe { _mm512_setzero_si512() }; 1024]), |(mut acc, mut ex), (gi, o)| unsafe {
        if 8 * gi + 7 >= zb { for q in 0..3 { let e: [F; 8] = std::array::from_fn(|l| eh[q + 4 * (8 * gi + l)]);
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
    mark!((P_SKIP..P_SKIP + 63).collect::<Vec<_>>(), F::ONE); let z = ch.send(&(0..63).map(|k| rc[k] + pad(P_SKIP + k)).collect::<Vec<_>>()); let s6 = z + z.frob(2) + z.frob(4) + z.frob(6);
    if s6.is_zero() { return None; } let mut claim = F::ZERO; let mut p = s6; for k in 0..63 { claim += p * rc[k]; bw[P_SKIP + k] = p; p = p * z; }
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
            if b == 8 && !rg.is_empty() { per = cols[0].clone(); } eh = eh.chunks(2).map(|p| p[0] + p[1]).collect(); let mut h = [F::ZERO; 2];
            for (c, m) in cols.iter().zip(&mu) { let s = c.par_chunks(2).with_min_len(1024).zip(&eh).fold(|| vec![Wide::zero(); 2], |mut s, (p, e)| { let (u, w) = pair(p); s[0].acc(u.wide(e)); s[1].acc(w.wide(e)); s }).reduce(|| vec![Wide::zero(); 2], wsum);
                h[0] += *m * s[0].red(); h[1] += *m * s[1].red(); } hh = h; }
        if r[b].is_zero() { return None; }
        let h1 = (claim + hh[0]) * r[b].inv() + hh[1]; let (p1, p2) = (nx(), nx()); mark!([p1, p2], F::ONE); let mut ms = vec![h1 + pad(p1), hh[1] + pad(p2)]; let mg = b >= 6 && xq.len() > 0 && xq.len() < xe + 4;
        if mg { even(&mut gt); let h = gate_msg(&gt, 2, 1, &[mx], &eq_table(&x1[xq.len() - 3..], F::ONE)); ms[0] += h[0]; ms[1] += h[1]; let (n, o) = (ww.len(), ch.p.len()); for k in 2..8 { dbg.wpads.push((o + 3 * k, n + k - 2, F::ONE)); ms.push(h[k] + wp(n + k - 2)); } }
        let x = ch.send(&ms); if mg { let mut y = x * x; for _ in 2..8 { y = y * x; ww.push(r[b] + y); } gt = row_fold(&gt, x); xq.push(x); }
        bw[p1] = r[b] + x; bw[p2] = r[b] + x * x; claim = hh[0] + x * (h1 + x * hh[1]); xz.push(x);
        if b < 6 { let mut u: Vec<T3> = zeroed(v.len() / 2);
            nxt = u.par_chunks_mut(32 >> b).zip(v.par_chunks(64 >> b)).with_min_len(64).enumerate().fold(|| vec![Wide::zero(); 2], |mut s, (gi, (o, c))| {
                for (e, p) in o.iter_mut().zip(c.chunks_exact(2)) { *e = std::array::from_fn(|i| p[0][i] + x * (p[0][i] + p[1][i])); } if b < 5 { gmsg(o, b + 1, &eh[gi % 3 + 4 * (gi / 3)], &mut s); } s }).reduce_with(wsum).unwrap();
            v = u; if b >= 3 { dl = fold3(&dl, x); } } else { for c in cols.iter_mut() { *c = fold3(c, x); } } }
    lap("zero");
    let mut ev: Vec<F> = cols.iter().flat_map(|c| [c[0][0], c[0][1]]).collect(); let mut l1 = F::ZERO; let pm: Vec<usize> = (0..6 + 2 * ln).map(|_| nx()).collect();
    if zk { let (mut m1, mut m2) = (g[pm[0]], g[pm[1]]); for q in 0..ln + 2 { let (a, b) = (g[pm[2 + 2 * q]], g[pm[3 + 2 * q]]); m1 += mu[q] * (ev[2 * q] * b + ev[2 * q + 1] * a); m2 += mu[q] * a * b; }
        mark!(pm[..2], F::ONE); l1 = ch.send(&[m1, m2]); bw[pm[0]] = l1; bw[pm[1]] = l1 * l1; for i in 0..ev.len() { ev[i] += l1 * g[pm[2 + i]]; } }
    mark!(pm[2..], l1); let o = ch.p.len() + 3 * ev.len(); if xe > 0 { ev.extend(gt[0]); } let al = ch.send(&ev); let mut ap = vec![F::ONE]; for i in 0..14 + 3 * ln { ap.push(ap[i] * al); }
    if xe > 0 { if al == F::ONE { return None; } let (gw, h) = (gatew(&xq), xq[5..].iter().fold(F::ONE, |s, x| s + s * *x)); for i in 0..NPAD { let (q, g, s) = dummy(i); let e = h * gw[g] * if q == 1 { xq[4] } else { xq[4] + F::ONE }; if e.is_zero() { return None; } ww[i] = e * ap[6 + 3 * ln + s]; if i >= 10 { dbg.wpads.push((o + 3 * s, i, e)); } } }
    for q in 0..ln + 2 { let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) }; bw[pm[2 + 2 * q]] = l1 * ap[ca]; bw[pm[3 + 2 * q]] = l1 * ap[cb]; }
    let mut coef = { let w = |v: &[F]| -> Vec<Fv> { v.iter().map(|x| ch.c.cf(*x)).collect() }; let (a, m, x) = (w(&ap), w(&mu), w(&xz[3..6])); vals(&slot_coef(&mut ch.c, ln, &a, &m, &x)) };
    let mut sw = vec![F::ONE];
    if kp > 0 { let eg = eq_table(&xz[6..], F::ONE); let a = ap[6 + 3 * ln]; if (a * eg[0]).is_zero() { return None; } let iv = (a * eg[0]).inv(); let mut gs = vec![]; dbg.selo = ch.p.len();
        let yp: Vec<F> = ci.pieces().par_iter().map(|c| (0..NS).fold(F::ZERO, |t, s| { let mut u = Wide::zero(); for n in c.top[s].ptr.partition_point(|p| *p == 0)..c.top[s].ptr.len() { let mut r = F::ZERO;
            for e in c.top[s].row(n) { let w = wit.w[at(e.0)]; match e.1.0 { [1, 0, 0] => r.0[0] ^= w, [0, 1, 0] => r.0[1] ^= w, [0, 0, 1] => r.0[2] ^= w, _ => r += e.1.mulk(w) } } u.acc(r.wide(&eg[n])); } t + coef[s] * u.red() })).collect();
        let mut y: Vec<F> = (0..1 << kp).map(|c| yp.iter().enumerate().fold(F::ZERO, |s, (i, v)| if ci.members_of(i) >> c & 1 == 1 { s + *v } else { s })).collect();
        for j in 0..kp { let d = dot(&y.chunks(2).map(|p| p[0] + p[1]).collect::<Vec<_>>(), &eq_table(&sb[j + 1..], F::ONE)); let m = d * iv + dbg.selp[j]; let g = ch.send(&[m]);
            let m = ch.replay.get(ch.p.len() - 3..ch.p.len()).map_or(m, |w| F([w[0], w[1], w[2]])); y = fold1(&y, g); coef[S_SEL + 2 * j] = a * g; coef[S_SEL + 2 * j + 1] = a * m; gs.push(g); }
        coef[S_Q] = a; let e = eq_table(&gs, F::ONE); sw = (0..yp.len()).map(|i| (0..1 << kp).fold(F::ZERO, |s, c| if ci.members_of(i) >> c & 1 == 1 { s + e[c] } else { s })).collect(); lap("select"); }
    let mut gw: Vec<([u32; 3], F)> = vec![];
    if let Some(g) = &ci.gate { let (k1, k2, iv) = (ap[7 + 3 * ln], ap[8 + 3 * ln], al.inv()); dbg.gato = ch.p.len(); let mut j = 0;
        g.poly.slopes(&gr, &mut |d| { let m = d * iv + dbg.gatep[j]; let x = ch.send(&[m]); let m = ch.replay.get(ch.p.len() - 3..ch.p.len()).map_or(m, |w| F([w[0], w[1], w[2]]));
            gw.extend([(g.p[j], k2 * x), (g.r[j], k2 * m)]); j += 1; x });
        gw.extend([(g.y, k1), (g.u, k2)]); lap("gate"); }
    macro_rules! padded { ($h:expr) => {{ let h = $h; let (p0, p2) = (nx(), nx()); mark!([p0, p2], F::ONE); let r = ch.send(&[h[0] + pad(p0), h[1] + pad(p2)]);
        if zk { for e in bw.iter_mut() { *e = *e * r; } bw[p0] = F::ONE; bw[p2] = r + r * r; } r }} }
    // lincheck
    let mut mm = left_mul([ap[1], ap[2], F::ONE], &lz, &eq_table(&xz[..8], F::ONE));
    let (mut rs, mut zz) = (vec![], vec![]);
    if let Some(q) = &ci.reg { (rs, mm, zz) = q.pl.rounds([ap[1], ap[2], F::ONE], &xz, &lz, &mm, per.iter().map(|t| ap[1] * t[0] + ap[2] * t[1] + t[2]).collect(), &wit.w, st, sh.words(), zb, wit.used, xl.map(|x| (x, x.left(&ap[6 + 3 * ln..], &xq[..4], &xq[4..]))), |h| padded!(h)); lap("region"); }
    let xb = if rs.is_empty() { &xz[8..] } else { &rs[..] }; let mut eb = eq_table(xb, F::ONE); for b in 0..zb { eb[b] = F::ZERO; }
    if rs.is_empty() { zz = bit_sum(&wit.w, st, &eb, wit.used); } let mut zlo = vec![]; let mut rl = vec![];
    for b in 0..14 { if b == lo { zlo = zz.clone(); } let r = padded!(sc_msg(&mm, &zz)); mm = fold1(&mm, r); zz = fold1(&zz, r); rl.push(r); }
    let mut wst = F::ZERO;
    if zk { let (mb, em) = (64 >> lo, eq_table(&xb[..k0 - 3], F::ONE)); let mut wt = vec![F::ZERO; 64]; wt[mb..mb + em.len()].copy_from_slice(&em);
        let mut zm = bit_sum(&wit.w, st, &wt, 64); for b in 0..lo { zm = fold1(&zm, rl[b]); }
        let p = nx(); assert!(xe == 0 || p < 64 || p > wpad(ww.len()).1); mark!([p], F::ONE); let l2 = ch.send(&[dot(&zm, &eq_table(&rl[lo..], F::ONE)) + g[p] + F::k(msg[P_STAR * f0.w + star_row(sh)])]);
        wst = mm[0] * l2; bw[p] = wst; for (a, b) in zlo.iter_mut().zip(&zm) { *a += l2 * *b; } for (i, e) in em.iter().enumerate() { eb[mb + i] = l2 * *e; }
        let ej = eq_table(&rl[..8], F::ONE); let all: Vec<F> = em.iter().flat_map(|e| ej[..sh.words()].iter().map(move |j| *e * *j)).collect();
        if l1.is_zero() || wst.is_zero() || rank_f2(&all) < 192 { return None; } dbg.mw = all.iter().map(|e| *e * l2).collect(); }
    dbg.s_off = ch.p.len();
    let er = eq_table(&rl[lo..8], F::ONE); let nr = 1 << k0;
    let s0 = ch.send(&zlo.chunks(nr).map(|c| dot(c, &er)).collect::<Vec<_>>()); let s1 = Fv::pack(&ch.tr.more(&mut ch.c)).v;
    lap("lin");
    // row rounds on the Gram matrix
    let cw = sh.words() - J_IO; let mut ag = vec![F::ZERO; cw << nb]; let sc = rl.iter().chain(&rs).fold(F::ONE, |s, x| s * *x); let eg = eq_table(&xz[6..], F::ONE);
    { let (rh, rl) = marg(&eg, ci.kb); let (kb, mut al) = (ci.kb, vec![F::ZERO; if ci.tb > 0 { cw * sh.cap() >> ci.kb } else { 0 }]);
        for (c, e) in ci.pieces().iter().zip(&sw) { for s in 0..NS { left(c, s, coef[s] * sc * *e, &eg, &rh, |v, _, u| ag[cix(cw, v)] += u); } }
        for s in 0..NS { left(ci, s, coef[s] * sc, &eg, &rh, |v, loc, u| if loc { al[cix(cw, v >> 8 >> kb << 8 | v & 255)] += u } else { ag[cix(cw, v)] += u }); }
        ag.par_chunks_mut(cw << kb).zip(al.par_chunks(cw)).for_each(|(o, a)| for (o, e) in o.chunks_mut(cw).zip(&rl) { for (x, y) in o.iter_mut().zip(a) { *x += *y * *e; } }); }
    for (i, e) in eq_table(&xz[..3], sc * ap[5 + 3 * ln]).iter().enumerate() { ag[cix(cw, sh.one() + i as u32)] += *e; }
    for (p, u) in &gw { for i in 0..3 { ag[cix(cw, p[i])] += *u * sc * [F::ONE, F::Y, F::Y2][i]; } }
    if zk { ag[cix(cw, ((P_STAR >> lo) * 256 + (star_row(sh) << lo)) as u32)] += wst; }
    if zk && xe > 0 { assert!(lo == 2 && sh.rows >= 48); for (i, u) in ww.iter().enumerate() { let (q, p) = wpad(i); for k in 0..3 { ag[cix(cw, ((p >> 2) * 256 + ((q + k) << 2) + (p & 3)) as u32)] += *u * sc * [F::ONE, F::Y, F::Y2][k]; } } }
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
        let r = padded!([h[0] + s[0].red(), h[1] + s[1].red()]); rr.push(r); let (w0, odd, e) = (gb - ga, ga / 2 % 2, eq_table(&rr, F::ONE)); (ga, gb) = (ga / 2 - odd, (gb + 1) / 2);
        let mut nw: Vec<[F; 2]> = zeroed(d0 * (gb - ga));
        nw.par_chunks_mut(gb - ga).zip(aw.par_chunks(w0)).with_min_len(512).enumerate().for_each(|(p, (o, c))| {
            if odd == 1 { let mut s = Wide::zero(); for (x, k) in e.iter().zip(&msg[p * f0.w + (ga << (b + 1))..]) { s.acc(x.widek(*k)); } o[0] = [F::ZERO, s.red()]; }
            for (o, p) in o[odd..].iter_mut().zip(c.chunks(2)) { let q = *p.get(1).unwrap_or(&[F::ZERO; 2]); *o = [p[0][0] + r * (p[0][0] + q[0]), p[0][1] + r * (p[0][1] + q[1])]; } });
        aw = nw; let u = fold1(&gm, r); let m = n / 2; gm = (0..m * m).map(|i| { let (a, c) = (u[2 * (i / m) * m + i % m], u[(2 * (i / m) + 1) * m + i % m]); a + r * (a + c) }).collect(); }
    let comb = eq_table(&rr, F::ONE);
    let mut f: Vec<F> = aw.iter().map(|x| x[1]).collect(); f.resize(1 << m0, F::ZERO);
    let kj: Vec<F> = (0..64).map(|j| (0..nr).fold(F::ZERO, |s, q| s + comb[q] * ee[q][j])).collect();
    let phi = LinMap::new(&sk.fb.iter().map(|e| dot(e, &kj)).collect::<Vec<_>>()); let el = eq_table(&rl[..lo], F::ONE);
    let mut a: Vec<F> = (0..1usize << m0).into_par_iter().with_min_len(256).map(|p| { let (b, l) = (p >> lo, p & ((1 << lo) - 1)); let u = el[l] * eb[b];
        aw.get(p).map_or(F::ZERO, |x| x[0]) + phi.word(0, u.0[0]) + phi.word(1, u.0[1]) + phi.word(2, u.0[2]) }).collect();
    if zk { let sp: Vec<F> = comb[..16].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
        let l3 = ch.send(&[dot(&f, &bw), dot(&g, &a)]); if l3.is_zero() || a[P_STAR].is_zero() || rank_f2(&sp) < 192 { return None; }
        (dbg.comb, dbg.astar, dbg.inner, dbg.l3) = (comb.clone(), a[P_STAR], dot(&f, &a), l3);
        for p in 0..f.len() { f[p] += l3 * g[p]; a[p] = a[p] * l3; } for p in 0..256 { a[p] += bw[p]; } }
    drop(aw); drop(wit); if dbg.rnd.is_some() { dbg.f = f.clone(); } lap("rows");
    let nl = sh.lv.len();
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let fw: Vec<u64> = f.iter().flat_map(|x| x.0).chain([0; 8]).collect(); let mut next = None; let mut tz = vec![];
        let w = if l + 1 < nl { let n = sh.lv[l + 1]; let c = commit(&fw, fmt(sh, l + 1), sh.m(l + 1), n.d, n.t, &[], seed, &[]); ch.words(&c.root); next = Some(c);
            let mut s = ch.tr.chal().v; tz = vec![F::ONE; 1 << m]; for b in 0..m { for i in 0..1 << b { tz[i + (1 << b)] = tz[i] * s; } s = s * s + s; } dot(&f, &tz).0.to_vec() } else { fw[..3 * sh.nfin].to_vec() };
        lap("commit");
        let cut = w.len() - w.len() % 8; ch.words(&w[..cut]); let mut blk = [0u64; 8]; blk[..w.len() - cut].copy_from_slice(&w[cut..]);
        blk[7] = grind(ch.tr.next_tweak(), &std::array::from_fn(|i| ch.tr.st[i].v()), &blk, lv.g)? + (dbg.nogrind == lv.g as usize + 1) as u64; ch.p.extend(&w[cut..]); ch.p.push(blk[7]);
        if !ch.replay.is_empty() { let o = ch.p.len(); blk[7] = ch.replay[o - 1]; for i in 0..w.len() - cut { blk[i] = ch.replay[o - 1 - (w.len() - cut) + i]; } }
        ch.tr.fresh(&mut ch.c, &blk);
        lap("grind");
        let (bits, gam) = query_bits(&mut ch.c, &mut ch.tr, &lv); let ff = fmt(sh, l);
        let xs: Vec<u64> = (0..lv.t).map(|j| (0..lv.d).fold((j as u64) << lv.d, |s, i| s | bits[j * lv.d + i].v() << i)).collect();
        let (o0, cs) = (ch.p.len(), open_columns(&cm, &msg, ff.w, m, &xs, sh.dim(l)));
        for (j, col) in cs.iter().enumerate() { let mut o = vec![0; ff.total()]; unsafe { dress(ff, &ha, &if l > 0 || tape.is_empty() { salts(seed, xs[j]) } else { tape[8 * xs[j] as usize..][..8].try_into().unwrap() }, col.as_ptr(), o.as_mut_ptr()); } ch.p.extend(&o[ff.zero..]);
            cm.path(j, xs[j] as usize & ((1 << lv.d) - 1), &mut ch.p); }
        if l == 0 { (dbg.xs, dbg.cols, dbg.open0) = (xs.clone(), cs, (o0, ch.p.len())); }
        let mut gp = vec![gam.v]; for i in 0..lv.t { gp.push(gp[i] * gam.v); } let o = (l + 1 < nl) as usize;
        for (p, (e, u)) in a.iter_mut().zip(weights(&xs, &gp[o..], m, lv.d)).enumerate() { *e += if o == 1 { u + gp[0] * tz[p] } else { u }; }
        for _ in 0..if o == 1 { sh.lv[l + 1].k } else { m } { let r = ch.send(&sc_msg(&a, &f)); if r.is_zero() { return None; } a = fold1(&a, r); f = fold1(&f, r); }
        if let Some(c) = next { cm = c; msg = fw; } lap("open"); }
    if log { eprintln!(); }
    Some(ch.p)
}
/// A stand-alone univariate-skip round, for recursion/keccak-layer-tower: coefficients of P/s_6 for row weights eh[q + 3 blk] X^(j mod 64).
/// ab is laid out as in the prover above. Unlike that prover's round, this one has three weights per block, not four, skips no mask blocks and has no factor kap(0).
pub fn skip_msg(ab: &[u64], eh: &[F]) -> Vec<F> { let sk = skip();
    let acc = ab.par_chunks(2 * RW * 8).enumerate().fold(|| (vec![Wide::zero(); 576], vec![unsafe { _mm512_setzero_si512() }; 1024]), |(mut acc, mut ex), (gi, o)| unsafe {
        { for q in 0..3 { let e: [F; 8] = std::array::from_fn(|l| eh[q + 3 * (8 * gi + l)]);
            let ld = |s: usize| { let mut t: [V; 64] = std::array::from_fn(|j| _mm512_loadu_si512(o.as_ptr().add(8 * (s + 64 * q + j)) as *const _)); transpose64(&mut t); t };
            let (ta, tb) = (ld(0), ld(RW)); for i in 0..64 { lanes(_mm512_and_si512(ta[i], tb[i]), &e, &mut acc[512 + i]); }
            let (ea, eb) = ex.split_at_mut(512); extend(&ta, ea); extend(&tb, eb);
            for z in 0..64 { let mut pl = [_mm512_setzero_si512(); 15];
                for i in 0..8 { for j in 0..8 { pl[i + j] = _mm512_ternarylogic_epi64(pl[i + j], ea[8 * z + i], eb[8 * z + j], 0x78); } }
                for k in (8..15).rev() { for d in [4, 5, 7, 8] { pl[k - d] = _mm512_xor_si512(pl[k - d], pl[k]); } }
                for i in 0..8 { lanes(pl[i], &e, &mut acc[8 * z + i]); } } } } (acc, ex) }).map(|x| x.0).reduce_with(wsum).unwrap();
    let av: Vec<F> = acc.iter().map(|w| w.red()).collect();
    let rv: Vec<F> = (0..64).map(|z| { let mut s = Wide::zero(); for p in 0..8 { s.acc(av[8 * z + p].widek(sk.gp[p])); } for i in 0..64 { s.acc(av[512 + i].widek(sk.lag[z ^ i])); } s.red() }).collect();
    let rc: Vec<F> = (0..63).map(|k| { let mut s = Wide::zero(); for z in 0..64 { s.acc(rv[z].widek(sk.inv[z][k])); } s.red() }).collect();
    rc }
