//! The verifier, written once over Cx: native check, or circuit for recursion.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::pcs::*; use crate::product::{dummy, wpad, NPAD};
pub struct Rd<'a> { pub p: &'a [u64], pub i: usize }
impl<'a> Rd<'a> { pub fn w(&mut self) -> u64 { self.i += 1; *self.p.get(self.i - 1).unwrap_or(&0) } pub fn d(&mut self) -> Dg { std::array::from_fn(|_| self.w()) }
    pub fn n(&mut self, n: usize) -> Vec<u64> { (0..n).map(|_| self.w()).collect() } }
/// One-time pads for fold messages; replay and records are test hooks.
#[derive(Default, Clone)] pub struct Pads { pub p: Vec<Fv>, pub replay: Vec<F>, pub sent: Vec<F>, pub real: Vec<F> }
pub struct Tr { pub pd: Pads, pub st: Dv, last: Vec<Kv>, n: u64, x: u64, tag: u64, lv28: Kv }
impl Tr {
    /// tag T_TR: a proof's transcript, under the shape's identifier. Otherwise a fold, and sid is (gen, id) << 32.
    pub fn new(key: Dv, tag: u64, sid: u64) -> Tr { let tag = if tag == T_TR { proof_tweak(T_TR, 0, 0, 0) | sid } else { fold_tweak(tag, sid) }; Tr { pd: Pads::default(), st: key, last: vec![], n: 0, x: 0, tag, lv28: Kv::default() } }
    /// Oracle of recursion level lv (< 16, checked by the caller).
    pub fn at(mut self, lv: &Kv) -> Tr { self.lv28 = lv.scale(1 << LEVEL_AT); self }
    pub fn next_tweak(&self) -> u64 { (self.tag | self.n + FIRST) ^ self.lv28.v() }
    pub fn step(&mut self, c: &mut Cx, m: Vec<In>) -> Vec<Kv> { let n = m.len(); let mut it = m.into_iter(); self.n += 1; self.x = 0; let t = c.ck(self.tag | self.n + FIRST - 1).xor(&self.lv28);
        let (iv, o) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&self.st[i]) } else { it.next().unwrap_or(In::Zero) }));
        self.st = o; self.last = iv.to_vec(); iv[4..4 + n].to_vec() }
    pub fn fresh(&mut self, c: &mut Cx, w: &[u64]) -> Vec<Kv> { w.chunks(8).flat_map(|ch| self.step(c, ch.iter().map(|&v| In::New(v)).collect())).collect() }
    pub fn wired(&mut self, c: &mut Cx, w: &[Kv]) { for ch in w.chunks(8) { self.step(c, ch.iter().map(In::Wire).collect()); } }
    pub fn elems(&mut self, c: &mut Cx, r: &mut Rd, n: usize) -> Vec<Fv> { self.fresh(c, &r.n(3 * n)).chunks(3).map(Fv::pack).collect() }
    pub fn chal(&self) -> Fv { Fv::pack(&self.st) }
    /// another output block of the last call
    pub fn more(&mut self, c: &mut Cx) -> Dv { self.x += 1; let t = { assert!(self.x < 128); c.ck(self.tag | self.x << STEP_AT | self.n + FIRST - 1) }.xor(&self.lv28); c.h(&t, &std::array::from_fn(|i| In::Wire(&self.last[i]))).1 }
}
pub const P_STAR: usize = 96; pub const P_SKIP: usize = 128;
pub struct PadPos(pub usize);
impl PadPos { pub fn next(&mut self) -> usize { self.0 = match self.0 { 127 => P_SKIP + 63, 255 => 63, p if p < 64 => p - 1, p => p + 1 }; self.0 } }
enum Op { Scale(Fv), Add(usize, Fv) }
pub fn star_row(sh: &Shape) -> usize { (J_IO >> sh.lo()) + 1 }
pub fn fixed_r(b: usize) -> u64 { let x = 1u64 << (1 << b); kmul(x, kinv(1 ^ x)) }
pub fn fmt(sh: &Shape, l: usize) -> Fmt { if l == 0 { Fmt { level: 0, w: sh.rows + 3 * sh.zk as usize, salt: sh.zk && sh.ns == 0, ns: sh.ns, bin: sh.bin > 0, zero: 4 * (sh.bin / 2), sid: sh.sid() } } else { Fmt { level: l as u64, w: 3 << sh.lv[l].k, salt: false, ns: 0, bin: sh.bin > 0, zero: 4 * (sh.bin / 2), sid: sh.sid() } } }
/// The two public matrix claims left by a verification.
pub struct Claims { pub alpha: [Fv; 2], pub z: Fv, pub s6: Fv, pub xw: Vec<Fv>, pub rl: Vec<Fv>, pub v1: [Kv; 3], pub coef: Vec<Fv>, pub xg: Vec<Fv>, pub rw: Vec<Fv>, pub v2: [Kv; 3], pub st: Dv, pub mv: [Mv; 2], pub reg: Option<RClaim>,
    /** for a family: weight and matrix products of each piece */ pub wid: Vec<Fv>, pub parts: Vec<Mv>, /** the gate's claim: point and value */ pub gate: Option<(Vec<Fv>, [Kv; 3])>, /** the two sides of the last equation, added */ pub err: F }
thread_local!(/** test switch: replaces the gate's hint */ pub static HINT3: std::cell::Cell<Option<F>> = const { std::cell::Cell::new(None) });
/// The extension at rw of a weight w on the three words (1, y, y^2) at each listed position.
fn word_weights(c: &mut Cx, l: &[([u32; 3], &Fv)], rw: &[Fv]) -> Fv { let z = Fv::default(); let all = || l.iter().flat_map(|x| x.0).map(|p| p as usize);
    let tab = |c: &mut Cx, r: &[Fv], lo: usize, hi: usize| { let b = (usize::BITS - (lo ^ hi).leading_zeros()) as usize; (eq_tab(c, &r[..b], (hi & (1 << b) - 1) + 1), eq_at(c, &r[b..], hi >> b), (1 << b) - 1) };
    let (ew, hw, mw) = tab(c, &rw[..8], all().map(|p| p & 255).min().unwrap(), all().map(|p| p & 255).max().unwrap()); let (eb, hb, mb) = tab(c, &rw[8..], all().map(|p| p >> 8).min().unwrap(), all().map(|p| p >> 8).max().unwrap());
    let mut by: std::collections::BTreeMap<usize, Vec<(&Fv, Fv)>> = Default::default();
    for (p, w) in l { let mut cur = !0; for i in 0..3 { let (b, e) = (p[i] as usize >> 8, ew[p[i] as usize & 255 & mw].scale([F::ONE, F::Y, F::Y2][i])); let v = by.entry(b).or_default(); if b == cur { v.last_mut().unwrap().1.acc(&e); } else { v.push((*w, e)); } cur = b; } }
    let s: Vec<(Fv, &Fv)> = by.iter().map(|(b, v)| (c.dot(v.iter().map(|x| (x.0, &x.1)), &z), &eb[b & mb])).collect(); let s = c.dot(s.iter().map(|x| (&x.0, x.1)), &z); prod(c, &[s, hw, hb]) }
/// Region claim: row point, column point, value; node weights and lane table for the accumulating prover.
pub struct RClaim { pub x: Vec<Fv>, pub y: Vec<Fv>, pub v: [Kv; 3], pub a: Vec<F>, pub g: Vec<F>, /** product lane: row lanes, row point, value */ pub xl: Option<(Vec<Fv>, Vec<Fv>, [Kv; 3])> }
pub fn bil(g: &[F], a: &[F], b: &[F]) -> F { dot(&g.chunks(a.len()).map(|r| dot(r, a)).collect::<Vec<_>>(), b) }
pub fn vals(v: &[Fv]) -> Vec<F> { v.iter().map(|x| x.v).collect() }
pub fn dot(a: &[F], b: &[F]) -> F { let mut s = Wide::zero(); for (x, y) in a.iter().zip(b) { s.acc(x.wide(y)); } s.red() }
/// Marginals (high, low kb bits) of an eq table.
pub fn marg(t: &[F], kb: usize) -> (Vec<F>, Vec<F>) { let mut lo = vec![F::ZERO; 1 << kb]; (t.chunks(1 << kb).map(|c| { let mut s = F::ZERO; for (a, b) in lo.iter_mut().zip(c) { *a += *b; s += *b; } s }).collect(), lo) }
/// product with a matrix coefficient (mostly 1, y, y^2)
#[inline(always)] pub fn cmul(c: &F, a: &F) -> F { let [x, y, z] = a.0; match c.0 { [1, 0, 0] => *a, [0, 1, 0] => F([z, x ^ z, y]), [0, 0, 1] => F([y, y ^ z, x ^ z]), _ => *c * *a } }
#[inline(always)] pub fn cix(cw: usize, v: u32) -> usize { (v as usize >> 8) * cw + (v as usize & 255) - J_IO }
/// M v per slot: row r*2^kb + c of the repeated part is rep[r].0 * el[c] + rep[r].1
#[derive(Default)] pub struct Mv { pub(crate) el: Vec<F>, pub(crate) rep: Vec<Vec<(F, F)>>, pub(crate) top: Vec<Vec<F>>, /** empty rows skipped before top, by slot (pieces of a family) */ pub(crate) lo: Vec<usize> }
impl Mv {
    pub fn block(ej: &[F], eb: &[F]) -> Mv { Mv { el: vec![F::ONE], rep: vec![vec![]; 3], top: apply(|y| ej[y & 255] * eb[y >> 8], |a, b| *a + *b).into(), lo: vec![] } }
    fn lo(&self, i: usize) -> usize { *self.lo.get(i).unwrap_or(&0) }
    pub fn glue(c: &Circuit, ej: &[F], eb: &[F]) -> Mv { let cw = c.sh.words() - J_IO; let (eh, el) = marg(eb, c.kb); let tab = |e: &[F]| -> Vec<F> { e.iter().flat_map(|b| ej[J_IO..J_IO + cw].iter().map(move |j| *j * *b)).collect() };
        let (ct, cg) = (tab(&eh[..c.sh.cap() >> c.kb]), tab(&eb[..c.tb])); let loc = |v: u32| &ct[cix(cw, v >> 8 >> c.kb << 8 | v & 255)];
        let rep = c.rep.iter().map(|m| (0..m.ptr.len()).map(|n| { let mut s = (F::ZERO, F::ZERO); for e in m.row(n) { if e.0 as usize >> 8 < c.tb { s.1 += cmul(&e.1, &cg[cix(cw, e.0)]); } else { s.0 += cmul(&e.1, loc(e.0)); } } s }).collect()).collect();
        let top = c.top.iter().map(|m| (0..m.ptr.len()).map(|n| { let mut s = F::ZERO; for e in m.row(n) { s += if c.kb == 0 { cmul(&e.1, loc(e.0)) } else { cmul(&e.1, loc(e.0)) * el[e.0 as usize >> 8 & (el.len() - 1)] }; } s }).collect()).collect();
        Mv { el, rep, top, lo: vec![] } }
    pub fn many(cs: &[Circuit], ej: &[F], eb: &[F]) -> Vec<Mv> { let Some(c) = cs.first() else { return vec![] }; let cw = c.sh.words() - J_IO; let ct: Vec<F> = eb[..c.sh.cap()].iter().flat_map(|b| ej[J_IO..J_IO + cw].iter().map(move |j| *j * *b)).collect();
        let lo = |m: &Csr| m.ptr.partition_point(|p| *p == 0);
        cs.iter().map(|c| Mv { el: vec![F::ONE], rep: vec![vec![]; NS], lo: c.top.iter().map(lo).collect(), top: c.top.iter().map(|m| (lo(m)..m.ptr.len()).map(|n| { let mut s = F::ZERO; for e in m.row(n) { s += cmul(&e.1, &ct[cix(cw, e.0)]); } s }).collect()).collect() }).collect() }
    pub fn dot(&self, coef: &[F], er: &[F]) -> F { let k = self.el.len(); let (rh, rl) = marg(er, k.trailing_zeros() as usize); let u = dot(&rl, &self.el);
        (0..self.top.len()).fold(F::ZERO, |s, i| { let (mut a, mut b) = (Wide::zero(), Wide::zero()); for (x, e) in self.rep[i].iter().zip(&rh) { a.acc(x.0.wide(e)); if !x.1.is_zero() { b.acc(x.1.wide(e)); } }
            s + coef[i] * (a.red() * u + b.red() + dot(&self.top[i], &er[self.rep[i].len() * k + self.lo(i)..])) }) }
    /// n += sum_slot coef * (M v)
    pub fn expand(&self, coef: &[F], n: &mut [F]) { let k = self.el.len(); let mut t = vec![(F::ZERO, F::ZERO); self.rep.iter().map(|r| r.len()).max().unwrap()];
        for i in 0..self.top.len() { for (a, x) in t.iter_mut().zip(&self.rep[i]) { a.0 += coef[i] * x.0; a.1 += coef[i] * x.1; } for (a, x) in n[self.rep[i].len() * k + self.lo(i)..].iter_mut().zip(&self.top[i]) { *a += coef[i] * *x; } }
        for (c, x) in n.chunks_mut(k).zip(&t) { for (a, e) in c.iter_mut().zip(&self.el) { *a += x.0 * *e + x.1; } } } }
/// Visit u^T M of slot s entry by entry: f(column, local, value); a local entry stands for columns shifted by c with factor rl[c].
pub fn left(c: &Circuit, s: usize, coef: F, er: &[F], rh: &[F], mut f: impl FnMut(u32, bool, F)) {
    for n in 0..c.rep[s].ptr.len() { let u = coef * rh[n]; for e in c.rep[s].row(n) { f(e.0, e.0 as usize >> 8 >= c.tb, cmul(&e.1, &u)); } }
    for n in c.top[s].ptr.partition_point(|p| *p == 0)..c.top[s].ptr.len() { let u = coef * er[c.base(s) + n]; for e in c.top[s].row(n) { f(e.0, false, cmul(&e.1, &u)); } } }
pub fn skip_rows(z: F, xw: &[F]) -> Vec<F> { let e = eq_table(xw, F::ONE); lagrange(z).iter().flat_map(|l| e.iter().map(|y| *y * *l).collect::<Vec<_>>()).collect() }
/// 1 / eq(fixed r_3..r_5, i): the dot lane's a and c columns are pre-divided by the zerocheck weight
pub fn dot_w(i: usize) -> u64 { kinv((0..3).fold(1, |s, b| kmul(s, fixed_r(3 + b) ^ (!i >> b & 1) as u64))) }
/// Slot coefficients from the powers of alpha and mu and the challenges x_3..x_5.
pub fn slot_coef(c: &mut Cx, ln: usize, ap: &[Fv], mu: &[Fv], x: &[Fv]) -> Vec<Fv> { let mut o = vec![Fv::default(); NS]; let e = eq_tab(c, x, 8); let q = ln + 1;
    for l in 0..ln { o[4 * l..4 * l + 4].clone_from_slice(&[ap[3 * l + 3].clone(), ap[3 * l + 4].clone(), mu[l + 1].clone(), ap[3 * l + 5].clone()]); }
    o[S_DC] = c.mul(&mu[q], &e[0]).scalek(dot_w(0)); for i in 0..8 { o[S_DA + i] = c.mul(&ap[3 * q], &e[i]).scalek(dot_w(i)); o[S_DB + i] = c.mul(&ap[3 * q + 1], &e[i]); } o }
pub fn powers(c: &mut Cx, g: &Fv, n: usize) -> Vec<Fv> { let mut p = vec![c.cf(F::ONE), g.clone()]; for i in 1..n { let t = c.mul(&p[i], g); p.push(t); } p }
/// Multilinear evaluation with dot gates, three variables at a time.
pub fn mle(c: &mut Cx, v: &[Fv], r: &[Fv]) -> Fv { let mut v = v.to_vec(); for x in r.chunks(3) { if v.len() <= 8 { v = vec![fold(c, &v, x)]; continue; }
    let e = eq_tab(c, x, 1 << x.len()); v = v.chunks(e.len()).map(|g| c.dot(g.iter().zip(&e), &Fv::default())).collect(); } v.pop().unwrap() }
pub fn fold(c: &mut Cx, v: &[Fv], r: &[Fv]) -> Fv { let mut v = v.to_vec();
    for x in r { v = v.chunks(2).map(|p| if p.len() == 2 { c.mul_add(x, &p[0].add(&p[1]), &p[0]) } else { c.mul_add(x, &p[0], &p[0]) }).collect(); } v.pop().unwrap() }
pub fn prod(c: &mut Cx, v: &[Fv]) -> Fv { if v.is_empty() { return c.cf(F::ONE); } let mut a = v[0].clone(); for x in &v[1..] { a = c.mul(&a, x); } a }
pub fn eq_at(c: &mut Cx, r: &[Fv], i: usize) -> Fv { let v: Vec<Fv> = r.iter().enumerate().map(|(b, x)| if i >> b & 1 == 1 { x.clone() } else { c.not(x) }).collect(); prod(c, &v) }
pub fn eq_pt(c: &mut Cx, a: &[Fv], b: &[Fv]) -> Fv { let v: Vec<Fv> = a.iter().zip(b).map(|(x, y)| c.not(&x.add(y))).collect(); prod(c, &v) }
pub fn eq_tab(c: &mut Cx, r: &[Fv], n: usize) -> Vec<Fv> { let mut t = vec![c.cf(F::ONE)];
    for (b, x) in r.iter().enumerate().rev() { let need = (n + (1 << b) - 1) >> b; let mut u = vec![];
        for e in &t { let p = if b + 1 == r.len() { x.clone() } else { c.mul(e, x) }; u.push(e.add(&p)); u.push(p); } u.truncate(need); t = u; } t }
/// one plain sumcheck round: message (h0, h2)
pub fn round(c: &mut Cx, tr: &mut Tr, rd: &mut Rd, t: &mut Fv) -> Fv { let m = tr.elems(c, rd, 2); let r = tr.chal();
    let u = c.mul_add(&r, &m[1], &t.add(&m[1])); *t = c.mul_add(&r, &u, &m[0]); r }
fn horner(c: &mut Cx, v: &[Fv], g: &Fv) -> Fv { let mut a = v.last().unwrap().clone(); for x in v[..v.len() - 1].iter().rev() { a = c.mul_add(&a, g, x); } a }

pub fn open(c: &mut Cx, rd: &mut Rd, f: Fmt, d: usize, j: usize, b: &[Kv], lv28: &Kv) -> (Vec<Kv>, Dv) {
    let idx = |c: &Cx, base: u64, s: usize| { let mut t = c.ck(base | (j as u64) << (d - s)).xor(lv28); for i in s..d { t.acc_bit(&b[i], 1 << (i - s)); } t };
    let mut data = vec![]; let mut cur: Dv = Default::default(); let t0 = idx(c, 0, 0);
    for s in 0..f.blocks() { let inp = std::array::from_fn(|i| if i < 4 && s > 0 { In::Wire(&cur[i]) } else if 8 * s + i < f.total() && 8 * s + i >= f.zero { In::New(rd.w()) } else { In::Zero });
        let (iv, o) = c.h(&t0.xor(&c.ck(f.tw(T_LEAF, s as u64, 0))), &inp); data.extend_from_slice(&iv[if s == 0 { f.zero + 4 * f.salt as usize } else { 4 }..]); cur = o; }
    data.truncate(f.w + f.ns);
    let mut o = 0; let mut s = 0;
    while d - o >= 3 && !f.bin { let p = c.mulk(&b[o + 2], &b[o + 1]); let e2 = b[o + 2].xor(&p); let q = c.mulk(&b[o], &e2); let e1 = b[o].xor(&q); let f1 = b[o + 1].xor(&p).xor(&q); o += 3;
        let t = idx(c, f.tw(T_NODE, 4 * s, 0), o); let mut tl = t.clone(); tl.acc_bit(&f1, 1 << STEP_AT); tl.acc_bit(&p, 2 << STEP_AT);
        let s0 = rd.d(); let s1 = if p.v() == 1 { [0; 4] } else { rd.d() }; let (iv, u) = c.node_iv(&tl, &cur, &e1, &e2, [&s0, &s1]); cur = u; c.enforce(p.f(), &Fv::pack(&iv[8..]), &Fv::default()); c.enforce(p.f(), iv[11].f(), &Fv::default());
        let (s0, s1) = (rd.d(), rd.d()); cur = c.node(&t.xor(&c.ck(3 << STEP_AT)), &cur, &f1, &p, [&s0, &s1]); s += 1; }
    while o < d { o += 1; let t = idx(c, f.tw(T_NODE, 4 * s, 0), o); let s0 = rd.d(); cur = c.node2(&t, &cur, &b[o - 1], &s0); s += 1; }
    (data, cur)
}
/// Query bits and the batching challenge after a nonce was absorbed.
pub fn query_bits(c: &mut Cx, tr: &mut Tr, l: &Level) -> (Vec<Kv>, Fv) { let mut w = tr.st.to_vec(); let n = (l.g as usize + l.t * l.d + 63) / 64;
    while w.len() < n + 3 { w.extend(tr.more(c)); }
    let mut b = vec![]; for i in 0..n { b.extend(c.bits(&w[i], if i == 0 { l.g } else { 0 }, 64)); } (b, Fv::pack(&w[n..n + 3])) }

pub fn verify_in(c: &mut Cx, ci: &Circuit, key: Dv, x: &[Kv; 7], proof: &[u64]) -> Claims { assert!(c.mode == Mode::Native || ci.alt.is_empty(), "these nodes take no family"); verify_family_in(c, ci, key, x, proof) }
/// As verify_in, also for a family inside a circuit, whose caller must accumulate the claim on the pieces (wid, parts) and the gate's claim.
pub fn verify_family_in(c: &mut Cx, ci: &Circuit, key: Dv, x: &[Kv; 7], proof: &[u64]) -> Claims {
    let sh = &ci.sh; sh.check(); c.ok &= x[5].v() < 16; let (nb, ng, ln, k0, lo, zk) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk);
    let rd = &mut Rd { p: proof, i: 0 }; let tr = &mut Tr::new(key, T_TR, sh.sid()).at(&x[5]); let lv28 = tr.lv28.clone(); assert!(sh.lv.iter().all(|l| l.t << l.d < 1 << 28)); let mut pp = PadPos(P_STAR); let mut ops = vec![];
    let mut xs = vec![c.ck(1)]; xs.extend_from_slice(x); tr.wired(c, &xs);
    let f0 = fmt(sh, 0); let mut root = tr.fresh(c, &rd.n(if sh.ns > 0 { 3 + f0.w + f0.ns } else { 4 })); let ha = root.split_off(4);
    let mut r: Vec<Fv> = (0..6).map(|b| c.cf(F::k(fixed_r(b)))).collect(); let mut p = tr.chal();
    let xe = ci.reg.as_ref().and_then(|g| g.x.as_ref()).map_or(0, |x| x.e()); let (mut ww, mut xq, mut c2, mut g16): (Vec<Fv>, Vec<Fv>, Fv, Fv) = Default::default();
    macro_rules! wround { ($n:expr, $r:expr, $t:expr) => {{ let m = tr.elems(c, rd, $n); let x = tr.chal(); let w: Vec<Fv> = powers(c, &x, $n)[1..].iter().map(|y| y.add($r)).collect(); $t = c.dot(w.iter().zip(&m), &$t); (x, w) }} }
    if xe > 0 { let (mut t, mut x1) = (Fv::default(), vec![]); for b in 0..xe { let (x, w) = wround!(5, &p, t); ww.extend(w); x1.push(x); if b + 1 < xe { p = c.mul(&p, &p); } }
        let v = tr.elems(c, rd, 10); let mut gr = vec![tr.chal()]; for b in 0..4 { let u = c.mul(&gr[b], &gr[b]); gr.push(u); }
        let (a, b) = (prod(c, &[0, 2, 4, 6].map(|i| v[i].clone())), prod(c, &[1, 3, 5, 7].map(|i| v[i].clone()))); t = c.dot([(&a, &v[8]), (&b, &v[9])], &t);
        let (a, b) = (fold(c, &v[..8], &gr[..3]), fold(c, &v[8..], &gr[..1])); c2 = c.dot([(&gr[3], &a.add(&b)), (&gr[4], &t)], &a); g16 = gr.pop().unwrap(); let ex = xe.saturating_sub(ng);
        for rb in gr.iter().chain(&x1[..ex]) { let (x, w) = wround!(8, rb, c2); ww.extend(w); xq.push(x); } p = xq.last().unwrap().clone(); r.extend_from_slice(&x1[ex..]); }
    while r.len() < ng + 6 { r.push(p.clone()); p = c.mul(&p, &p); }
    let mu = powers(c, &p, ln + 1 + (xe > 0) as usize); let n2w = ww.len();
    let rc = tr.elems(c, rd, 63); let z = tr.chal(); let mut zp = vec![z.clone()]; for i in 0..6 { let t = c.mul(&zp[i], &zp[i]); zp.push(t); }
    let s6 = zp[6].add(&zp[4]).add(&zp[2]).add(&zp[0]); c.div(&mu[0], &s6); let t = horner(c, &rc, &z); let mut t = c.mul(&t, &s6); if xe > 0 { t = c.mul_add(&mu[ln + 2], &c2, &t); }
    let mut xz = vec![];
    for rb in &r { if xz.len() >= 6 && xe > 0 && xq.len() < xe + 4 { let (x, mut w) = wround!(8, rb, t); ww.extend(w.split_off(2)); xq.push(x.clone()); xz.push(x); if zk { for w in w { ops.push(Op::Add(pp.next(), w)); } } continue; }
        let m = tr.elems(c, rd, 2); let x = tr.chal(); let w1 = rb.add(&x); let w2 = c.mul_add(&x, &x, rb);
        t = c.dot([(&w1, &m[0]), (&w2, &m[1])], &t); xz.push(x);
        if zk { ops.push(Op::Add(pp.next(), w1)); ops.push(Op::Add(pp.next(), w2)); } }
    let mut l1 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l1 = tr.chal(); let u = c.mul_add(&l1, &m[1], &m[0]); t = c.mul_add(&l1, &u, &t);
        ops.push(Op::Add(pp.next(), l1.clone())); ops.push(Op::Add(pp.next(), c.mul(&l1, &l1))); }
    let nx = if xe > 0 { 9 } else { 0 }; let ev = tr.elems(c, rd, 4 + 2 * ln + nx); let ap = powers(c, &tr.chal(), 5 + 3 * ln + nx + (ci.kappa() > 0) as usize + 2 * ci.gate.is_some() as usize);
    if xe > 0 { let v = &ev[4 + 2 * ln..]; let f: Vec<Fv> = (0..4).map(|j| c.mul_add(&v[2 * j], &v[2 * j + 1], &v[8])).collect(); let f = prod(c, &f); t = c.dot(v.iter().zip(&ap[6 + 3 * ln..]).chain([(&f, &mu[ln + 2])]), &t); }
    for q in 0..ln + 2 { let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
        let u = if q == 0 { ev[1].add(&ap[ca]) } else { c.mul_add(&mu[q], &ev[2 * q + 1], &ap[ca]) }; t = c.dot([(&ev[2 * q], &u), (&ev[2 * q + 1], &ap[cb])], &t);
        if zk { for i in [ca, cb] { ops.push(Op::Add(pp.next(), c.mul(&l1, &ap[i]))); } } }
    let xp = fold(c, &xs.iter().map(|k| k.f().clone()).collect::<Vec<_>>(), &xz[..3]); t = c.mul_add(&xp, &ap[5 + 3 * ln], &t);
    let mut coef = slot_coef(c, ln, &ap, &mu, &xz[3..6]); let tab = |r: &[Fv]| eq_table(&vals(r), F::ONE); let mut gs = vec![];
    let mut wid = vec![];
    if ci.kappa() > 0 { let a = ap[6 + 3 * ln].clone(); let e0 = eq_at(c, &xz[6..], 0); let mut u = Fv::default();
        for j in 0..ci.kappa() { let m = tr.elems(c, rd, 1); let g = tr.chal(); coef[S_SEL + 2 * j] = c.mul(&a, &g); coef[S_SEL + 2 * j + 1] = c.mul(&a, &m[0]); u = c.mul_add(&coef[S_SEL + 2 * j], &m[0], &u); gs.push(g); }
        coef[S_Q] = a; t = c.mul_add(&u, &e0, &t); let e = eq_tab(c, &gs, 1 << gs.len());
        wid = (0..ci.pieces().len()).map(|i| { let mut w = Fv::default(); for (k, x) in e.iter().enumerate() { if ci.members_of(i) >> k & 1 == 1 { w.acc(x); } } w }).collect(); }
    let (mut gm, mut gate) = (vec![], None);
    if let Some(g) = &ci.gate { let mut x = vec![]; for _ in &g.r { gm.extend(tr.elems(c, rd, 1)); x.push(tr.chal()); } let s = c.dot(x.iter().zip(&gm), &Fv::default());
        let v = HINT3.get().unwrap_or_else(|| if c.mode == Mode::Setup { F::ZERO } else { g.poly.eval(&vals(&x)) }).0.map(|w| c.word(w)); t = c.dot([(&ap[7 + 3 * ln], &Fv::pack(&v)), (&ap[8 + 3 * ln], &s)], &t); gate = Some((x, v)); }
    macro_rules! padded { () => {{ let r = round(c, tr, rd, &mut t);
        if zk { ops.push(Op::Scale(r.clone())); ops.push(Op::Add(pp.next(), c.cf(F::ONE))); ops.push(Op::Add(pp.next(), c.mul_add(&r, &r, &r))); } r }} }
    let rs: Vec<Fv> = (0..nb * ci.reg.is_some() as usize).map(|_| padded!()).collect();
    let rl: Vec<Fv> = (0..14).map(|_| padded!()).collect();
    let (mv1, v) = if let Some(v) = c.block_value([ap[1].v, ap[2].v], z.v, &xz[..8], &rl) { (Mv::default(), v) } else { let mv1 = Mv::block(&tab(&rl[..8]), &tab(&rl[8..])); let (e, l) = (tab(&xz[..8]), lagrange(z.v)); let g = |k: usize| dot(&l, &mv1.top[k].chunks(256).map(|r| dot(&r[..RW], &e)).collect::<Vec<_>>()); let v = ap[1].v * g(0) + ap[2].v * g(1) + g(2); (mv1, v) }; let v1: [Kv; 3] = std::array::from_fn(|i| c.word(v.0[i])); let mut v1f = Fv::pack(&v1);
    let reg = ci.reg.as_ref().map(|q| { let (x, y) = (xz[..8 + q.s].to_vec(), [&rl[..8], &rs[..q.s]].concat()); let a = q.pl.back([ap[1].v, ap[2].v, F::ONE], &vals(&x)); let g = q.pl.lanes(&a, &vals(&x), &vals(&y)); let v = bil(&g, &lagrange(z.v), &tab(&rl[8..])); let v = v.0.map(|w| c.word(w));
        // e = sum of eq(x, blk) eq(rs, blk) over blocks outside [base, end); lt[i] sums the blocks below a bound
        let (mut all, mut lt, mut v3) = (mu[0].clone(), [Fv::default(), Fv::default()], Fv::pack(&v));
        for b in 0..nb { let p1 = c.mul(&xz[8 + b], &rs[b]); let e = c.not(&xz[8 + b].add(&rs[b])); let p0 = e.add(&p1); if b >= q.s { v3 = c.mul(&v3, &p0); }
            for (l, n) in lt.iter_mut().zip([q.base, q.base + q.nblk]) { *l = if n >> b & 1 == 1 { c.dot([(&p0, &all), (&p1, &*l)], &Fv::default()) } else { c.mul(&p0, l) }; } all = c.mul(&all, &e); }
        v1f = c.mul_add(&v1f, &all.add(&lt[0]).add(&lt[1]), &v3); let xl = q.x.as_ref().map(|t| { let (mut p, mut k) = (vec![], vec![ap[6 + 3 * ln].clone()]); for b in [1, 2, 4, 8] { let n = c.not(&ap[b]); p.push(c.div(&ap[b], &n)); k.push(n); } // a / 0 with a = 1 is rejected
            let v = t.eval(&tab(&p)[..9], &vals(&xq[..4]), &vals(&xq[4..]), &tab(&y[..8])[..t.nw], &tab(&y[8..]), &tab(&rl[8..])).0.map(|w| c.word(w)); k.extend(rs[q.s..].iter().map(|r| c.not(r))); let k = prod(c, &k); v1f = c.mul_add(&k, &Fv::pack(&v), &v1f);
            (xq[4..10].to_vec(), [&p, &xq[..4], &xq[10..]].concat(), v) }); RClaim { x, y, v, a, g, xl } });
    let (mut l2, mut wst) = (Fv::default(), Fv::default());
    if zk { let m = tr.elems(c, rd, 1); l2 = tr.chal(); wst = c.mul(&v1f, &l2); t = c.mul_add(&wst, &m[0], &t); ops.push(Op::Add(pp.next(), wst.clone())); }
    let s = tr.elems(c, rd, 64); let sg = [tr.chal(), Fv::pack(&tr.more(c))];
    let e = mle(c, &s, &rl[8..]); t = c.mul_add(&v1f, &e, &t);
    let mut a = Fv::default();
    for j in (0..64).rev() { let mut y = Fv::default(); for i in 0..64 { y.acc(&s[i].scalek(moore()[j][i])); } a = c.dot([(&sg[j / 32], &y), (&a, &a)], &Fv::default()); }
    t.acc(&a);
    let rr: Vec<Fv> = (0..k0).map(|_| padded!()).collect();
    let mut comb = eq_tab(c, &rr, sh.rows); let mut l3 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l3 = tr.chal(); let u = c.mul_add(&l3, &m[1], &t); t = c.mul_add(&l3, &u, &m[0]); comb.extend([l3.clone(), l3.scale(F::Y), l3.scale(F::Y2)]); }
    let us: Vec<Fv> = (0..sh.ns).map(|k| c.dot(comb.iter().zip(ha[k..].iter().map(|x| x.f())), &Fv::default())).collect();
    if zk { comb.truncate(sh.rows + 1); } let star = comb[star_row(sh)].clone(); let rowc: Vec<Fv> = if xe > 0 && zk { [42, 45].map(|q| comb[q].add(&comb[q + 1].scale(F::Y)).add(&comb[q + 2].scale(F::Y2))).to_vec() } else { vec![] }; let mut comb = [us, comb].concat();
    let nl = sh.lv.len(); let mut rp: Vec<Fv> = vec![]; let mut fin = vec![]; let mut qs = vec![];
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let mut vs = vec![]; let mut pts: Vec<Vec<Fv>> = vec![]; let mut nroot = vec![];
        let nw = if l + 1 < nl { nroot = tr.fresh(c, &rd.n(4)); let mut s = vec![tr.chal()]; for b in 1..m { let u = c.mul_add(&s[b - 1], &s[b - 1], &s[b - 1]); s.push(u); } pts.push(s); 3 } else { 3 * sh.nfin };
        let w = rd.n(nw); let cut = nw - nw % 8;
        let mut wv = tr.fresh(c, &w[..cut]); let nonce = rd.w();
        wv.extend(tr.step(c, (0..8).map(|i| if i == 7 { In::New(nonce) } else if cut + i < nw { In::New(w[cut + i]) } else { In::Zero }).collect()));
        let fv: Vec<Fv> = wv[..nw].chunks(3).map(Fv::pack).collect(); if l + 1 < nl { vs = fv; } else { fin = fv; }
        let (bits, g) = query_bits(c, tr, &lv); let f = fmt(sh, l); let mut roots = vec![];
        for j in 0..lv.t { let b = &bits[j * lv.d..(j + 1) * lv.d]; let (data, rt) = open(c, rd, f, lv.d, j, b, &lv28); roots.extend(rt);
            let nk = if l == 0 { sh.ns + sh.rows } else { 0 }; let dv: Vec<Fv> = data[..nk].iter().map(|k| k.f().clone()).chain(data[nk..].chunks(3).map(Fv::pack)).collect();
            vs.push(c.dot(comb.iter().zip(&dv), &Fv::default()));
            pts.push((0..m).map(|s| { let mut k = c.ck(omega((j as u64) << lv.d >> s)); for i in s..lv.d { k.acc_bit(&b[i], cantor()[i - s]); } k.f().clone() }).collect()); }
        let mut cur: Vec<Kv> = roots[..4].to_vec();
        for (i, ch) in roots[4..].chunks(8).enumerate() { cur.extend_from_slice(ch); let t = c.ck(f.tw(T_ROOT, 0, i as u64)).xor(&lv28); cur = c.h(&t, &std::array::from_fn(|i| cur.get(i).map_or(In::Zero, In::Wire))).1.to_vec(); }
        for i in 0..4 { c.eqk(&cur[i], &root[i]); } root = nroot;
        let g = powers(c, &g, vs.len()); t = c.dot(vs.iter().zip(&g[1..]), &t); qs.push((pts, g, rp.len()));
        for _ in 0..if l + 1 < nl { sh.lv[l + 1].k } else { m } { rp.push(round(c, tr, rd, &mut t)); }
        if l + 1 < nl { let k = sh.lv[l + 1].k; comb = eq_tab(c, &rp[rp.len() - k..], 1 << k); } }
    c.ok &= rd.i == proof.len(); assert!(!zk || pp.0 >= sh.lv[0].t);
    // final weight
    let rw: Vec<Fv> = rp[..lo].iter().chain(&rr).chain(&rp[lo..]).cloned().collect();
    let (mv2, v, mvs) = if let Some(v) = c.glue_value(ci, &coef, &xz[6..], &rw) { (Mv::default(), v, vec![]) } else {
        let (ej, eb, er, cf) = (tab(&rw[..8]), tab(&rw[8..]), tab(&xz[6..]), vals(&coef)); let mvs: Vec<Mv> = Mv::many(ci.pieces(), &ej, &eb); let mv2 = if mvs.is_empty() { Mv::glue(ci, &ej, &eb) } else { Mv::default() };
        let v = if mvs.is_empty() { mv2.dot(&cf, &er) } else { mvs.iter().zip(&wid).fold(F::ZERO, |s, (m, e)| s + e.v * m.dot(&cf, &er)) }; (mv2, v, mvs) }; let v2: [Kv; 3] = std::array::from_fn(|i| c.word(v.0[i]));
    let u = eq_pt(c, &xz[..3], &rw[..3]); let w = eq_at(c, &rw[3..], sh.one() as usize >> 3); let u = c.mul(&u, &w); let mut u = c.mul_add(&u, &ap[5 + 3 * ln], &Fv::pack(&v2));
    if let (Some(g), Some((x, _))) = (&ci.gate, &gate) { let (one, iv) = (c.cf(F::ONE), c.div(&mu[0], &ap[1])); // alpha = 0 is rejected, as the prover aborts on it
        let l: Vec<([u32; 3], &Fv)> = g.p.iter().cloned().zip(x).chain(g.r.iter().cloned().zip(&gm)).chain([(g.u, &one), (g.y, &iv)]).collect(); let s = word_weights(c, &l, &rw); u = c.mul_add(&s, &ap[8 + 3 * ln], &u); }
    let sc = prod(c, &[&rl[..], &rs].concat()); let mut wt = c.mul(&u, &sc);
    let mut cv: Vec<Fv> = rl[..8].iter().chain(if rs.is_empty() { &xz[8..] } else { &rs[..] }).cloned().collect(); let nv = 8 + nb; let (n1, n2) = (8 + k0 - 3, 8 + k0);
    let (mut zh, mut ih) = (Fv::default(), Fv::default());
    if zk { let k = eq_at(c, &cv[n2..], 0); cv.push(k); cv.push(l2); zh = eq_at(c, &rw[n2..], 0); let u = eq_at(c, &rw[n1..n2], 2); ih = c.mul(&u, &zh); }
    cv.push(sg[1].clone()); cv.push(sg[0].clone()); let rw1: Vec<Fv> = rw.iter().map(|x| c.not(x)).collect();
    for j in 0..64 { if j == 32 { cv.pop(); } if j > 0 { for x in cv.iter_mut() { *x = c.mul(x, x); } }
        let f: Vec<Fv> = (0..nv).map(|b| cv[b].add(&rw1[b])).collect(); let mut u;
        if zk { u = prod(c, &f[n2..]); u = c.mul_add(&cv[nv], &zh, &u); for b in n1..n2 { u = c.mul(&u, &f[b]); } u = c.mul_add(&cv[nv + 1], &ih, &u); for b in 0..n1 { u = c.mul(&u, &f[b]); } }
        else { u = prod(c, &f); }
        wt = c.mul_add(&u, cv.last().unwrap(), &wt); }
    if zk { let et = eq_tab(c, &rp[..8], 256); let u = c.mul(&wst, &star); let mut u = c.mul(&u, &et[P_STAR]);
        if xe > 0 { let z = Fv::default(); let part = |c: &mut Cx, w: &[Fv], o: usize, a: &Fv| { let s = [0, 1].map(|k| c.dot(w.iter().enumerate().filter(|(i, _)| (i + o) % 2 == k).map(|(i, w)| (w, &et[wpad(i + o).1])), &z)); c.dot(s.iter().zip(&rowc), a) };
            let e = eq_tab(c, &xq[..3], 8); let (n3, n0, n4) = (c.not(&xq[3]), c.not(&xq[0]), c.not(&xq[4])); let mut gw: Vec<Fv> = e.iter().map(|e| c.mul(e, &n3)).collect(); gw.push(c.mul(&n0, &xq[3])); gw.push(gw[8].add(&xq[3]));
            let k = [c.mul(&n4, &ap[6 + 3 * ln]), c.mul(&xq[4], &ap[6 + 3 * ln]), c.mul(&n4, &gw[0])]; let dw: Vec<Fv> = (0..NPAD).map(|i| { let (q, g, s) = dummy(i); if s == 0 { c.mul(&k[q], &gw[g]) } else { c.mul(&k[2], &ap[6 + 3 * ln + s]) } }).collect();
            let a = part(c, &ww[..5 * xe], NPAD, &z); let a = c.mul(&a, &g16); let a = part(c, &ww[5 * xe..n2w], NPAD + 5 * xe, &a); let (d, h) = (part(c, &dw, 0, &z), eq_at(c, &xq[5..], 0));
            let a = c.dot([(&a, &mu[ln + 2]), (&d, &h)], &z); let a = part(c, &ww[n2w..], NPAD + n2w, &a); u = c.mul_add(&a, &sc, &u); }
        wt = c.mul_add(&u, &zh, &wt);
        let mut b = Fv::default();
        let u = horner(c, &et[P_SKIP..P_SKIP + 63], &z); let mut q = vec![(u, s6.clone())];
        for o in &ops { match o { Op::Add(p, w) => q.push((w.clone(), et[*p].clone())), Op::Scale(r) => { let u = c.dot(q.iter().map(|x| (&x.0, &x.1)), &b); q = vec![(u, r.clone())]; } } }
        b = c.dot(q.iter().map(|x| (&x.0, &x.1)), &b);
        let u = c.mul(&b, &zh); wt = c.mul_add(&wt, &l3, &u); }
    let kap: Vec<Fv> = rp.iter().map(|x| { let n = c.not(x); c.div(&n, x) }).collect();
    let mut acc = Fv::default(); // sum over levels of (prod of r from the level's offset) * gamma * horner
    for (l, (pts, g, off)) in qs.iter().enumerate() { let e: Vec<Fv> = pts.iter().map(|s| { let f: Vec<Fv> = s.iter().zip(&kap[*off..]).map(|(a, b)| a.add(b)).collect(); prod(c, &f) }).collect();
        acc = c.dot(e.iter().zip(&g[1..]), &acc);
        for b in *off..if l + 1 < nl { qs[l + 1].2 } else { rp.len() } { acc = c.mul(&acc, &rp[b]); } }
    wt.acc(&acc);
    let fe = mle(c, &fin, &rp[qs[nl - 1].2..]); c.enforce(&fe, &wt, &t); let err = fe.v * wt.v + t.v;
    Claims { alpha: [ap[1].clone(), ap[2].clone()], z, s6, xw: xz[..8].to_vec(), rl, v1, coef, xg: xz[6..].to_vec(), rw, v2, st: tr.st.clone(), mv: [mv1, mv2], reg, wid, parts: mvs, gate, err }
}
pub fn verify(ci: &Circuit, x: &[u64; 8], proof: &[u64]) -> (bool, Count) { let mut c = Cx::native(); let key = c.cd(&ci.vk);
    let xs = std::array::from_fn(|i| c.ck(x[i + 1])); verify_in(&mut c, ci, key, &xs, proof); (c.ok && x[0] == 1, c.n) }
