//! The verifier, written once over Cx: native check, or circuit for recursion.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::pcs::*; use crate::fast::*;
pub struct Rd<'a> { pub p: &'a [u64], pub i: usize }
impl<'a> Rd<'a> { pub fn w(&mut self) -> u64 { self.i += 1; *self.p.get(self.i - 1).unwrap_or(&0) } pub fn d(&mut self) -> Dg { std::array::from_fn(|_| self.w()) }
    pub fn n(&mut self, n: usize) -> Vec<u64> { (0..n).map(|_| self.w()).collect() } }
#[derive(Clone)] pub struct Tr { pub st: Dv, last: [Kv; 12], n: u64, x: u64, tag: u64, pub lvl: Kv }
impl Tr {
    /// tag T_TR: a proof's transcript, under the shape's identifier and the recursion level lv (< 16, checked by the caller). Otherwise a fold, and sid is (gen, id) << 32.
    pub fn new(key: Dv, tag: u64, sid: u64, lv: &Kv) -> Tr { Tr { st: key, last: Default::default(), n: 0, x: 0, tag: if tag == T_TR { proof_tweak(T_TR, 0, 0, 0) | sid } else { fold_tweak(tag, sid) }, lvl: lv.scale(1 << LEVEL_AT) } }
    pub fn next_tweak(&self) -> u64 { (self.tag | self.n + FIRST) ^ self.lvl.v() }
    fn step<'a>(&mut self, c: &mut Cx, n: usize, m: impl Fn(usize) -> In<'a>, o: &mut Vec<Kv>) { self.n += 1; self.x = 0; let t = c.ck(self.tag | self.n + FIRST - 1).xor(&self.lvl);
        let (iv, r) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&self.st[i]) } else { match m(i - 4) { In::New(x) => In::New(x), In::Wire(x) => In::Wire(x), _ => In::Zero } })); o.extend_from_slice(&iv[4..4 + n]); self.st = r; self.last = iv; }
    pub fn fresh(&mut self, c: &mut Cx, w: &[u64]) -> Vec<Kv> { let mut o = Vec::with_capacity(w.len()); for ch in w.chunks(8) { self.step(c, ch.len(), |i| ch.get(i).map_or(In::Zero, |v| In::New(*v)), &mut o); } o }
    pub fn wired(&mut self, c: &mut Cx, w: &[Kv]) { let mut o = vec![]; for ch in w.chunks(8) { self.step(c, 0, |i| ch.get(i).map_or(In::Zero, In::Wire), &mut o); } }
    pub fn elems(&mut self, c: &mut Cx, r: &mut Rd, n: usize) -> Vec<Fv> { self.fresh(c, &r.n(3 * n)).chunks(3).map(Fv::pack).collect() }
    /// n words, then a nonce in the last word of a block
    pub fn nonce(&mut self, c: &mut Cx, r: &mut Rd, n: usize) -> Vec<Kv> { let (w, cut) = (r.n(n), n - n % 8); let mut o = self.fresh(c, &w[..cut]); let x = r.w();
        self.step(c, n - cut, |i| if i == 7 { In::New(x) } else { w.get(cut + i).map_or(In::Zero, |v| In::New(*v)) }, &mut o); o }
    pub fn chal(&self) -> Fv { Fv::pack(&self.st) }
    /// another output block of the last call
    pub fn more(&mut self, c: &mut Cx) -> Dv { self.x += 1; assert!(self.x < 128); let t = c.ck(self.tag | self.x << STEP_AT | self.n + FIRST - 1).xor(&self.lvl); c.h(&t, &std::array::from_fn(|i| In::Wire(&self.last[i]))).1 }
}
pub const P_STAR: usize = 96; pub const P_SKIP: usize = 128;
pub struct PadPos(pub usize);
impl PadPos { pub fn next(&mut self) -> usize { self.0 = match self.0 { 127 => P_SKIP + 63, 255 => 63, p if p < 64 => p - 1, p => p + 1 }; self.0 } }
enum Op { Scale(Fv), Add(usize, Fv) }
pub fn star_row(sh: &Shape) -> usize { (J_IO >> sh.lo()) + 1 }
pub fn fixed_r(b: usize) -> u64 { static C: std::sync::OnceLock<[u64; 6]> = std::sync::OnceLock::new(); C.get_or_init(|| std::array::from_fn(|b| { let x = 1u64 << (1 << b); kmul(x, kinv(1 ^ x)) }))[b] }
pub fn fmt(sh: &Shape, l: usize) -> Fmt { Fmt { level: l as u64, w: if l == 0 { sh.rows + 3 * sh.zk as usize } else { 3 << sh.lv[l].k }, salt: false, ns: if l == 0 { sh.ns } else { 0 }, bin: sh.bin > 0, zero: 0, sid: sh.sid() } }
/// The two public matrix claims left by a verification.
pub struct Claims { pub alpha: [Fv; 2], pub z: Fv, pub s6: Fv, pub xw: Vec<Fv>, pub rl: Vec<Fv>, pub rb: Vec<Fv>, pub v1: [Kv; 3], pub coef: Vec<Fv>, pub xg: Vec<Fv>, pub rw: Vec<Fv>, pub v2: [Kv; 3], pub st: Dv, pub mv: [Pv; 2] }
pub fn vals(v: &[Fv]) -> Vec<F> { v.iter().map(|x| x.v).collect() }
pub fn dot(a: &[F], b: &[F]) -> F { let mut s = Wide::zero(); for (x, y) in a.iter().zip(b) { s.acc(x.wide(y)); } s.red() }
/// Marginals (high, low kb bits) of an eq table.
pub fn marg(t: &[F], kb: usize) -> (Vec<F>, Vec<F>) { let mut lo = vec![F::ZERO; 1 << kb]; (t.chunks(1 << kb).map(|c| { let mut s = F::ZERO; for (a, b) in lo.iter_mut().zip(c) { *a += *b; s += *b; } s }).collect(), lo) }
/// product with a matrix coefficient (mostly 1, y, y^2)
#[inline(always)] pub fn cmul(c: &F, a: &F) -> F { let [x, y, z] = a.0; match c.0 { [1, 0, 0] => *a, [0, 1, 0] => F([z, x ^ z, y]), [0, 0, 1] => F([y, y ^ z, x ^ z]), _ => *c * *a } }
#[inline(always)] pub fn cix(cw: usize, v: u32) -> usize { (v as usize >> 8) * cw + (v as usize & 255) - J_IO }
/// M v per slot: row r*2^kb + c of the repeated part is rep[r].0 * el[c] + rep[r].1
#[derive(Default)] pub struct Mv { el: Vec<F>, rep: Vec<Vec<(F, F)>>, top: Vec<Vec<F>> }
impl Mv {
    pub fn block(ej: &[F], eb: &[F]) -> Mv { Mv { el: vec![F::ONE], rep: vec![vec![]; 3], top: apply(|y| ej[y & 255] * eb[y >> 8], |a, b| *a + *b).into() } }
    /// slots 0..3 (bit 0 of which): the sum block; slots 3..6 (bit 1): the carry block of wide shapes
    pub fn blocks(ej: &[F], eb: &[F], which: usize) -> Mv { let mut m = if which & 1 == 1 { Mv::block(ej, eb) } else { Mv { el: vec![F::ONE], rep: vec![vec![]; 3], top: vec![vec![]; 3] } };
        if which & 2 == 2 { m.rep.resize(6, vec![]); m.top.extend(crate::wide::apply2(|y| ej[y & 255] * eb[y >> 8], |a, b| a + b).map(|v| (0..1 << 14).map(|r| v[(r & 255) << 6 | r >> 8]).collect())); } m }
    pub fn glue(c: &Circuit, ej: &[F], eb: &[F]) -> Mv { let cw = c.sh.words() - J_IO; let (eh, el) = marg(eb, c.kb); let tab = |e: &[F]| -> Vec<F> { e.iter().flat_map(|b| ej[J_IO..J_IO + cw].iter().map(move |j| *j * *b)).collect() };
        let (ct, cg) = (tab(&eh[..c.sh.cap() >> c.kb]), tab(&eb[..c.tb])); let loc = |v: u32| &ct[cix(cw, v >> 8 >> c.kb << 8 | v & 255)];
        let rep = c.rep.iter().map(|m| (0..m.ptr.len()).map(|n| { let mut s = (F::ZERO, F::ZERO); for e in m.row(n) { if e.0 as usize >> 8 < c.tb { s.1 += cmul(&e.1, &cg[cix(cw, e.0)]); } else { s.0 += cmul(&e.1, loc(e.0)); } } s }).collect()).collect();
        let top = c.top.iter().map(|m| (0..m.ptr.len()).map(|n| { let mut s = F::ZERO; for e in m.row(n) { s += if c.kb == 0 { cmul(&e.1, loc(e.0)) } else { cmul(&e.1, loc(e.0)) * el[e.0 as usize >> 8 & (el.len() - 1)] }; } s }).collect()).collect();
        Mv { el, rep, top } }
    pub fn dot(&self, coef: &[F], er: &[F]) -> F { let k = self.el.len(); let (rh, rl) = marg(er, k.trailing_zeros() as usize); let u = dot(&rl, &self.el);
        (0..self.top.len()).fold(F::ZERO, |s, i| { let (mut a, mut b) = (Wide::zero(), Wide::zero()); for (x, e) in self.rep[i].iter().zip(&rh) { a.acc(x.0.wide(e)); if !x.1.is_zero() { b.acc(x.1.wide(e)); } }
            s + coef[i] * (a.red() * u + b.red() + dot(&self.top[i], &er[self.rep[i].len() * k..])) }) }
    /// n += sum_slot coef * (M v)
    pub fn expand(&self, coef: &[F], n: &mut [F]) { let k = self.el.len(); let mut t = vec![(F::ZERO, F::ZERO); self.rep.iter().map(|r| r.len()).max().unwrap()];
        for i in 0..self.top.len() { for (a, x) in t.iter_mut().zip(&self.rep[i]) { a.0 += coef[i] * x.0; a.1 += coef[i] * x.1; } for (a, x) in n[self.rep[i].len() * k..].iter_mut().zip(&self.top[i]) { *a += coef[i] * *x; } }
        for (c, x) in n.chunks_mut(k).zip(&t) { for (a, e) in c.iter_mut().zip(&self.el) { *a += x.0 * *e + x.1; } } } }
/// Visit u^T M entry by entry for slot s: f(column, local, value); a local entry stands for columns shifted by c with factor rl[c].
pub fn left(c: &Circuit, s: usize, coef: F, er: &[F], rh: &[F], mut f: impl FnMut(u32, bool, F)) {
    for n in 0..c.rep[s].ptr.len() { let u = coef * rh[n]; for e in c.rep[s].row(n) { f(e.0, e.0 as usize >> 8 >= c.tb, cmul(&e.1, &u)); } }
    for n in 0..c.top[s].ptr.len() { let u = coef * er[c.base(s) + n]; for e in c.top[s].row(n) { f(e.0, false, cmul(&e.1, &u)); } } }
pub fn skip_rows(z: F, xw: &[F]) -> Vec<F> { let e = eq_table(xw, F::ONE); lagrange(z).iter().flat_map(|l| e.iter().map(|y| *y * *l).collect::<Vec<_>>()).collect() }
/// 1 / eq(fixed r_3..r_5, i): the dot lane's a and c columns are pre-divided by the zerocheck weight
pub fn dot_w(i: usize) -> u64 { static C: std::sync::OnceLock<[u64; 8]> = std::sync::OnceLock::new(); C.get_or_init(|| std::array::from_fn(dot_w0))[i] }
fn dot_w0(i: usize) -> u64 { kinv((0..3).fold(1, |s, b| kmul(s, fixed_r(3 + b) ^ (!i >> b & 1) as u64))) }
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
    for (b, x) in r.iter().enumerate().rev() { let need = (n + (1 << b) - 1) >> b; let mut u = Vec::with_capacity(2 * t.len());
        for e in &t { let p = if b + 1 == r.len() { x.clone() } else { c.mul(e, x) }; u.push(e.add(&p)); u.push(p); } u.truncate(need); t = u; } t }
/// one plain sumcheck round: message (h0, h2)
pub fn round(c: &mut Cx, tr: &mut Tr, rd: &mut Rd, t: &mut Fv) -> Fv { let m = tr.elems(c, rd, 2); let r = tr.chal();
    let u = c.mul_add(&r, &m[1], &t.add(&m[1])); *t = c.mul_add(&r, &u, &m[0]); r }
fn horner(c: &mut Cx, v: &[Fv], g: &Fv) -> Fv { let mut a = v.last().unwrap().clone(); for x in v[..v.len() - 1].iter().rev() { a = c.mul_add(&a, g, x); } a }

/// The hash calls of t openings, 16 at a time; open finds them in c.pre.
fn ahead(c: &mut Cx, rd: &Rd, f: Fmt, d: usize, t: usize, b: &[Kv], lvl: u64) { use std::arch::x86_64::*; let (nb, tr) = (f.blocks(), if f.bin { 0 } else { d / 3 }); let n = nb + d - tr; let mut rd = Rd { p: rd.p, i: rd.i };
    let mut pre = std::mem::take(&mut c.pre); pre.clear(); pre.resize(t.div_ceil(16) * 16 * n, Pre::default()); let mut pos = vec![0u8; pre.len()]; c.pi = 0;
    for j in 0..t { let (p, q) = (&mut pre[j * n..(j + 1) * n], &mut pos[j * n..]); let x = (0..d).fold((j as u64) << d, |s, i| s | (b[j * d + i].v() & 1) << i);
        for s in 0..nb { p[s].t = f.tw(T_LEAF, s as u64, x) ^ lvl; for i in if s > 0 { 4 } else { 0 }..12.min(f.total() - 8 * s) { p[s].x[i] = rd.w(); } }
        let mut put = |k: usize, t: u64, at: usize, n: usize| { p[k].t = t ^ lvl; q[k] = at as u8; for s in (0..3).filter(|s| *s != at).skip(n >> 2).take(n & 3) { p[k].x[4 * s..][..4].copy_from_slice(&rd.d()); } };
        for s in 0..tr { let ((hi, lo), y) = (digits((x >> (3 * s)) as usize), x >> (3 * s + 3)); put(nb + 2 * s, f.tw(T_NODE, (4 * s + hi) as u64, y), lo, 2 - (hi == 2) as usize); put(nb + 2 * s + 1, f.tw(T_NODE, 4 * s as u64 + 3, y), hi, 2); }
        for o in 3 * tr..d { put(nb + o - tr, f.tw(T_NODE, 4 * (o - 2 * tr) as u64, x >> (o + 1)), 1 + (x >> o & 1) as usize, 5); }
        for e in p { e.lf = LF; } }
    for g in (0..t).step_by(16) { for s in 0..n { unsafe { let p = pre.as_mut_ptr().add(g * n + s);
        let mut k: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512((*p.add(l * n)).x.as_ptr() as *const _)); let mut m: [V; 16] = std::array::from_fn(|l| _mm512_loadu_si512((*p.add(l * n)).x.as_ptr().add(4) as *const _)); transpose16(&mut k); transpose16(&mut m);
        let tw: [[u32; 16]; 2] = std::array::from_fn(|h| std::array::from_fn(|l| ((*p.add(l * n)).t >> (32 * h)) as u32)); let [a, e]: [V; 2] = std::mem::transmute(tw);
        let mut r = compress16(&std::array::from_fn(|i| k[i]), &m, a, e); transpose16(&mut r);
        for l in 0..16 { let o: Dg = std::mem::transmute(_mm512_castsi512_si256(r[l])); (*p.add(l * n)).o = o; if s + 1 < n { for i in 0..4 { (*p.add(l * n + 1)).x[4 * pos[(g + l) * n + s + 1] as usize + i] = o[i]; } } } } } }
    pre.truncate(t * n); c.pre = pre; }
pub fn open(c: &mut Cx, rd: &mut Rd, f: Fmt, d: usize, j: usize, b: &[Kv], lvl: &Kv) -> (Vec<Kv>, Dv) {
    let idx = |c: &Cx, base: u64, s: usize| { let mut t = c.ck(base | (j as u64) << (d - s)).xor(lvl); for i in s..d { t.acc_bit(&b[i], 1 << (i - s)); } t };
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
pub fn query_bits(c: &mut Cx, tr: &mut Tr, l: &Level) -> (Vec<Kv>, Fv) { let n = (l.g as usize + l.t * l.d + 63) / 64; let mut w = tr.st.to_vec(); while w.len() < n + 3 { w.extend(tr.more(c)); }
    let mut b = Vec::with_capacity(64 * n); for i in 0..n { let g = if i == 0 { l.g } else { 0 }; if on("grinding") { b.extend(c.bits(&w[i], g, 64)); } else { b.extend(c.bits(&w[i], 0, 64).split_off(g as usize)); } } (b, Fv::pack(&w[n..n + 3])) }

/// What the opening phase leaves for the final check.
#[derive(Default)] struct Opened { rp: Vec<Fv>, fin: Vec<Fv>, qs: Vec<(Vec<Vec<Fv>>, Vec<Fv>, usize)> }
fn opening(c: &mut Cx, sh: &Shape, tr: &mut Tr, rd: &mut Rd, t: &mut Fv, mut root: Vec<Kv>, mut comb: Vec<Fv>) -> Opened { let (nl, lvl, zero, mut o) = (sh.lv.len(), tr.lvl.clone(), Fv::default(), Opened::default());
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let mut vs = vec![]; let mut pts: Vec<Vec<Fv>> = vec![]; let mut nroot = vec![];
        let nw = if l + 1 < nl { nroot = tr.fresh(c, &rd.n(4)); let mut s = vec![tr.chal()]; for b in 1..m { let u = c.mul_add(&s[b - 1], &s[b - 1], &s[b - 1]); s.push(u); } pts.push(s); 3 } else { 3 * sh.nfin };
        let fv: Vec<Fv> = tr.nonce(c, rd, nw).chunks(3).map(Fv::pack).collect(); if l + 1 < nl { vs = fv; } else { o.fin = fv; }
        let (bits, g) = query_bits(c, tr, &lv); let f = fmt(sh, l); let mut roots = vec![]; if c.mode != Mode::Setup { ahead(c, rd, f, lv.d, lv.t, &bits, lvl.v()); }
        for j in 0..lv.t { let b = &bits[j * lv.d..(j + 1) * lv.d]; let (data, rt) = open(c, rd, f, lv.d, j, b, &lvl); roots.extend(rt);
            let nk = if l == 0 { sh.ns + sh.rows } else { 0 }; let dv: Vec<Fv> = data[..nk].iter().map(|k| k.f().clone()).chain(data[nk..].chunks(3).map(Fv::pack)).collect(); vs.push(c.dot(comb.iter().zip(&dv), &zero));
            let xv = b.iter().enumerate().fold((j as u64) << lv.d, |s, (i, e)| s | (e.v() & 1) << i);
            pts.push((0..m).map(|s| { if c.mode != Mode::Setup { return c.cf(F::k(omega_fast(xv >> s))); } let mut k = c.ck(omega((j as u64) << lv.d >> s)); for i in s..lv.d { k.acc_bit(&b[i], cantor()[i - s]); } k.f().clone() }).collect()); }
        let mut cur: Vec<Kv> = roots[..4].to_vec();
        for (i, ch) in roots[4..].chunks(8).enumerate() { cur.extend_from_slice(ch); let t = c.ck(f.tw(T_ROOT, 0, i as u64)).xor(&lvl); cur = c.h(&t, &std::array::from_fn(|i| cur.get(i).map_or(In::Zero, In::Wire))).1.to_vec(); }
        if on("roots") { for i in 0..4 { c.eqk(&cur[i], &root[i]); } } root = nroot;
        let g = powers(c, &g, vs.len()); *t = c.dot(vs.iter().zip(&g[1..]), t); o.qs.push((pts, g, o.rp.len()));
        for _ in 0..if l + 1 < nl { sh.lv[l + 1].k } else { m } { o.rp.push(round(c, tr, rd, t)); }
        if l + 1 < nl { let k = sh.lv[l + 1].k; comb = eq_tab(c, &o.rp[o.rp.len() - k..], 1 << k); } } o }
/// wt: the front end's weight at the opening point.
fn closing(c: &mut Cx, o: &Opened, mut wt: Fv, t: &Fv) { let (rp, qs) = (&o.rp, &o.qs);
    let kap: Vec<Fv> = rp.iter().zip(batch_inv(&vals(rp))).map(|(x, i)| { let n = c.not(x); c.div_by(&n, x, n.v * i) }).collect();
    let mut acc = Fv::default(); // sum over levels of (prod of r from the level's offset) * gamma * horner
    for (l, (pts, g, off)) in qs.iter().enumerate() { let e: Vec<Fv> = pts.iter().map(|s| { let f: Vec<Fv> = s.iter().zip(&kap[*off..]).map(|(a, b)| a.add(b)).collect(); prod(c, &f) }).collect();
        acc = c.dot(e.iter().zip(&g[1..]), &acc);
        for b in *off..qs.get(l + 1).map_or(rp.len(), |q| q.2) { acc = c.mul(&acc, &rp[b]); } }
    wt.acc(&acc); let fe = mle(c, &o.fin, &rp[qs[qs.len() - 1].2..]); c.equation("last", 1, &fe, &wt, t); }
pub fn verify_in(c: &mut Cx, ci: &Circuit, key: Dv, x: &[Kv; 7], proof: &[u64]) -> Claims {
    let sh = &ci.sh; sh.check(); c.ok &= x[5].v() < 16; let (nb, ng, ln, k0, lo, zk) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk);
    let rd = &mut Rd { p: proof, i: 0 }; let tr = &mut Tr::new(key, T_TR, sh.sid(), &x[5]); assert!(sh.lv.iter().all(|l| l.t << l.d < 1 << 28)); let mut pp = PadPos(P_STAR); let mut ops = vec![];
    let mut xs = vec![c.ck(1)]; xs.extend_from_slice(x); tr.wired(c, &xs);
    let f0 = fmt(sh, 0); let mut root = tr.fresh(c, &rd.n(4 + sh.nkey())); let ha = root.split_off(4);
    let fr = sh.wide().then(|| crate::wide::front(c, sh, tr, rd));
    let (mut t, ap, mu, xz, z, s6) = if let Some(f) = &fr { (f.t.clone(), f.ap.clone(), f.mu.clone(), f.xz.clone(), Fv::default(), Fv::default()) } else {
    let mut r: Vec<Fv> = (0..6).map(|b| c.cf(F::k(fixed_r(b)))).collect(); let mut p = tr.chal();
    for _ in 0..ng { r.push(p.clone()); p = c.mul(&p, &p); }
    let mu = powers(c, &p, ln + 1);
    let rc = tr.elems(c, rd, 63); let z = tr.chal(); let mut zp = vec![z.clone()]; for i in 0..6 { let t = c.mul(&zp[i], &zp[i]); zp.push(t); }
    let s6 = zp[6].add(&zp[4]).add(&zp[2]).add(&zp[0]); c.div(&mu[0], &s6); let t = horner(c, &rc, &z); let mut t = c.mul(&t, &s6);
    let mut xz = vec![];
    for rb in &r { let m = tr.elems(c, rd, 2); let x = tr.chal(); let w1 = rb.add(&x); let w2 = c.mul_add(&x, &x, rb);
        t = c.dot([(&w1, &m[0]), (&w2, &m[1])], &t); xz.push(x);
        if zk { ops.push(Op::Add(pp.next(), w1)); ops.push(Op::Add(pp.next(), w2)); } }
    let mut l1 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l1 = tr.chal(); let u = c.mul_add(&l1, &m[1], &m[0]); t = c.mul_add(&l1, &u, &t);
        ops.push(Op::Add(pp.next(), l1.clone())); ops.push(Op::Add(pp.next(), c.mul(&l1, &l1))); }
    let ev = tr.elems(c, rd, 4 + 2 * ln); let ap = powers(c, &tr.chal(), 5 + 3 * ln);
    for q in 0..ln + 2 { let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
        let u = if q == 0 { ev[1].add(&ap[ca]) } else { c.mul_add(&mu[q], &ev[2 * q + 1], &ap[ca]) }; t = c.dot([(&ev[2 * q], &u), (&ev[2 * q + 1], &ap[cb])], &t);
        if zk { for i in [ca, cb] { ops.push(Op::Add(pp.next(), c.mul(&l1, &ap[i]))); } } }
    (t, ap, mu, xz, z, s6) };
    let xp = fold(c, &xs.iter().map(|k| k.f().clone()).collect::<Vec<_>>(), &xz[..3]); t = c.mul_add(&xp, &ap[5 + 3 * ln], &t);
    let coef = slot_coef(c, ln, &ap, &mu, &xz[3..6]); let tab = |r: &[Fv]| eq_table(&vals(r), F::ONE);
    macro_rules! padded { () => {{ let r = round(c, tr, rd, &mut t);
        if zk { ops.push(Op::Scale(r.clone())); ops.push(Op::Add(pp.next(), c.cf(F::ONE))); ops.push(Op::Add(pp.next(), c.mul_add(&r, &r, &r))); } r }} }
    let mut rl: Vec<Fv> = (0..14).map(|_| padded!()).collect(); let sc = prod(c, &rl); let rb = rl.split_off(8);
    let mv1 = if let Some(f) = &fr { Pv::at(&vals(&f.gp), &vals(&rl), &vals(&rb)) } else { Pv::new(tab(&xz[..8]), lagrange(z.v), &vals(&rl), &vals(&rb)) }.block(fr.is_some() as usize, [ap[1].v, ap[2].v, F::ONE]);
    let v1 = mv1.val().0.map(|w| c.word(w)); let (v1f, mut l2, mut wst) = (Fv::pack(&v1), Fv::default(), Fv::default());
    if zk { let m = tr.elems(c, rd, 1); l2 = tr.chal(); wst = c.mul(&v1f, &l2); t = c.mul_add(&wst, &m[0], &t); ops.push(Op::Add(pp.next(), wst.clone())); }
    let s = tr.elems(c, rd, 64); let sg = [tr.chal(), Fv::pack(&tr.more(c))];
    let e = mle(c, &s, &rb); t = c.mul_add(&v1f, &e, &t);
    let mut a = Fv::default();
    let ys = moore_mul(&vals(&s));
    for j in (0..64).rev() { let mut y = Fv::default(); if c.mode != Mode::Setup { y.v = ys[j]; } else { for i in 0..64 { y.acc(&s[i].scalek(moore()[j][i])); } } a = c.dot([(&sg[j / 32], &y), (&a, &a)], &Fv::default()); }
    t.acc(&a);
    let rr: Vec<Fv> = (0..k0).map(|_| padded!()).collect();
    let mut comb = eq_tab(c, &rr, sh.rows); let mut l3 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l3 = tr.chal(); let u = c.mul_add(&l3, &m[1], &t); t = c.mul_add(&l3, &u, &m[0]); comb.extend([l3.clone(), l3.scale(F::Y), l3.scale(F::Y2)]); }
    let us: Vec<Fv> = (0..f0.ns).map(|k| c.dot(comb.iter().zip(ha[k..].iter().map(|x| x.f())), &Fv::default())).collect();
    if zk { comb.truncate(sh.rows + 1); } let star = comb[star_row(sh)].clone(); let comb = [us, comb].concat();
    let op = opening(c, sh, tr, rd, &mut t, root, comb); let rp = &op.rp;
    c.ok &= rd.i == proof.len(); c.n.read = c.n.read.wrapping_add(rd.i); assert!(!zk || pp.0 >= sh.lv[0].t);
    // final weight
    let rw: Vec<Fv> = rp[..lo].iter().chain(&rr).chain(&rp[lo..]).cloned().collect();
    let mv2 = Pv::at(&vals(&xz[6..]), &vals(&rw[..8]), &vals(&rw[8..])).glue(0, ci, &vals(&coef)); let v = mv2.val(); let v2: [Kv; 3] = std::array::from_fn(|i| c.word(v.0[i]));
    let u = eq_pt(c, &xz[..3], &rw[..3]); let w = eq_at(c, &rw[3..], sh.one() as usize >> 3); let u = c.mul(&u, &w); let u = c.mul_add(&u, &ap[5 + 3 * ln], &Fv::pack(&v2));
    let mut wt = c.mul(&u, &sc);
    let mut cv: Vec<Fv> = rl[..8].iter().chain(&xz[8..]).cloned().collect(); let nv = 8 + nb; let (n1, n2) = (8 + k0 - 3, 8 + k0);
    let (mut zh, mut ih) = (Fv::default(), Fv::default());
    if zk { let k = eq_at(c, &cv[n2..], 0); cv.push(k); cv.push(l2); zh = eq_at(c, &rw[n2..], 0); let u = eq_at(c, &rw[n1..n2], 2); ih = c.mul(&u, &zh); }
    cv.push(sg[1].clone()); cv.push(sg[0].clone()); let rw1: Vec<Fv> = rw.iter().map(|x| c.not(x)).collect();
    if let Some(f) = &fr { wt.acc(&crate::wide::ring(c, f, &rl[..8], &sg, &rw)); }
    for j in 0..if fr.is_some() { 0 } else { 64 } { if j == 32 { cv.pop(); } if j > 0 { for x in cv.iter_mut() { *x = c.mul(x, x); } }
        let f: Vec<Fv> = (0..nv).map(|b| cv[b].add(&rw1[b])).collect(); let mut u;
        if zk { u = prod(c, &f[n2..]); u = c.mul_add(&cv[nv], &zh, &u); for b in n1..n2 { u = c.mul(&u, &f[b]); } u = c.mul_add(&cv[nv + 1], &ih, &u); for b in 0..n1 { u = c.mul(&u, &f[b]); } }
        else { u = prod(c, &f); }
        wt = c.mul_add(&u, cv.last().unwrap(), &wt); }
    if zk { let et = eq_tab(c, &rp[..8], 256); let u = c.mul(&wst, &star); let u = c.mul(&u, &et[P_STAR]); wt = c.mul_add(&u, &zh, &wt);
        let mut b = Fv::default();
        let u = horner(c, &et[P_SKIP..P_SKIP + 63], &z); let mut q = vec![(u, s6.clone())];
        for o in &ops { match o { Op::Add(p, w) => q.push((w.clone(), et[*p].clone())), Op::Scale(r) => { let u = c.dot(q.iter().map(|x| (&x.0, &x.1)), &b); q = vec![(u, r.clone())]; } } }
        b = c.dot(q.iter().map(|x| (&x.0, &x.1)), &b);
        let u = c.mul(&b, &zh); wt = c.mul_add(&wt, &l3, &u); }
    closing(c, &op, wt, &t);
    Claims { alpha: [ap[1].clone(), ap[2].clone()], z, s6, xw: fr.map_or(xz[..8].to_vec(), |f| f.gp), rl, rb, v1, coef, xg: xz[6..].to_vec(), rw, v2, st: tr.st.clone(), mv: [mv1, mv2] }
}
pub fn verify(ci: &Circuit, x: &[u64; 8], proof: &[u64]) -> (bool, Count) { let mut c = Cx::native(); let key = c.cd(&ci.vk);
    let xs = std::array::from_fn(|i| c.ck(x[i + 1])); verify_in(&mut c, ci, key, &xs, proof); (c.ok && x[0] == 1, c.n) }
