//! The verifier, written once over Cx: run directly, or as a circuit inside a merge (merge.rs), which accumulates the two matrix claims that it returns.
use prover::block::*; use prover::circuit::*; use prover::field::*; use prover::hash::*; use crate::pcs::*;
pub struct Rd<'a> { pub p: &'a [u64], pub i: usize }
impl<'a> Rd<'a> { pub fn w(&mut self) -> u64 { self.i += 1; *self.p.get(self.i - 1).unwrap_or(&0) } pub fn d(&mut self) -> Dg { std::array::from_fn(|_| self.w()) }
    pub fn n(&mut self, n: usize) -> Vec<u64> { (0..n).map(|_| self.w()).collect() } }
pub struct Tr { pub st: Dv, last: Vec<Kv>, n: u64, x: u64, tag: u64, lv28: Kv }
impl Tr {
    pub fn new(key: Dv, tag: u64, sid: u64) -> Tr { let tag = own_tweak(tag, 0, 0, sid); Tr { st: key, last: vec![], n: 0, x: 0, tag, lv28: Kv::default() } }
    /// Oracle of recursion level lv (< 16, checked by the caller).
    pub fn at(mut self, lv: &Kv) -> Tr { self.lv28 = lv.scale(1 << 28); self }
    pub fn next_tweak(&self) -> u64 { (self.tag | self.n + 1) ^ self.lv28.v() }
    pub fn step(&mut self, c: &mut Cx, m: Vec<In>) -> Vec<Kv> { let n = m.len(); let mut it = m.into_iter(); self.n += 1; self.x = 0; let t = c.ck(self.tag | self.n).xor(&self.lv28);
        let (iv, o) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&self.st[i]) } else { it.next().unwrap_or(In::Zero) }));
        self.st = o; self.last = iv.to_vec(); iv[4..4 + n].to_vec() }
    pub fn fresh(&mut self, c: &mut Cx, w: &[u64]) -> Vec<Kv> { w.chunks(8).flat_map(|ch| self.step(c, ch.iter().map(|&v| In::New(v)).collect())).collect() }
    pub fn wired(&mut self, c: &mut Cx, w: &[Kv]) { for ch in w.chunks(8) { self.step(c, ch.iter().map(In::Wire).collect()); } }
    pub fn elems(&mut self, c: &mut Cx, r: &mut Rd, n: usize) -> Vec<Fv> { self.fresh(c, &r.n(3 * n)).chunks(3).map(Fv::pack).collect() }
    pub fn chal(&self) -> Fv { Fv::pack(&self.st) }
    /// another output block of the last call
    pub fn more(&mut self, c: &mut Cx) -> Dv { self.x += 1; let t = c.ck(self.tag | self.x << 40 | self.n).xor(&self.lv28); c.h(&t, &std::array::from_fn(|i| In::Wire(&self.last[i]))).1 }
}
pub const P_STAR: usize = 96; pub const P_SKIP: usize = 128;
pub struct PadPos(pub usize);
impl PadPos { pub fn next(&mut self) -> usize { self.0 += 1; if self.0 == P_SKIP { self.0 = P_SKIP + 63; } assert!(self.0 < 256); self.0 } }
enum Op { Scale(Fv), Add(usize, Fv) }
pub fn star_row(sh: &Shape) -> usize { (J_IO >> sh.lo()) + 1 }
pub fn fixed_r(b: usize) -> u64 { let x = 1u64 << (1 << b); kmul(x, kinv(1 ^ x)) }
pub fn fmt(sh: &Shape, l: usize) -> Fmt { if l == 0 { Fmt { level: 0, w: sh.rows + 3 * sh.zk as usize, salt: sh.zk && sh.ns == 0, ns: sh.ns, bin: sh.bin > 0, zero: 4 * (sh.bin / 2), sid: shape_id(sh) } } else { Fmt { level: l as u64, w: 3 << sh.lv[l].k, salt: false, ns: 0, bin: sh.bin > 0, zero: 4 * (sh.bin / 2), sid: shape_id(sh) } } }
/// level-0 segment formats: B first, A chained on B's digest
pub fn seg(sh: &Shape, half: usize) -> Fmt { let mut f = fmt(sh, 0); if half == 0 { f.zero = 4 } else { f.level = 14; f.ns = 0 } f }
pub fn key2(ci: &[Circuit; 2]) -> Dg { h3(own_tweak(5, 1, 0, 0), &[0; 4], &ci[0].vk, &ci[1].vk) }
pub fn vals(v: &[Fv]) -> Vec<F> { v.iter().map(|x| x.v).collect() }
pub fn dot(a: &[F], b: &[F]) -> F { let mut s = Wide::zero(); for (x, y) in a.iter().zip(b) { s.acc(x.wide(y)); } s.red() }
/// product with a matrix coefficient (mostly 1, y, y^2)
#[inline(always)] pub fn cmul(c: &F, a: &F) -> F { let [x, y, z] = a.0; match c.0 { [1, 0, 0] => *a, [0, 1, 0] => F([z, x ^ z, y]), [0, 0, 1] => F([y, y ^ z, x ^ z]), _ => *c * *a } }
#[inline(always)] pub fn cix(cw: usize, v: u32) -> usize { (v as usize >> 8) * cw + (v as usize & 255) - J_IO }
pub use prover::verify::Mv;
/// The two matrix claims left by a verification. v1 is on the block matrices. v2 is on both halves' matrices: half h has the slot weights w[h] * hb[h] * coef, but w[h] * port at S_PORT.
pub struct Claims { pub alpha: [Fv; 2], pub z: Fv, pub s6: Fv, pub xw: Vec<Fv>, pub rl: Vec<Fv>, pub v1: [Kv; 3], pub coef: Vec<Fv>, pub port: Fv, pub hb: [Fv; 2], pub w: [Fv; 2], pub xg: Vec<Fv>, pub rw: Vec<Fv>, pub v2: [Kv; 3], pub st: Dv, pub mv: [Mv; 3], pub gap: F }
/// For a test: what a cheating merge adds to v2. gap is what the last check misses by.
pub static SHIFT: std::sync::Mutex<F> = std::sync::Mutex::new(F::ZERO);
/// Visit u^T M entry by entry: f(column, local, value); a local entry stands for columns shifted by c with factor rl[c].
pub fn left(c: &Circuit, s: usize, coef: F, er: &[F], rh: &[F], mut f: impl FnMut(u32, bool, F)) {
    for n in 0..c.rep[s].ptr.len() { let u = coef * rh[n]; for e in c.rep[s].row(n) { f(e.0, e.0 as usize >> 8 >= c.tb, cmul(&e.1, &u)); } }
    for n in 0..c.top[s].ptr.len() { let u = coef * er[c.base(s) + n]; for e in c.top[s].row(n) { f(e.0, false, cmul(&e.1, &u)); } } }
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

fn open(c: &mut Cx, rd: &mut Rd, f: Fmt, d: usize, j: usize, b: &[Kv], lv28: &Kv, init: Option<Dv>, ha: &[Kv]) -> (Vec<Kv>, Dv) {
    let idx = |c: &Cx, base: u64, s: usize| { let mut t = c.ck(base | (j as u64) << (d - s)).xor(lv28); for i in s..d { t.acc_bit(&b[i], 1 << (i - s)); } t };
    let mut data = vec![]; let ch = init.is_some(); let mut cur: Dv = init.unwrap_or_default(); let t0 = idx(c, 0, 0); let e = if ch { &ha[f.w..] } else { ha }; let key: Vec<u64> = if ch { (0..4).map(|q| (0..8).fold(cur[q].v() ^ e[11 + q].v(), |u, k| u ^ kmul(e[q + k].v(), *rd.p.get(rd.i + k).unwrap_or(&0)))).collect() } else { vec![] };
    for s in 0..f.blocks() { let inp = std::array::from_fn(|i| if i < 4 && s > 0 { In::Wire(&cur[i]) } else if i < 4 && ch { In::New(key[i]) } else if 8 * s + i < f.total() && 8 * s + i >= f.zero { In::New(rd.w()) } else { In::Zero });
        let (iv, o) = c.h(&t0.xor(&c.ck(f.tw(T_LEAF, s as u64, 0))), &inp);
        if s == 0 && ch { let pk: Vec<Fv> = (0..8).map(|k| Fv::pack(&e[k..])).collect(); let u = c.dot(pk.iter().zip(iv[4..].iter().map(|x| x.f())), &Fv::pack(&cur).add(&Fv::pack(&e[11..]))); c.eq(&u, &Fv::pack(&iv));
            let u = c.dot(e[3..11].iter().map(|x| x.f()).zip(iv[4..].iter().map(|x| x.f())), &cur[3].f().add(e[14].f())); c.eq(&u, iv[3].f()); }
        data.extend_from_slice(&iv[if s == 0 { f.zero + 4 * f.salt as usize } else { 4 }..]); cur = o; }
    data.truncate(f.w + f.ns); if f.level == 14 { return (data, cur); }
    let mut o = 0; let mut s = 0;
    while d - o >= 3 && !f.bin { let p = c.mulk(&b[o + 2], &b[o + 1]); let e2 = b[o + 2].xor(&p); let q = c.mulk(&b[o], &e2); let e1 = b[o].xor(&q); let f1 = b[o + 1].xor(&p).xor(&q); o += 3;
        let t = idx(c, f.tw(T_NODE, 4 * s, 0), o); let mut tl = t.clone(); tl.acc_bit(&f1, 1 << 40); tl.acc_bit(&p, 2 << 40);
        let s0 = rd.d(); let s1 = if p.v() == 1 { [0; 4] } else { rd.d() }; let (iv, u) = c.node_iv(&tl, &cur, &e1, &e2, [&s0, &s1]); cur = u; c.enforce(p.f(), &Fv::pack(&iv[8..]), &Fv::default()); c.enforce(p.f(), iv[11].f(), &Fv::default());
        let (s0, s1) = (rd.d(), rd.d()); cur = c.node(&t.xor(&c.ck(3 << 40)), &cur, &f1, &p, [&s0, &s1]); s += 1; }
    while o < d { o += 1; let t = idx(c, f.tw(T_NODE, 4 * s, 0), o); let s0 = rd.d(); cur = c.node2(&t, &cur, &b[o - 1], &s0); s += 1; }
    (data, cur)
}
/// Query bits and the batching challenge after a nonce was absorbed.
pub fn query_bits(c: &mut Cx, tr: &mut Tr, l: &Level) -> (Vec<Kv>, Fv) { let mut w = tr.st.to_vec(); let n = (l.g as usize + l.t * l.d + 63) / 64;
    while w.len() < n + 3 { w.extend(tr.more(c)); }
    let mut b = vec![]; for i in 0..n { b.extend(c.bits(&w[i], if i == 0 { l.g } else { 0 }, 64)); } (b, Fv::pack(&w[n..n + 3])) }

pub fn verify_in(c: &mut Cx, ci: &[Circuit; 2], key: Dv, x: &[Kv; 7], proof: &[u64]) -> Claims {
    let sh = &ci[0].sh; assert!(*sh == ci[1].sh && sh.zk && sh.ns == 8 && sh.bin == 0 && ci[0].top[S_PORT].ptr.len() == ci[1].top[S_PORT].ptr.len()); sh.check(); c.ok &= x[5].v() < 16; let (nb, ng, ln, k0, lo, zk) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk);
    let rd = &mut Rd { p: proof, i: 0 }; let tr = &mut Tr::new(key, T_TR, shape_id(sh)).at(&x[5]); let lv28 = tr.lv28.clone(); assert!(sh.lv.iter().all(|l| l.t << l.d < 1 << 28)); let mut pp = PadPos(P_STAR); let mut ops = vec![];
    let mut xs = vec![c.ck(1)]; xs.extend_from_slice(x); tr.wired(c, &xs);
    let f0 = fmt(sh, 0); let mut root = tr.fresh(c, &rd.n(4 + f0.w + 15)); let ha = root.split_off(4);
    let mut r: Vec<Fv> = (0..6).map(|b| c.cf(F::k(fixed_r(b)))).collect(); let mut p = tr.chal();
    for _ in 0..ng { r.push(p.clone()); p = c.mul(&p, &p); }
    let rt = p.clone(); p = c.mul(&p, &p); let mu = powers(c, &p, ln + 1);
    let rc = tr.elems(c, rd, 63); let z = tr.chal(); let mut zp = vec![z.clone()]; for i in 0..6 { let t = c.mul(&zp[i], &zp[i]); zp.push(t); }
    let s6 = zp[6].add(&zp[4]).add(&zp[2]).add(&zp[0]); c.div(&mu[0], &s6); let t = horner(c, &rc, &z); let mut t = c.mul(&t, &s6);
    let mut xz = vec![];
    for rb in &r { let m = tr.elems(c, rd, 2); let x = tr.chal(); let w1 = rb.add(&x); let w2 = c.mul_add(&x, &x, rb);
        t = c.dot([(&w1, &m[0]), (&w2, &m[1])], &t); xz.push(x);
        if zk { ops.push(Op::Add(pp.next(), w1)); ops.push(Op::Add(pp.next(), w2)); } }
    let m = tr.elems(c, rd, 5); let l1 = tr.chal(); let ne = 4 + 2 * ln;
    let ev = tr.elems(c, rd, 2 * ne); let ap = powers(c, &tr.chal(), 6 + 3 * ln); let xt = Fv::pack(&tr.more(c)); let hb = [c.not(&xt), xt.clone()];
    let w = rt.add(&xt); t = c.mul_add(&w, &m[0], &t); ops.push(Op::Add(pp.next(), w)); let mut hl = vec![];
    for h in 0..2 { let a = c.mul(&hb[h], &l1); let b = c.mul(&a, &l1); t = c.dot([(&a, &m[1 + 2 * h]), (&b, &m[2 + 2 * h])], &t); ops.push(Op::Add(pp.next(), a.clone())); ops.push(Op::Add(pp.next(), b)); hl.push(a); }
    for h in 0..2 { let ev = &ev[h * ne..]; let mut s = Fv::default();
        for q in 0..ln + 2 { let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
            let u = if q == 0 { ev[1].add(&ap[ca]) } else { c.mul_add(&mu[q], &ev[2 * q + 1], &ap[ca]) }; s = c.dot([(&ev[2 * q], &u), (&ev[2 * q + 1], &ap[cb])], &s);
            for i in [ca, cb] { ops.push(Op::Add(pp.next(), c.mul(&hl[h], &ap[i]))); } }
        t = c.mul_add(&hb[h], &s, &t); }
    // only A's half carries the statement digest, words 1 to 4
    let part = |c: &mut Cx, d: bool| { let v: Vec<Fv> = xs.iter().enumerate().map(|(i, k)| if (1..5).contains(&i) == d { k.f().clone() } else { Fv::default() }).collect(); fold(c, &v, &xz[..3]) };
    let (xd, xc) = (part(c, true), part(c, false)); let xp = c.mul_add(&xd, &hb[0], &xc); t = c.mul_add(&xp, &ap[5 + 3 * ln], &t);
    let coef = slot_coef(c, ln, &ap, &mu, &xz[3..6]); let tab = |r: &[Fv]| eq_table(&vals(r), F::ONE);
    macro_rules! padded { () => {{ let r = round(c, tr, rd, &mut t);
        if zk { ops.push(Op::Scale(r.clone())); ops.push(Op::Add(pp.next(), c.cf(F::ONE))); ops.push(Op::Add(pp.next(), c.mul_add(&r, &r, &r))); } r }} }
    let rl: Vec<Fv> = (0..14).map(|_| padded!()).collect();
    let mv1 = Mv::block(&tab(&rl[..8]), &tab(&rl[8..])); let v = mv1.dot(&[ap[1].v, ap[2].v, F::ONE], &prover::verify::skip_rows(z.v, &vals(&xz[..8]))); let v1: [Kv; 3] = std::array::from_fn(|i| c.word(v.0[i])); let v1f = Fv::pack(&v1);
    let (mut l2, mut wst) = (Fv::default(), Fv::default());
    if zk { let m = tr.elems(c, rd, 1); l2 = tr.chal(); wst = c.mul(&v1f, &l2); t = c.mul_add(&wst, &m[0], &t); ops.push(Op::Add(pp.next(), wst.clone())); }
    let s = tr.elems(c, rd, 64); let sg = [tr.chal(), Fv::pack(&tr.more(c))];
    let e = mle(c, &s, &rl[8..]); t = c.mul_add(&v1f, &e, &t);
    let mut a = Fv::default();
    for j in (0..64).rev() { let mut y = Fv::default(); for i in 0..64 { y.acc(&s[i].scalek(moore()[j][i])); } a = c.dot([(&sg[j / 32], &y), (&a, &a)], &Fv::default()); }
    t.acc(&a);
    let rr: Vec<Fv> = (0..k0).map(|_| padded!()).collect(); let rb = padded!();
    let c5 = eq_tab(c, &rr, sh.rows); let star = c5[star_row(sh)].clone(); let cb: Vec<Fv> = c5.iter().map(|e| c.mul(e, &rb)).collect(); let mut cs = [c5.iter().zip(&cb).map(|(a, b)| a.add(b)).collect(), cb]; let mut l3 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l3 = tr.chal(); let u = c.mul_add(&l3, &m[1], &t); t = c.mul_add(&l3, &u, &m[0]); }
    let mut comb = vec![]; for h in [1, 0] { let v = &mut cs[h]; v.extend([l3.clone(), l3.scale(F::Y), l3.scale(F::Y2)]);
        for k in 0..sh.ns * (1 - h) { comb.push(c.dot(v.iter().zip(ha[k..].iter().map(|x| x.f())), &Fv::default())); } comb.extend_from_slice(&v[..sh.rows + 1]); }
    let nl = sh.lv.len(); let mut rp: Vec<Fv> = vec![]; let mut fin = vec![]; let mut qs = vec![];
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let mut vs = vec![]; let mut pts: Vec<Vec<Fv>> = vec![]; let mut nroot = vec![];
        let nw = if l + 1 < nl { nroot = tr.fresh(c, &rd.n(4)); let mut s = vec![tr.chal()]; for b in 1..m { let u = c.mul_add(&s[b - 1], &s[b - 1], &s[b - 1]); s.push(u); } pts.push(s); 3 } else { 3 * sh.nfin };
        let w = rd.n(nw); let cut = nw - nw % 8;
        let mut wv = tr.fresh(c, &w[..cut]); let nonce = rd.w();
        wv.extend(tr.step(c, (0..8).map(|i| if i == 7 { In::New(nonce) } else if cut + i < nw { In::New(w[cut + i]) } else { In::Zero }).collect()));
        let fv: Vec<Fv> = wv[..nw].chunks(3).map(Fv::pack).collect(); if l + 1 < nl { vs = fv; } else { fin = fv; }
        let (bits, g) = query_bits(c, tr, &lv); let f = fmt(sh, l); let mut roots = vec![];
        for j in 0..lv.t { let b = &bits[j * lv.d..(j + 1) * lv.d]; let mut dv = vec![]; let mut cur = None;
            for f in if l == 0 { vec![seg(sh, 1), seg(sh, 0)] } else { vec![f] } { let nk = if l == 0 { f.ns + sh.rows } else { 0 }; let (data, o) = open(c, rd, f, lv.d, j, b, &lv28, cur, &ha); cur = Some(o); dv.extend(data[..nk].iter().map(|k| k.f().clone()).chain(data[nk..].chunks(3).map(Fv::pack))); } roots.extend(cur.unwrap());
            vs.push(c.dot(comb.iter().zip(&dv), &Fv::default()));
            pts.push((0..m).map(|s| { let mut k = c.ck(omega((j as u64) << lv.d >> s)); for i in s..lv.d { k.acc_bit(&b[i], cantor()[i - s]); } k.f().clone() }).collect()); }
        let mut cur: Vec<Kv> = roots[..4].to_vec();
        for (i, ch) in roots[4..].chunks(8).enumerate() { cur.extend_from_slice(ch); let t = c.ck(f.tw(T_ROOT, 0, i as u64)).xor(&lv28); cur = c.h(&t, &std::array::from_fn(|i| cur.get(i).map_or(In::Zero, In::Wire))).1.to_vec(); }
        for i in 0..4 { c.eqk(&cur[i], &root[i]); } root = nroot;
        let g = powers(c, &g, vs.len()); t = c.dot(vs.iter().zip(&g[1..]), &t); qs.push((pts, g, rp.len()));
        for _ in 0..if l + 1 < nl { sh.lv[l + 1].k } else { m } { rp.push(round(c, tr, rd, &mut t)); }
        if l + 1 < nl { let k = sh.lv[l + 1].k; comb = eq_tab(c, &rp[rp.len() - k..], 1 << k); } }
    c.ok &= rd.i == proof.len();
    // final weight
    let rw: Vec<Fv> = rp[..lo].iter().chain(&rr).chain(&rp[lo..]).cloned().collect();
    let [m0, m1] = [0, 1].map(|h| Mv::glue(&ci[h], &tab(&rw[..8]), &tab(&rw[8..])));
    let v = (0..2).fold(F::ZERO, |s, h| { let mut k: Vec<F> = coef.iter().map(|e| e.v * hb[h].v).collect(); k[S_PORT] = ap[6 + 3 * ln].v; s + [F::ONE + rb.v, rb.v][h] * [&m0, &m1][h].dot(&k, &tab(&xz[6..])) }) + *SHIFT.lock().unwrap(); let v2: [Kv; 3] = std::array::from_fn(|i| c.word(v.0[i]));
    let u = eq_pt(c, &xz[..3], &rw[..3]); let w = eq_at(c, &rw[3..], sh.one() as usize >> 3); let u = c.mul(&u, &w); let rb1 = c.not(&rb); let u = c.mul(&u, &rb1.add(&xt)); let u = c.mul_add(&u, &ap[5 + 3 * ln], &Fv::pack(&v2));
    let sc = prod(c, &rl); let mut wt = c.mul(&u, &sc);
    let mut cv: Vec<Fv> = rl[..8].iter().chain(&xz[8..]).cloned().collect(); let nv = 8 + nb; let (n1, n2) = (8 + k0 - 3, 8 + k0);
    let (mut zh, mut ih) = (Fv::default(), Fv::default());
    if zk { let k = eq_at(c, &cv[n2..], 0); cv.push(k); cv.push(l2); zh = eq_at(c, &rw[n2..], 0); let u = eq_at(c, &rw[n1..n2], 2); ih = c.mul(&u, &zh); }
    cv.push(xt.clone()); cv.push(sg[1].clone()); cv.push(sg[0].clone()); let rw1: Vec<Fv> = rw.iter().map(|x| c.not(x)).collect();
    for j in 0..64 { if j == 32 { cv.pop(); } if j > 0 { for x in cv.iter_mut() { *x = c.mul(x, x); } }
        let f: Vec<Fv> = (0..nv).map(|b| cv[b].add(&rw1[b])).collect(); let mut u;
        if zk { u = prod(c, &f[n2..]); u = c.mul_add(&cv[nv], &zh, &u); for b in n1..n2 { u = c.mul(&u, &f[b]); } u = c.mul_add(&cv[nv + 1], &ih, &u); for b in 0..n1 { u = c.mul(&u, &f[b]); } }
        else { u = prod(c, &f); }
        u = c.mul(&u, &cv[nv + 2].add(&rb1)); wt = c.mul_add(&u, cv.last().unwrap(), &wt); }
    if zk { let et = eq_tab(c, &rp[..8], 256); let u = c.mul(&wst, &star); let u = c.mul(&u, &et[P_STAR]); wt = c.mul_add(&u, &zh, &wt);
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
    let fe = mle(c, &fin, &rp[qs[nl - 1].2..]); c.enforce(&fe, &wt, &t);
    Claims { alpha: [ap[1].clone(), ap[2].clone()], z, s6, xw: xz[..8].to_vec(), rl, v1, coef, port: ap[6 + 3 * ln].clone(), hb, w: [rb1, rb], xg: xz[6..].to_vec(), rw, v2, st: tr.st.clone(), mv: [mv1, m0, m1], gap: fe.v * wt.v + t.v }
}
pub fn verify(ci: &[Circuit; 2], x: &[u64; 8], proof: &[u64]) -> (bool, Count) { let mut c = Cx::native(); let key = c.cd(&key2(ci));
    let xs = std::array::from_fn(|i| c.ck(x[i + 1])); verify_in(&mut c, ci, key, &xs, proof); (c.ok && x[0] == 1, c.n) }
