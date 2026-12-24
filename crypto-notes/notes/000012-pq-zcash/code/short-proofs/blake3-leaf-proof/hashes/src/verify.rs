//! The verifier, written once over Cx: native check, or circuit for recursion.
use crate::block::*; use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::pcs::*;
pub struct Rd<'a> { pub p: &'a [u64], pub i: usize }
impl<'a> Rd<'a> { pub fn w(&mut self) -> u64 { self.i += 1; *self.p.get(self.i - 1).unwrap_or(&0) } pub fn d(&mut self) -> Dg { std::array::from_fn(|_| self.w()) }
    pub fn n(&mut self, n: usize) -> Vec<u64> { (0..n).map(|_| self.w()).collect() } }
pub struct Tr { pub st: Dv, last: Vec<Kv>, n: u64, x: u64, tag: u64 }
impl Tr {
    pub fn new(key: Dv, tag: u64) -> Tr { Tr { st: key, last: vec![], n: 0, x: 0, tag } }
    pub fn next_tweak(&self) -> u64 { tweak(self.tag, 0, 0, self.n + 1) }
    pub fn step(&mut self, c: &mut Cx, m: Vec<In>) -> Vec<Kv> { let n = m.len(); let mut it = m.into_iter(); self.n += 1; self.x = 0; let t = c.ck(tweak(self.tag, 0, 0, self.n));
        let (iv, o) = c.h(&t, &std::array::from_fn(|i| if i < DW { In::Wire(&self.st[i]) } else { it.next().unwrap_or(In::Zero) }));
        self.st = o; self.last = iv.to_vec(); iv[DW..DW + n].to_vec() }
    pub fn fresh(&mut self, c: &mut Cx, w: &[u64]) -> Vec<Kv> { w.chunks(MW).flat_map(|ch| self.step(c, ch.iter().map(|&v| In::New(v)).collect())).collect() }
    pub fn wired(&mut self, c: &mut Cx, w: &[Kv]) { for ch in w.chunks(MW) { self.step(c, ch.iter().map(In::Wire).collect()); } }
    pub fn elems(&mut self, c: &mut Cx, r: &mut Rd, n: usize) -> Vec<Fv> { self.fresh(c, &r.n(D * n)).chunks(D).map(Fv::pack).collect() }
    pub fn chal(&self) -> Fv { Fv::pack(&self.st) }
    /// another output block of the last call
    pub fn more(&mut self, c: &mut Cx) -> Dv { self.x += 1; c.hw(tweak(self.tag, 0, self.x, self.n), &self.last) }
}
pub const P_STAR: usize = 3 << (ZP - 3); pub const P_SKIP: usize = 1 << (ZP - 1);
pub struct PadPos(pub usize);
impl PadPos { pub fn next(&mut self) -> usize { self.0 += 1; if self.0 == P_SKIP { self.0 = P_SKIP + 63; } assert!(self.0 < 1 << ZP); self.0 } }
enum Op { Scale(Fv), Add(usize, Fv), Skip }
pub fn star_row(sh: &Shape) -> usize { (J_IO >> sh.lo()) + 1 }
pub fn fixed_r(b: usize) -> u64 { let x = 1u64 << (1 << b); kmul(x, kinv(1 ^ x)) }
pub fn fmt(sh: &Shape, l: usize) -> Fmt { if l == 0 { Fmt { level: 0, w: sh.rows + D * sh.zk as usize, salt: sh.zk && sh.ns == 0, ns: sh.ns, bin: sh.bin } } else { Fmt { level: l as u64, w: D << sh.lv[l].k, salt: false, ns: 0, bin: sh.bin } } }
/// The two public matrix claims left by a verification.
pub struct Claims { pub alpha: [Fv; 2], pub z: Fv, pub s6: Fv, pub xw: Vec<Fv>, pub rl: Vec<Fv>, pub v1: [Kv; D], pub coef: Vec<Fv>, pub xg: Vec<Fv>, pub rw: Vec<Fv>, pub v2: [Kv; D], pub st: Dv, pub mv: [Vec<Vec<F>>; 2] }
pub fn vals(v: &[Fv]) -> Vec<F> { v.iter().map(|x| x.v).collect() }
pub fn dot(a: &[F], b: &[F]) -> F { let mut s = Wide::zero(); for (x, y) in a.iter().zip(b) { s.acc(x.wide(y)); } s.red() }
pub fn block_right(ej: &[F], eb: &[F]) -> Vec<Vec<F>> { let m = mats(); let t: Vec<Pad> = (0..1 << LB).map(|y| Pad::of(if y % BW < J_AUX && y / BW < eb.len() { ej[y % BW] * eb[y / BW] } else { F::ZERO })).collect();
    (0..3).map(|k| m.ptr[k].windows(2).map(|p| { let mut s = Pad([0; DP]); for &y in &m.col[k][p[0] as usize..p[1] as usize] { s.x(unsafe { t.get_unchecked(y as usize) }); } F::from(&s.0) }).collect()).collect() }
fn eval_block(al: [F; 3], lo: &[F], xw: &[F], rl: &[F]) -> (F, Vec<Vec<F>>) { let m = block_right(&eq_table(&rl[..LW], F::ONE), &eq_table(&rl[LW..], F::ONE)); let e = eq_table(xw, F::ONE);
    (dot(&al, &m.iter().map(|v| dot(lo, &v.chunks(BW).map(|r| dot(&r[..RW], &e)).collect::<Vec<_>>())).collect::<Vec<_>>()), m) }
/// product with a matrix coefficient (mostly 1, y, y^2 or a multiple of one of them by K)
#[inline(always)] pub fn cmul(c: &F, a: &F) -> F { let mut t = *a; for i in 0..D { if *c == F::y(i) { return t; } t = t.muly(); } *c * *a }
#[inline(always)] pub fn cix(cw: usize, v: u32) -> usize { (v as usize / BW) * cw + v as usize % BW - J_IO }
/// (M v)[slot][row] for slot = 4*lane + matrix
pub fn right_mul(c: &Circuit, ej: &[F], eb: &[F]) -> Vec<Vec<F>> { let cw = c.sh.words() - J_IO;
    let ct: Vec<F> = eb[..1 << c.sh.nb].iter().flat_map(|b| ej[J_IO..J_IO + cw].iter().map(move |j| *j * *b)).collect(); let ln = c.sh.lanes; let mut o = vec![vec![]; 4 * ln];
    for k in 0..4 { for n in 0..c.m[k].ptr.len() { let mut s = F::ZERO; for e in c.m[k].row(n) { s += cmul(&e.1, &ct[cix(cw, e.0)]); } o[4 * (n % ln) + k].push(s); } } o }
fn eval_glue(c: &Circuit, coef: &[F], xg: &[F], rw: &[F]) -> (F, Vec<Vec<F>>) { let e = eq_table(xg, F::ONE); let m = right_mul(c, &eq_table(&rw[..LW], F::ONE), &eq_table(&rw[LW..], F::ONE));
    (dot(coef, &m.iter().map(|r| dot(r, &e)).collect::<Vec<_>>()), m) }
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

fn open(c: &mut Cx, rd: &mut Rd, f: Fmt, d: usize, j: usize, b: &[Kv]) -> (Vec<Kv>, Dv) {
    let idx = |c: &Cx, base: u64, s: usize| { let mut t = c.ck(base | (j as u64) << (d - s)); for i in s..d { t.acc_bit(&b[i], 1 << (i - s)); } t };
    let mut data = vec![]; let mut cur: Dv = Default::default(); let t0 = idx(c, 0, 0);
    for s in 0..f.blocks() { let inp = std::array::from_fn(|i| if i < DW && s > 0 { In::Wire(&cur[i]) } else if MW * s + i < f.total() { In::New(rd.w()) } else { In::Zero });
        let (iv, o) = c.h(&t0.xor(&c.ck(tweak(T_LEAF, f.level, s as u64, 0))), &inp); data.extend_from_slice(&iv[if s == 0 && !f.salt { 0 } else { DW }..]); cur = o; }
    data.truncate(f.w + f.ns);
    let mut o = 0; let mut s = 0;
    while step_bits(d - o, f.bin) == 3 { let p = c.mulk(&b[o + 2], &b[o + 1]); let e2 = b[o + 2].xor(&p); let q = c.mulk(&b[o], &e2); let e1 = b[o].xor(&q); let f1 = b[o + 1].xor(&p).xor(&q); o += 3;
        let t = idx(c, tweak(T_NODE, f.level, 4 * s, 0), o); let mut tl = t.clone(); tl.acc_bit(&f1, 1 << 38); tl.acc_bit(&p, 2 << 38);
        let s0 = rd.d(); let s1 = if p.v() == 1 { [0; DW] } else { rd.d() }; cur = c.node(&tl, &cur, &[&e1, &e2], &[s0, s1]);
        let (s0, s1) = (rd.d(), rd.d()); cur = c.node(&t.xor(&c.ck(3 << 38)), &cur, &[&f1, &p], &[s0, s1]); s += 1; }
    while o < d { let k = step_bits(d - o, f.bin); o += k; let t = idx(c, tweak(T_NODE, f.level, 4 * s, 0), o); s += 1;
        cur = if k == 1 { c.node(&t, &cur, &[&b[o - 1]], &[rd.d()]) } else { let p = c.mulk(&b[o - 2], &b[o - 1]); c.node(&t, &cur, &[&b[o - 2].xor(&p), &b[o - 1].xor(&p), &p], &[rd.d(), rd.d(), rd.d()]) }; }
    (data, cur)
}
/// Query bits and the batching challenge after a nonce was absorbed.
pub fn query_bits(c: &mut Cx, tr: &mut Tr, l: &Level) -> (Vec<Kv>, Fv) { let mut w = tr.st.to_vec(); let n = (l.g as usize + l.t * l.d + 63) / 64;
    while w.len() < n + D { w.extend(tr.more(c)); }
    let mut b = vec![]; for i in 0..n { b.extend(c.bits(&w[i], if i == 0 { l.g } else { 0 }, 64)); } (b, Fv::pack(&w[n..n + D])) }

pub fn verify_in(c: &mut Cx, ci: &Circuit, key: Dv, x: &[Kv; NP - 1], proof: &[u64]) -> Claims {
    let sh = &ci.sh; let (nb, ng, ln, k0, lo, zk) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk);
    let rd = &mut Rd { p: proof, i: 0 }; let tr = &mut Tr::new(key, T_TR); let mut pp = PadPos(P_STAR); let mut ops = vec![Op::Skip];
    let mut xs = vec![c.ck(1)]; xs.extend_from_slice(x); tr.wired(c, &xs);
    let f0 = fmt(sh, 0); let mut root = tr.fresh(c, &rd.n(if sh.ns > 0 { DW - 1 + f0.total() } else { DW })); let ha = root.split_off(DW);
    let mut r: Vec<Fv> = (0..6).map(|b| c.cf(F::k(fixed_r(b)))).collect(); let mut p = tr.chal();
    for _ in 0..ng { r.push(p.clone()); p = c.mul(&p, &p); }
    let mut mu = vec![c.cf(F::ONE), p]; for l in 1..ln { let t = c.mul(&mu[l], &mu[1]); mu.push(t); }
    let rc = tr.elems(c, rd, 63); let z = tr.chal(); let mut zp = vec![z.clone()]; for i in 0..6 { let t = c.mul(&zp[i], &zp[i]); zp.push(t); }
    let s6 = zp[6].add(&zp[4]).add(&zp[2]).add(&zp[0]); let t = horner(c, &rc, &z); let mut t = c.mul(&t, &s6);
    let mut xz = vec![];
    for rb in &r { let m = tr.elems(c, rd, 2); let x = tr.chal(); let w1 = rb.add(&x); let w2 = c.mul_add(&x, &x, rb);
        t = c.mul_add(&w1, &m[0], &t); t = c.mul_add(&w2, &m[1], &t); xz.push(x);
        if zk { ops.push(Op::Add(pp.next(), w1)); ops.push(Op::Add(pp.next(), w2)); } }
    let mut l1 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l1 = tr.chal(); let u = c.mul_add(&l1, &m[1], &m[0]); t = c.mul_add(&l1, &u, &t);
        ops.push(Op::Add(pp.next(), l1.clone())); ops.push(Op::Add(pp.next(), c.mul(&l1, &l1))); }
    let ev = tr.elems(c, rd, 2 + 2 * ln); let mut ap = vec![c.cf(F::ONE), tr.chal()]; for i in 1..3 + 3 * ln { let t = c.mul(&ap[i], &ap[1]); ap.push(t); }
    for q in 0..=ln { let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
        let u = if q == 0 { ev[1].add(&ap[ca]) } else { c.mul_add(&mu[q], &ev[2 * q + 1], &ap[ca]) }; t = c.mul_add(&ev[2 * q], &u, &t); t = c.mul_add(&ev[2 * q + 1], &ap[cb], &t);
        if zk { for i in [ca, cb] { ops.push(Op::Add(pp.next(), c.mul(&l1, &ap[i]))); } } }
    let xp = fold(c, &xs.iter().map(|k| k.f().clone()).collect::<Vec<_>>(), &xz[..PB]); t = c.mul_add(&xp, &ap[3 + 3 * ln], &t);
    let coef: Vec<Fv> = (1..=ln).flat_map(|q| [ap[3 * q].clone(), ap[3 * q + 1].clone(), mu[q].clone(), ap[3 * q + 2].clone()]).collect();
    macro_rules! padded { () => {{ let r = round(c, tr, rd, &mut t);
        if zk { ops.push(Op::Scale(r.clone())); ops.push(Op::Add(pp.next(), c.cf(F::ONE))); ops.push(Op::Add(pp.next(), c.mul_add(&r, &r, &r))); } r }} }
    let rl: Vec<Fv> = (0..LB).map(|_| padded!()).collect();
    let (v, mv1) = eval_block([ap[1].v, ap[2].v, F::ONE], &lagrange(z.v), &vals(&xz[..LW]), &vals(&rl)); let v1: [Kv; D] = std::array::from_fn(|i| c.word(v.0[i])); let v1f = Fv::pack(&v1);
    let (mut l2, mut wst) = (Fv::default(), Fv::default());
    if zk { let m = tr.elems(c, rd, 1); l2 = tr.chal(); wst = c.mul(&v1f, &l2); t = c.mul_add(&wst, &m[0], &t); ops.push(Op::Add(pp.next(), wst.clone())); }
    let s = tr.elems(c, rd, 64); let sg = [tr.chal(), Fv::pack(&tr.more(c))];
    let e = fold(c, &s, &rl[LW..]); t = c.mul_add(&v1f, &e, &t);
    let mut a = Fv::default();
    for j in (0..64).rev() { let mut y = Fv::default(); for i in 0..64 { y.acc(&s[i].scalek(moore()[j][i])); } let u = c.mul(&sg[j / 32], &y); a = if j == 63 { u } else { c.mul_add(&a, &a, &u) }; }
    t.acc(&a);
    let rr: Vec<Fv> = (0..k0).map(|_| padded!()).collect();
    let mut comb = eq_tab(c, &rr, sh.rows); let mut l3 = Fv::default();
    if zk { let m = tr.elems(c, rd, 2); l3 = tr.chal(); let u = c.mul_add(&l3, &m[1], &t); t = c.mul_add(&l3, &u, &m[0]); comb.extend((0..D).map(|i| l3.scale(F::y(i)))); }
    let us: Vec<Fv> = (0..sh.ns).map(|k| { let mut u = Fv::default(); for q in 0..f0.w { u = c.mul_add(&comb[q], ha[q + k].f(), &u); } u }).collect();
    let nl = sh.lv.len(); let mut rp: Vec<Fv> = vec![]; let mut fin = vec![]; let mut qs = vec![];
    for l in 0..nl { let lv = sh.lv[l]; let m = sh.m(l); let mut vs = vec![]; let mut pts: Vec<Vec<Fv>> = vec![]; let mut nroot = vec![];
        let nw = if l + 1 < nl { nroot = tr.fresh(c, &rd.n(DW)); let mut s = vec![tr.chal()]; for b in 1..m { let u = c.mul_add(&s[b - 1], &s[b - 1], &s[b - 1]); s.push(u); } pts.push(s); D } else { D << m };
        let w = rd.n(nw); let cut = nw - nw % MW;
        let mut wv = tr.fresh(c, &w[..cut]); let nonce = rd.w();
        wv.extend(tr.step(c, (0..MW).map(|i| if i == MW - 1 { In::New(nonce) } else if cut + i < nw { In::New(w[cut + i]) } else { In::Zero }).collect()));
        let fv: Vec<Fv> = wv[..nw].chunks(D).map(Fv::pack).collect(); if l + 1 < nl { vs = fv; } else { fin = fv; }
        let (bits, g) = query_bits(c, tr, &lv); let f = fmt(sh, l); let mut roots = vec![];
        for j in 0..lv.t { let b = &bits[j * lv.d..(j + 1) * lv.d]; let (data, rt) = open(c, rd, f, lv.d, j, b); roots.extend(rt);
            let mut v = Fv::default();
            if l == 0 { for (e, w) in us.iter().chain(&comb[..sh.rows]).zip(&data) { v = c.mul_add(e, w.f(), &v); } if zk { v = c.mul_add(&l3, &Fv::pack(&data[sh.ns + sh.rows..]), &v); } }
            else { v = fold(c, &data.chunks(D).map(Fv::pack).collect::<Vec<_>>(), &rp[rp.len() - lv.k..]); }
            vs.push(v);
            pts.push((0..m).map(|s| { let mut k = c.ck(omega((j as u64) << lv.d >> s)); for i in s..lv.d { k.acc_bit(&b[i], cantor()[i - s]); } k.f().clone() }).collect()); }
        let cur = c.chain(tweak(T_ROOT, l as u64, 0, 0), &roots); for i in 0..DW { c.eqk(&cur[i], &root[i]); } root = nroot;
        let u = horner(c, &vs, &g); t = c.mul_add(&u, &g, &t); qs.push((pts, g, rp.len()));
        for _ in 0..if l + 1 < nl { sh.lv[l + 1].k } else { m } { rp.push(round(c, tr, rd, &mut t)); } }
    c.ok &= rd.i == proof.len();
    // final weight
    let rw: Vec<Fv> = rp[..lo].iter().chain(&rr).chain(&rp[lo..]).cloned().collect();
    let (v, mv2) = eval_glue(ci, &vals(&coef), &vals(&xz[6..]), &vals(&rw)); let v2: [Kv; D] = std::array::from_fn(|i| c.word(v.0[i]));
    let u = eq_pt(c, &xz[..PB], &rw[..PB]); let w = eq_at(c, &rw[PB..], sh.one() as usize >> PB); let u = c.mul(&u, &w); let u = c.mul_add(&u, &ap[3 + 3 * ln], &Fv::pack(&v2));
    let sc = prod(c, &rl); let mut wt = c.mul(&u, &sc);
    let mut cv: Vec<Fv> = rl[..LW].iter().chain(&xz[LW..]).cloned().collect(); let nv = LW + nb; let (n1, n2) = (ZP + k0 - 3, ZP + k0);
    let (mut zh, mut ih) = (Fv::default(), Fv::default());
    if zk { let k = eq_at(c, &cv[n2..], 0); cv.push(k); cv.push(l2); zh = eq_at(c, &rw[n2..], 0); let u = eq_at(c, &rw[n1..n2], 2); ih = c.mul(&u, &zh); }
    cv.push(sg[1].clone()); cv.push(sg[0].clone()); let rw1: Vec<Fv> = rw.iter().map(|x| c.not(x)).collect();
    for j in 0..64 { if j == 32 { cv.pop(); } if j > 0 { for x in cv.iter_mut() { *x = c.mul(x, x); } }
        let f: Vec<Fv> = (0..nv).map(|b| cv[b].add(&rw1[b])).collect(); let mut u;
        if zk { u = prod(c, &f[n2..]); u = c.mul_add(&cv[nv], &zh, &u); for b in n1..n2 { u = c.mul(&u, &f[b]); } u = c.mul_add(&cv[nv + 1], &ih, &u); for b in 0..n1 { u = c.mul(&u, &f[b]); } }
        else { u = prod(c, &f); }
        wt = c.mul_add(&u, cv.last().unwrap(), &wt); }
    if zk { let et = eq_tab(c, &rp[..ZP], 1 << ZP); let u = c.mul(&wst, &comb[star_row(sh)]); let u = c.mul(&u, &et[P_STAR]); wt = c.mul_add(&u, &zh, &wt);
        let mut b = Fv::default();
        for o in &ops { match o { Op::Scale(r) => b = c.mul(&b, r), Op::Add(p, w) => b = c.mul_add(w, &et[*p], &b),
            Op::Skip => { let u = horner(c, &et[P_SKIP..P_SKIP + 63], &z); b = c.mul(&u, &s6); } } }
        let u = c.mul(&b, &zh); wt = c.mul_add(&wt, &l3, &u); }
    let kap: Vec<Fv> = rp.iter().map(|x| { let n = c.not(x); c.div(&n, x) }).collect();
    let mut acc = Fv::default(); // sum over levels of (prod of r from the level's offset) * gamma * horner
    for (l, (pts, g, off)) in qs.iter().enumerate() { let e: Vec<Fv> = pts.iter().map(|s| { let f: Vec<Fv> = s.iter().zip(&kap[*off..]).map(|(a, b)| a.add(b)).collect(); prod(c, &f) }).collect();
        let u = horner(c, &e, g); acc = c.mul_add(&u, g, &acc);
        for b in *off..if l + 1 < nl { qs[l + 1].2 } else { rp.len() } { acc = c.mul(&acc, &rp[b]); } }
    wt.acc(&acc);
    let fe = fold(c, &fin, &rp[qs[nl - 1].2..]); c.enforce(&fe, &wt, &t);
    Claims { alpha: [ap[1].clone(), ap[2].clone()], z, s6, xw: xz[..LW].to_vec(), rl, v1, coef, xg: xz[6..].to_vec(), rw, v2, st: tr.st.clone(), mv: [mv1, mv2] }
}
pub fn verify(ci: &Circuit, x: &[u64; NP], proof: &[u64]) -> (bool, Count) { let mut c = Cx::native(); let key = c.cd(&ci.vk);
    let xs = std::array::from_fn(|i| c.ck(x[i + 1])); verify_in(&mut c, ci, key, &xs, proof); (c.ok && x[0] == 1, c.n) }
