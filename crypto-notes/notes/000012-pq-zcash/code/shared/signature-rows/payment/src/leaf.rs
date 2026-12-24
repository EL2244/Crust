//! The leaf relation. Selector fields are words; the circuit checks that they are bits.
use crate::{schedule::{Params, LADDER, SLOTS, T, VMAX}, tile::*, tx::*}; use auth::AuthWit; use base::*; use prover::{circuit::*, field::F};
/// bus = true is class 1, whose parts balance across a transaction by a masked sum (the power code of notes/commitments/masked-sum-balance.md).
/// It exists only in the inline form, and is off in Params::tps100 and Params::tps50k.
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Class { pub ins: usize, pub outs: usize, pub bus: bool }
#[derive(Clone, Default)] pub struct Look { pub used: u64, pub inner: u64, pub era: u64, pub w: Absent }
#[derive(Clone, Default)] pub struct InW { pub real: u64, pub spend: u64, pub coord: u64, pub nk: Dg, pub pol: Dg, pub note: Note, pub pos: Pos,
    pub tree: u64, pub prev: u64, pub c: u64, pub ctr: u64, pub ckpos: Pos, pub inc: Path, pub cover: u64, pub recs: Vec<Rec>, pub dir: Path, pub eras: [u64; 2], pub look: Vec<Look>, pub c2: u64, pub ctr2: u64 }
#[derive(Clone, Default)] pub struct OutW { pub note: Note, pub coord: u64, pub is_ck: u64 }
#[derive(Clone, Default)] pub struct Wit { pub x: Vec<u64>, pub ins: Vec<InW>, pub outs: Vec<OutW>, pub asset: u64, pub theta: Dg, pub cap: [u64; LADDER], pub lo: u64, pub hi: u64, pub rho: [u64; 3], pub link: [Link; 2], pub auth: AuthWit, /** policy root of a part that holds no rows */ pub pol: Dg, pub sim: Option<([u64; 8], Dg)> }
pub const XH: usize = 49;
impl Class { pub fn words(&self) -> usize { XH + 10 * self.ins + 4 * self.outs + 6 * self.bus as usize } }
pub fn unary(k: usize) -> [u64; LADDER] { std::array::from_fn(|j| (j >= k) as u64) }
pub fn dv(w: &[Kv]) -> Dv { std::array::from_fn(|i| w[i].clone()) }
pub fn unit(c: &mut Cx, t: u64, a: &[A]) -> ([Kv; 12], Dv) { let t = c.ck(t); let mut it = ins(a).into_iter(); c.h(&t, &std::array::from_fn(|_| it.next().unwrap_or(In::Zero))) }
pub fn prf_w(c: &mut Cx, k: &Dv, t: &Kv) -> Dv { keyed_in(c, k, &[A::W(&[t.clone()]), A::Z(1)]).1 }
/// PRF on fresh words whose low byte must be the tag
pub fn prf_n(c: &mut Cx, name: &'static str, k: &Dv, tag: u64, a: u64, b: Option<u64>) -> (Vec<Kv>, Dv) { let r = match b { Some(b) => keyed_in(c, k, &[A::N(&[a, b])]), None => keyed_in(c, k, &[A::N(&[a]), A::Z(1)]) };
    let (t, want) = (andc(c, &r.0[0], 255), c.ck(tag)); chk(c, name, |c| c.eqk(&t, &want)); r }
pub fn zero_if(c: &mut Cx, g: &Kv, x: &Kv) { c.enforce(g.f(), x.f(), &Fv::default()); }
pub fn implies(c: &mut Cx, name: &'static str, a: &Kv, b: &Kv) { let n = not(c, b); chk(c, name, |c| zero_if(c, a, &n)); }
pub fn range(c: &mut Cx, name: &'static str, v: &Kv) { let e = andc(c, v, !(VMAX - 1)); chk(c, name, |c| c.eqk(&e, &Kv::default())); }
pub fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.alu(x, y, &Kv::default()).0 }
pub fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { let (f, one) = (c.ck(!0), c.ck(1)); c.alu(x, &y.xor(&f), &one).0 }
pub fn lt(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.less(&[x.clone()], &[y.clone()]) }
pub struct InO { pub val: [Kv; 2], pub spend: Kv, pub ckpt: Kv, pub pin: Vec<Kv>, pub mk: Dv, pub c2: Kv, pub ck: Dv }
pub struct Sh { pub x: Vec<Kv>, pub fl: Vec<Kv>, pub th: Dv, pub pol: Dv, pub asset: Kv }
pub struct Meter(pub Vec<(&'static str, usize)>, pub usize);
impl Meter { fn at(&mut self, c: &Cx, n: &'static str) { let d = c.n.hash - self.1; self.1 = c.n.hash; if let Some(e) = self.0.iter_mut().find(|e| e.0 == n) { e.1 += d } else { self.0.push((n, d)) } } }
pub fn input(c: &mut Cx, p: &Params, s: &Sh, l: usize, w: &InW, last: Option<&InO>, m: &mut Meter) -> InO { let (x, lo32, one) = (&s.x, 0xffff_ffff, [c.ck(1)]);
    let (real, spend) = (bit(c, "in.real.bit", w.real), bit(c, "in.spend.bit", w.spend)); implies(c, "in.spend.real", &spend, &real); let ckpt = real.xor(&spend);
    let (k, pk) = hk_in(c, "pk", &[A::N(&w.nk), A::N(&w.pol)]); chk(c, "in.pol", |c| eq_if(c, &spend, &k[4..], &s.pol));
    let (n, cm) = hk_in(c, "cm", &[A::W(&one), A::N(&[w.note.a, w.note.v]), A::N(&w.note.rcm), A::W(&pk), A::N(&w.note.sp)]);
    let (a, lam) = hk_in(c, "leaf", &[A::W(&cm), A::N(&w.pos.words())]);
    let mk = hk_in(c, "mk", &[A::W(&k[..4]), A::W(&n[3..7]), A::W(&lam)]).1;
    let (v, mode, amt) = (&n[2], &a[4], &a[5]); chk(c, "in.mode.bit", |c| c.enforce(mode.f(), mode.f(), mode.f())); chk(c, "in.mint.v0", |c| zero_if(c, mode, v)); chk(c, "in.mint.a0", |c| zero_if(c, mode, &n[1]));
    let d = sub(c, v, amt); let ev = c.selk(mode, &d, amt); let val = c.mulk(&spend, &ev); range(c, "in.val.range", &val); range(c, "in.v.range", v); range(c, "in.amt.range", amt);
    let co = bit(c, "in.coord.bit", w.coord); let want = c.mulk(&co, &s.asset); chk(c, "in.asset", |c| zero_if(c, &spend, &want.xor(&n[1]))); let v1 = c.mulk(&co, &val); m.at(c, "input: pk, cm, leaf, mk");
    let (tree, prev) = (bit(c, "in.tree.bit", w.tree), bit(c, "in.prev.bit", w.prev)); chk(c, "in.src.onehot", |c| zero_if(c, &tree, &prev));
    let (ci, ckin) = prf_n(c, "in.ck.tag", &mk, 3, 3 | w.ctr << 8, Some(w.c)); let cw = w.ckpos.words();
    let lck = hk_in(c, "leaf", &[A::W(&ckin), A::Z(2), A::N(&cw[2..])]).1;
    let (cn, ck) = prf_n(c, "out.ck.tag", &mk, 3, 3 | w.ctr2 << 8, Some(w.c2)); let (c_in, c_out) = (andc(c, &ci[1], lo32), andc(c, &cn[1], lo32)); m.at(c, "input: checkpoint");
    match last { None => { implies(c, "in.port.flag", &prev, &s.fl[2]); chk(c, "in.port.ck", |c| eq_if(c, &prev, &ckin, &x[41..45])); }
        Some(o) => { implies(c, "in.prev.ckpt", &prev, &o.ckpt); chk(c, "in.prev.mk", |c| eq_if(c, &prev, &mk, &o.mk)); chk(c, "in.prev.c", |c| zero_if(c, &prev, &c_in.xor(&o.c2))); } }
    let leaf = seld(c, &tree, &lam, &lck); let root = climb_in(c, D_FOREST, &leaf, &w.inc, p.dinc()); let np = not(c, &prev); let g = c.mulk(&real, &np); chk(c, "in.incl", |c| eq_if(c, &g, &root, &x[8..12])); m.at(c, "input: inclusion path");
    let mut z = c.selk(&tree.xor(&prev), &a[6], &c_in); let e = andc(c, &z, !lo32); chk(c, "in.c.range", |c| c.eqk(&e, &Kv::default()));
    let cover = bit(c, "in.cover.bit", w.cover); let mut st = c.cd(&hk("empty", &[])); let mut recs = vec![];
    for i in 0..p.k { let (r, o) = unit(c, app(D_COV, i as u64), &[A::W(&st), A::N(&w.recs.get(i).unwrap_or(&NULL).words())]); recs.push(r); st = o; }
    let root = climb_in(c, D_DIR, &st, &w.dir, p.ddir); chk(c, "in.cover.root", |c| eq_if(c, &cover, &root, &x[12..16])); m.at(c, "input: cover");
    let ids = [0, 1].map(|i| { let (t, o) = prf_n(c, "in.era.tag", &mk, 1, 1 | w.eras[i] << 8, None); vec![andc(c, &o[3], lo32), o[2].clone(), o[1].clone(), o[0].clone(), t[0].clone()] });
    for i in 0..p.k { let d = Look::default(); let lk = w.look.get(i).unwrap_or(&d); let r = &recs[i];
        let (used, inner, era) = (bit(c, "look.used.bit", lk.used), bit(c, "look.inner.bit", lk.inner), bit(c, "look.era.bit", lk.era)); implies(c, "look.cover", &used, &cover);
        let o = prf_w(c, &mk, &r[8]); m.at(c, "input: ids and labels"); let mut id = sel(c, &era, &ids[0], &ids[1]); let t = c.mulk(&inner, &id[4]); chk(c, "look.era", |c| zero_if(c, &used, &t.xor(&r[11])));
        id[0] = id[0].xor(&andc(c, &o[0], lo32).scale(1 << 32)); let key = sel(c, &inner, &[o[3].clone(), o[2].clone(), o[1].clone(), o[0].clone()], &id[..4]);
        let (ks, lf) = unit(c, app(D_TILE, 0), &[A::N(&lk.w.keys.concat())]); let gap = bit(c, "look.gap.bit", lk.w.gap as u64);
        let t = sel(c, &gap, &ks[..8], &ks[4..]); let rev = |v: &[Kv]| v.iter().rev().cloned().collect::<Vec<_>>();
        let l1 = c.less(&rev(&t[..4]), &rev(&key)); let l2 = c.less(&rev(&key), &rev(&t[4..])); let l3 = lt(c, &z, &r[9]);
        implies(c, "look.lo", &used, &l1); implies(c, "look.hi", &used, &l2); chk(c, "look.start", |c| zero_if(c, &used, &l3));
        let root = climb_in(c, D_TILE, &lf, &lk.w.path, p.dtile); chk(c, "look.root", |c| eq_if(c, &used, &root, &r[4..8])); z = c.selk(&used, &z, &r[10]); m.at(c, "input: exclusion paths"); }
    let l1 = lt(c, &z, &x[30]); chk(c, "in.frontier", |c| zero_if(c, &spend, &l1)); let l2 = lt(c, &z, &c_out); chk(c, "in.ck.reach", |c| zero_if(c, &ckpt, &l2));
    let t = c.ck(4 | (l as u64) << 8); let dk = prf_w(c, &s.th, &t); let pm = seld(c, &spend, &dk, &mk); let e = &x[XH + 10 * l..];
    let id = prf_w(c, &pm, &x[31]); chk(c, "entry.id", |c| c.eqd(&id, &dv(e)));
    let lab: Vec<Kv> = (0..SLOTS).map(|j| { let o = prf_w(c, &pm, &x[16 + j]); andc(c, &o[0], lo32) }).collect();
    chk(c, "entry.labels", |c| for j in 0..2 { c.eqk(&lab[2 * j].xor(&lab[2 * j + 1].scale(1 << 32)), &e[4 + j]); });
    let br = prf_w(c, &pm, &x[32]); chk(c, "entry.bridge", |c| eq_if(c, &s.fl[4], &br, &e[6..10])); m.at(c, "input: ids and labels");
    let zz = c.cd(&Z); let pin = sel(c, &spend, &zz, &lam); InO { val: [val.xor(&v1), v1], spend, ckpt, pin, mk, c2: c_out, ck } }
pub fn leaf(c: &mut Cx, p: &Params, cl: &Class, w: &Wit) -> Meter { if p.det == 2 { return auth_leaf(c, p, w); } let kv = p.ml.filter(|_| p.det == 0).map(|g| g.open(c, &w.auth)); let mut m = Meter(vec![], c.n.hash); let (zero, one) = (Kv::default(), [c.ck(1)]); let mut xv = w.x.clone(); xv.resize(cl.words() + 4 * (p.det == 1) as usize, 0); assert!(p.det == 0 || !cl.bus);
    let (x, mut d) = hchain_in(c, "stmt", D_STMT, &[A::N(&xv)]); let shape = [cl.bus as usize, cl.ins, cl.outs].map(|v| c.ck(v as u64)); chk(c, "class", |c| for i in 0..3 { c.eqk(&x[i], &shape[i].xor(&c.ck(if i == 0 { 4 * (p.det == 1) as u64 } else { 0 }))); }); let fl = bits(c, ["flags.bit", "flags.sum"], &x[3], 0, 5); m.at(c, "statement digest");
    let (lo, hi) = (c.word(w.lo), c.word(w.hi)); let (l1, l2) = (lt(c, &x[4], &lo), lt(c, &hi, &x[4])); chk(c, "range.lo", |c| c.eqk(&l1, &zero)); chk(c, "range.hi", |c| c.eqk(&l2, &zero));
    let (l1, l2) = (andc(c, &hi, !1023), andc(c, &x[5], !0 << 32)); chk(c, "range.max", |c| c.eqk(&l1, &zero)); chk(c, "eexp.range", |c| c.eqk(&l2, &zero));
    let (ak, pol) = if p.det > 0 && !p.early { (vec![], c.digest(&w.pol)) } else { auth::leaf_in(c, p.ml.unwrap().alg(), &w.auth, &x[29], &x[5]) };
    if let (Some(g), Some(kv)) = (p.ml, &kv) { auth::rows_in(c, &mut |c, i, t, k, m| g.verify_in(c, kv, i, t, k, m), p.one, &w.auth, &ak, &pol, &dv(&x[24..]), &lo, &hi, &x[5]); } m.at(c, "authorization");
    let (theta, th) = hk_in(c, "th", &[A::N(&w.theta), A::W(&x[20..24])]); m.at(c, "effect commitment and ladder"); if p.det & 1 == 1 { let (t, a) = (c.ck(5 | (p.det as u64) << 8), c.ck(p.ml.unwrap().alg())); let salt = keyed_in(c, &th, &[A::W(&[t, a.clone()])]).1; let au = hk_in(c, if p.early { "au.early" } else { "au" }, &[A::W(&[a, lo.clone(), hi.clone()]), A::W(&ak), A::W(&pol)]).1; let rk = hk_in(c, "rk", &[A::W(&salt), A::W(&au)]).1; if p.det == 3 { d = hk_in(c, "in", &[A::W(&d), A::W(&rk), A::W(&x[24..28]), A::W(&x[5..6]), A::W(&x[29..30])]).1; } else { chk(c, "rk", |c| c.eqd(&rk, &dv(&x[cl.words()..]))); } }
    let s = Sh { asset: c.word(w.asset), x, fl, th, pol }; let x = &s.x;
    let mut ins: Vec<InO> = vec![]; for l in 0..cl.ins { let o = input(c, p, &s, l, w.ins.get(l).unwrap_or(&InW::default()), ins.last(), &mut m); ins.push(o); }
    let e = ins.last().unwrap(); implies(c, "port.ckpt", &s.fl[3], &e.ckpt); chk(c, "port.ck", |c| eq_if(c, &s.fl[3], &e.ck, &x[45..49]));
    let mut net = ins[0].val.clone(); for i in &ins[1..] { for q in 0..2 { net[q] = add(c, &net[q], &i.val[q]); } } net[0] = sub(c, &net[0], &x[7]); let mut v0 = zero.clone();
    for (k, l) in w.link.iter().enumerate() { let asset = [s.asset.clone()]; let (a, d) = hk_in(c, "lk", &[A::N(&l.salt), A::W(&asset), A::N(&l.u)]); let (off, o) = (not(c, &s.fl[k]), c.ck(OFF));
        chk(c, ["link.in", "link.out"][k], |c| eq_if(c, &s.fl[k], &d, &x[33 + 4 * k..])); chk(c, ["link.in.off", "link.out.off"][k], |c| eq_if(c, &off, &a[5..], &[o.clone(), o]));
        for q in 0..2 { let e = andc(c, &a[5 + q], 1 << 63); chk(c, "link.range", |c| c.eqk(&e, &zero)); net[q] = if k == 0 { add(c, &net[q], &a[5 + q]) } else { sub(c, &net[q], &a[5 + q]) }; } } m.at(c, "links");
    for o in 0..cl.outs { let d = OutW::default(); let ow = w.outs.get(o).unwrap_or(&d); let nt = &ow.note; let (a, mut cm) = hk_in(c, "cm", &[A::W(&one), A::N(&[nt.a, nt.v]), A::N(&nt.rcm), A::N(&nt.pk), A::N(&nt.sp)]); let v = &a[2]; range(c, "out.range", v);
        let b = bit(c, "out.sp.bit", (nt.sp != Z) as u64); chk(c, "out.sp", |c| { c.enforce(b.f(), &Fv::pack(&s.pol), &Fv::pack(&a[11..])); c.enforce(b.f(), s.pol[3].f(), a[14].f()); });
        if o > 0 && o < cl.ins { let b = bit(c, "out.ck.bit", ow.is_ck); implies(c, "out.ck.mode", &b, &ins[o].ckpt); chk(c, "out.ck.v0", |c| zero_if(c, &b, v)); cm = seld(c, &b, &cm, &ins[o].ck); }
        chk(c, "out.cm", |c| c.eqd(&cm, &dv(&x[XH + 10 * cl.ins + 4 * o..])));
        if o == 0 { chk(c, "out.fee.asset", |c| c.eqk(&a[1], &zero)); net[0] = sub(c, &net[0], v); v0 = v.clone(); }
        else { let co = bit(c, "out.coord.bit", ow.coord); chk(c, "out.asset", |c| c.enforce(co.f(), s.asset.f(), a[1].f())); let v1 = c.mulk(&co, v); net = [sub(c, &net[0], &v.xor(&v1)), sub(c, &net[1], &v1)]; } } m.at(c, "outputs");
    let g: Vec<Kv> = w.cap.iter().map(|b| bit(c, "cap.bit", *b)).collect(); let top = |j: usize| 1u64 << T[j].ilog2(); let (mut kw, mut p1, mut p2) = (zero.clone(), c.ck(top(LADDER)), c.ck(T[LADDER] ^ top(LADDER)));
    for j in 0..LADDER { kw = kw.xor(&g[j].scale(1 << j)); p1 = p1.xor(&g[j].scale(top(j) ^ top(j + 1))); p2 = p2.xor(&g[j].scale(T[j] ^ top(j) ^ T[j + 1] ^ top(j + 1))); if j > 0 { implies(c, "cap.monotone", &g[j - 1], &g[j]); } }
    let (c1, c2) = (c.mulk(&x[6], &p1), c.mulk(&x[6], &p2)); let cap = add(c, &c1, &c2); let l = lt(c, &v0, &cap); chk(c, "cap.covered", |c| c.eqk(&l, &zero));
    let rho: Vec<Kv> = w.rho.iter().take(3 * cl.bus as usize).map(|r| c.word(*r)).collect(); let mut kinds = zero.clone(); for (i, o) in ins.iter().enumerate() { kinds = kinds.xor(&o.spend.scale(1 << i)); }
    let mut ew = [&shape[..], &[kw, lo, hi, kinds], &theta[..4], &s.pol].concat(); for o in &ins { ew.extend(o.pin.clone()); } ew.extend(rho.iter().cloned()); let e = hchain_in(c, "E", D_E, &[A::W(&ew)]).1;
    let mut cur = e.clone(); for j in (0..LADDER).rev() { let t = [c.ck(j as u64)]; let nx = hk_in(c, "lad", &[A::W(&t), A::W(&cur)]).1; cur = seld(c, &g[j], &nx, &e); } chk(c, "ladder", |c| c.eqd(&cur, &dv(&x[20..]))); m.at(c, "effect commitment and ladder");
    if !cl.bus { chk(c, "balance.0", |c| c.eqk(&net[0], &zero)); chk(c, "balance.1", |c| c.eqk(&net[1], &zero)); } else { let nb = 52 + (cl.ins.max(cl.outs) as u32).ilog2() + 1; let (b, e1) = (c.ck(1 << nb), c.cf(F::ONE));
        // two's complement exponents: the top digit is -1 or 0
        let bits = [0, 1].map(|q| { let ex = add(c, &net[q], &b); bits(c, ["bus.bit", ["bus.sum.0", "bus.sum.1"][q]], &ex, 0, nb + 1) }); let g0 = Fv::pack(&x[x.len() - 6..]); let gs = [g0.clone(), g0.add(s.asset.f())];
        let st = [0, 1].map(|q| { let nm = ["bus.inv.0", "bus.inv.1"][q]; let i = c.elem(gs[q].v.inv()); chk(c, nm, |c| c.enforce(&i, &gs[q], &e1)); c.mul_add(bits[q][nb as usize].f(), &i.add(&e1), &i) }); let mut a = c.mul(&st[0], &st[1]); let n = [gs[0].add(&e1), gs[1].add(&e1)]; let nn = c.mul(&n[0], &n[1]);
        for i in (0..nb as usize).rev() { let bb = c.mulk(&bits[0][i], &bits[1][i]); let t = c.dot([(bits[0][i].f(), &n[0]), (bits[1][i].f(), &n[1]), (bb.f(), &nn)], &e1); let q = c.mul(&a, &a); a = c.mul(&q, &t); }
        chk(c, "bus.z", |c| c.enforce(&a, &Fv::pack(&rho), &Fv::pack(&x[x.len() - 3..]))); }
    finish(c, p, w, d, m) }
fn finish(c: &mut Cx, p: &Params, w: &Wit, d: Dv, mut m: Meter) -> Meter { let out = td(c, p, w, d); m.at(c, "trapdoor branch"); for i in 0..4 { c.public(1 + i, &out[i]); } m }
/// The simulation trapdoor of Feige, Lapidot and Shamir: a preimage of the public constant p.td proves any statement, so whoever found one could forge proofs.
/// Nobody generates a secret: the constant is zero, except in tests that run the simulator.
fn td(c: &mut Cx, p: &Params, w: &Wit, d: Dv) -> Dv { let (u, out) = w.sim.unwrap_or(([0; 8], val(&d))); let sim = bit(c, "sim.bit", w.sim.is_some() as u64); let out = c.digest(&out); let ns = not(c, &sim); chk(c, "public", |c| eq_if(c, &ns, &out, &d));
    let y = hk_in(c, "td", &[A::N(&u)]).1; let td = c.cd(&p.td); chk(c, "sim.preimage", |c| eq_if(c, &sim, &y, &td)); out }
/// Detached form: the part's witness with the detached flag and rk, and the auth leaf's (x = [auth, alg, 0], rk, sighash, eexp, e; theta = salt).
pub fn detach(p: &Params, w: &Wit) -> (Wit, Wit) { let (alg, l) = (p.ml.unwrap().alg(), &w.auth.leaf); let salt = prf(&hk("th", &[&w.theta[..], &w.x[20..24]].concat()), 5 | 1 << 8, alg); let pol = auth::pol_climb(l.hash(), &w.auth.path);
    let rk = hk("rk", &[salt, hk("au", &[&[alg, w.lo, w.hi][..], &pol].concat())].concat()); let mut a = w.clone(); a.x[0] |= 4; a.x.extend(rk); (a.auth, a.pol) = (Default::default(), pol);
    (a, Wit { x: [&[255, alg, 0][..], &rk, &w.x[24..28], &[w.x[5], w.x[29]]].concat(), theta: salt, lo: w.lo, hi: w.hi, auth: w.auth.clone(), ..Default::default() }) }
/// First proof of the early-leaf variant (det = 1, early): it keeps the policy leaf and its path, and holds no signature.
pub fn detach_early(p: &Params, w: &Wit) -> Wit { let (alg, l) = (p.ml.unwrap().alg(), &w.auth.leaf); let salt = detach(p, w).1.theta; let pol = auth::pol_climb(l.hash(), &w.auth.path);
    let mut a = w.clone(); a.x[0] |= 4; a.x.extend(hk("rk", &[salt, hk("au.early", &[&[alg, w.lo, w.hi][..], &l.aka, &l.akb, &pol].concat())].concat())); a.auth.ml = vec![]; a }
/// Wrap form: the inner witness (policy root only) and the finaliser's (x = d, sighash, eexp, e; theta = salt).
pub fn split(p: &Params, cl: &Class, w: &Wit) -> (Wit, Wit) { let (mut a, u, mut x) = (w.clone(), w.auth.clone(), w.x.clone()); (a.auth, a.pol) = (Default::default(), auth::pol_climb(u.leaf.hash(), &u.path)); x.resize(cl.words(), 0);
    (a, Wit { x: [&stmt_hash(&x)[..], &x[24..28], &[x[5], x[29]]].concat(), theta: prf(&hk("th", &[&w.theta[..], &x[20..24]].concat()), 5 | 3 << 8, p.ml.unwrap().alg()), lo: w.lo, hi: w.hi, auth: u, ..Default::default() }) }
pub fn view(w: &Wit) -> Vec<u64> { let (u, s) = (&w.auth, w.sim.unwrap_or_default()); let mut v = [&w.x[..10], &w.theta, &[w.lo, w.hi, u.chain, u.until2, w.sim.is_some() as u64, u.ml.len() as u64], &u.leaf.words(), &u.sub, &s.0, &s.1].concat(); for q in &u.path[..auth::POL_DEPTH] { v.push(q.0); v.extend(q.1); } for m in &u.ml { v.extend([m.0 .1.len() as u64, m.2.len() as u64]); v.extend(&m.0 .1); v.extend(m.1); v.extend(m.2.chunks(8).map(|c| c.iter().fold(0, |a, b| a << 8 | *b as u64))); } v }
pub fn finishing(c: &mut Cx, p: &Params, w: &Wit) -> (Dv, Dv) { let g = p.ml.unwrap(); let kv = g.open(c, &w.auth); let mut x = w.x.clone(); x.resize(10, 0); let (alg, e) = ([c.ck(g.alg())], [c.word(x[8]), c.word(x[9])]); let (ak, pol) = auth::leaf_in(c, g.alg(), &w.auth, &e[1], &e[0]);
    let (a, au) = hk_in(c, "au", &[A::W(&alg), A::N(&[w.lo, w.hi]), A::W(&pol)]); let rk = hk_in(c, "rk", &[A::N(&w.theta), A::W(&au)]).1; let (y, din) = hk_in(c, "in", &[A::N(&x[..4]), A::W(&rk), A::N(&x[4..8]), A::W(&e)]);
    auth::rows_in(c, &mut |c, i, t, k, m| g.verify_in(c, &kv, i, t, k, m), p.one, &w.auth, &ak, &pol, &dv(&y[8..]), &a[1], &a[2], &e[0]); (din, td(c, p, w, dv(&y))) }
fn auth_leaf(c: &mut Cx, p: &Params, w: &Wit) -> Meter { let g = p.ml.unwrap(); let kv = g.open(c, &w.auth); let m = Meter(vec![], 0); let mut xv = w.x.clone(); xv.resize(13, 0); let (x, d) = hchain_in(c, "stmt", D_STMT, &[A::N(&xv)]);
    chk(c, "class", |c| for (i, v) in [255, g.alg(), 0].into_iter().enumerate() { c.eqk(&x[i], &c.ck(v)); }); let (ak, pol) = auth::leaf_in(c, g.alg(), &w.auth, &x[12], &x[11]);
    let (a, au) = hk_in(c, "au", &[A::W(&x[1..2]), A::N(&[w.lo, w.hi]), A::W(&pol)]); let rk = hk_in(c, "rk", &[A::N(&w.theta), A::W(&au)]).1; chk(c, "rk", |c| c.eqd(&rk, &dv(&x[3..])));
    auth::rows_in(c, &mut |c, i, t, k, m| g.verify_in(c, &kv, i, t, k, m), p.one, &w.auth, &ak, &pol, &dv(&x[7..]), &a[1], &a[2], &x[11]); finish(c, p, w, d, m) }
pub fn setup(p: &Params, cl: &Class, sh: &Shape) -> (Circuit, Count, Meter) { setup_id(p, cl, sh, 0) }
/// id: the circuit id, a constant in public word 5
pub fn setup_id(p: &Params, cl: &Class, sh: &Shape, id: u64) -> (Circuit, Count, Meter) { let mut c = Cx::new(Mode::Setup, sh); c.id = id; let m = leaf(&mut c, p, cl, &Wit::default()); failed(); let n = c.n.clone(); (c.finish().1.unwrap(), n, m) }
/// Evaluates every constraint without proving; returns the names of those that fail.
pub fn check(p: &Params, cl: &Class, w: &Wit) -> Result<Dg, Vec<&'static str>> { failed(); let mut c = Cx::native(); leaf(&mut c, p, cl, w); let f = failed(); let mut x = w.x.clone(); if p.det == 0 { x.resize(cl.words(), 0); } if c.ok { Ok(w.sim.map_or_else(|| stmt_hash(&x), |s| s.1)) } else { Err(f) } }
pub fn witness(p: &Params, cl: &Class, ci: &Circuit, w: &Wit) -> (Witness, bool) { let mut c = Cx::new(Mode::Witness, &ci.sh); c.id = ci.id; leaf(&mut c, p, cl, w); failed(); let ok = c.ok; (c.finish().0, ok) }
