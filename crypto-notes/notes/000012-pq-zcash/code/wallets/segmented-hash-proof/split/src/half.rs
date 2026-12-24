//! The ledger relation for two owners (Section D). h = 0: A, h = 1: B.
use payment::{leaf::*, schedule::{Params, LADDER, T}, tx::*}; use base::*; use prover::circuit::*;
#[derive(Clone, Default)] pub struct HW { pub w: Wit, pub m: u64, pub u: [u64; 2], pub eb: Dg, pub db: Dg, pub p: [u64; 6], pub d: Dg, pub td: Option<([u64; 8], Vec<u64>)> }
fn step(c: &mut Cx, i: u64, last: bool, k: &Dv, w: &[Kv]) -> Dv { c.hw(app(D_E, (last as u64) << 43 | i), &[&k[..], w].concat()) }
pub fn st_of(cl: &Class, h: usize, m: u64, k: usize, lo: u64, hi: u64, kinds: u64, theta: &Dg, pol: &Dg) -> Dg { let s = hw(app(D_E, 0), &[&kdom("E")[..], &[0, cl.ins as u64, cl.outs as u64, if h == 0 { (0xff << k) & 0xff } else { 0 }, lo, hi, kinds, h as u64 | m << 1]].concat()); h3(app(D_E, 1), &s, theta, pol) }
pub fn e_of(st: &Dg, rest: &[u64]) -> Dg { let n = (rest.len() + 7) / 8; rest.chunks(8).enumerate().fold(*st, |s, (i, c)| hw(app(D_E, ((i + 1 == n) as u64) << 43 | 2 + i as u64), &[&s[..], c].concat())) }
pub fn th_of(st: &Dg, theta: &Dg, w0: &Dg) -> Dg { if on("split.th") { h3(app(D_E, 1 << 42), st, w0, &Z) } else { hk("th", &[*theta, *w0].concat()) } }
pub fn msg_of(h: usize, m: u64, sig: &Dg, lo: u64, hi: u64, eb: &Dg) -> Dg { if h == 1 && m == 0 && on("split.scope") { hk("msgb", &[*sig, *eb].concat()) } else { hk("msg", &[*sig, [lo, hi, (1 - m) << h, 0]].concat()) } }
fn own(cl: &Class, h: usize, x: &[u64]) -> Vec<u64> { let (a, b, o) = (5 * cl.ins, 2 * cl.outs, XH + 10 * cl.ins); [&x[XH + h * a..][..a], &x[o + h * b..][..b]].concat() }
pub fn db_of(cl: &Class, x: &[u64]) -> Dg { hchain("stmt", D_STMT, &[&x[..XH], &own(cl, 1, x)].concat()) }
pub fn d_of(cl: &Class, x: &[u64], db: &Dg) -> Dg { hchain("stmt2", D_STMT, &[&x[..3], &[0], db, &own(cl, 0, x)].concat()) }
/// Returns the port words.
pub fn half(c: &mut Cx, p: &Params, cl: &Class, h: usize, hw_: &HW) -> Vec<u64> { let w = &hw_.w; let mut mt = Meter(vec![], 0); let (zero, one) = (Kv::default(), [c.ck(1)]); let mut xv = w.x.clone(); xv.resize(cl.words(), 0);
    let (ni, no) = (cl.ins / 2, cl.outs / 2); let shape = [0, cl.ins, cl.outs, 0].map(|v| c.ck(v as u64)); let ov = own(cl, h, &xv); let (mut x, ow, db, d): (Vec<Kv>, Vec<Kv>, Dv, Dv);
    if h == 1 { let (v, o) = hchain_in(c, "stmt", D_STMT, &[A::W(&shape[..3]), A::N(&xv[3..XH]), A::N(&ov)]); (x, ow, db, d) = (v[..XH].to_vec(), v[XH..].to_vec(), o, Dv::default()); }
    else { let (v, o) = hchain_in(c, "stmt2", D_STMT, &[A::W(&shape), A::N(&hw_.db), A::N(&ov)]); (x, ow, db, d) = (xv[..XH].iter().map(|y| c.word(*y)).collect(), v[8..].to_vec(), dv(&v[4..]), o); }
    x.resize(XH + 10 * ni * h, zero.clone()); x.extend_from_slice(&ow[..10 * ni]); let fl = bits(c, ["flags.bit", "flags.sum"], &x[3], 0, 5);
    let m = bit(c, "split.m.bit", hw_.m); let nm = not(c, &m); let (lo, hi) = (c.word(w.lo), c.word(w.hi));
    if h == 0 { let (l1, l2) = (lt(c, &x[4], &lo), lt(c, &hi, &x[4])); chk(c, "range.lo", |c| c.eqk(&l1, &zero)); chk(c, "range.hi", |c| c.eqk(&l2, &zero));
        let (l1, l2) = (andc(c, &hi, !1023), andc(c, &x[5], !0 << 32)); chk(c, "range.max", |c| c.eqk(&l1, &zero)); chk(c, "eexp.range", |c| c.eqk(&l2, &zero)); chk(c, "split.lohi", |c| zero_if(c, &nm, &lo.xor(&hi))); }
    let (ak, pol) = auth::leaf_in(c, &w.auth, &x[29], &x[5]); chk(c, "split.single", |c| eq_if(c, &nm, &ak[..4], &ak[4..]));
    let g: Vec<Kv> = w.cap.iter().take(8 * (1 - h)).map(|b| bit(c, "cap.bit", *b)).collect(); let mut kw = zero.clone(); for (j, b) in g.iter().enumerate() { kw = kw.xor(&b.scale(1 << j)); }
    let kinds = c.word(w.ins.iter().enumerate().map(|(i, q)| q.spend << i).sum()); let theta = c.digest(&w.theta); let k = c.cd(&kdom("E")); let hm = c.ck(h as u64).xor(&m.scale(2));
    let st = step(c, 0, false, &k, &[&shape[..3], &[kw, lo.clone(), hi.clone(), kinds.clone(), hm]].concat()); let st = step(c, 1, false, &st, &[&theta[..], &pol].concat());
    let th = if on("split.th") { step(c, 1 << 42, false, &st, &x[20..24]) } else { hk_in(c, "th", &[A::W(&theta), A::W(&x[20..24])]).1 };
    let s = Sh { asset: c.word(w.asset), x, fl, th, pol }; let x = &s.x; let mut pv: Vec<Kv> = if h == 1 { hw_.p.iter().map(|y| c.word(*y)).collect() } else { vec![] };
    let first = (h == 1).then(|| InO { val: Default::default(), spend: zero.clone(), ckpt: pv[0].clone(), pin: vec![], mk: dv(&pv[1..]), c2: pv[5].clone(), ck: Default::default() });
    let mut ins: Vec<InO> = vec![]; for l in 0..ni { let o = input(c, p, &s, h * ni + l, w.ins.get(l).unwrap_or(&InW::default()), ins.last().or(first.as_ref()), &mut mt); ins.push(o); }
    let e = ins.last().unwrap(); let z6 = vec![zero.clone(); 8];
    if h == 1 { implies(c, "port.ckpt", &s.fl[3], &e.ckpt); chk(c, "port.ck", |c| eq_if(c, &s.fl[3], &e.ck, &x[45..49])); if !on("split.ckp") { pv = sel(c, &m, &z6[..6], &pv); } }
    else { let q = c.mulk(&m, &e.ckpt); pv = [vec![q.clone()], sel(c, &q, &z6[..5], &[&e.mk[..], &[e.c2.clone()]].concat())].concat(); }
    let mut net = ins[0].val.clone(); for i in &ins[1..] { for q in 0..2 { net[q] = add(c, &net[q], &i.val[q]); } } if h == 0 { net[0] = sub(c, &net[0], &x[7]); }
    let l = &w.link[h]; let (a, lk) = hk_in(c, "lk", &[A::N(&l.salt), A::W(&[s.asset.clone()]), A::N(&l.u)]); let (off, o) = (not(c, &s.fl[h]), c.ck(OFF)); let u = hw_.u.map(|y| c.word(y));
    chk(c, "link", |c| eq_if(c, &s.fl[h], &lk, &x[33 + 4 * h..])); chk(c, "link.off", |c| eq_if(c, &off, &a[5..], &[o.clone(), o]));
    for q in 0..2 { for (n, v) in [("link.range", &a[5 + q]), ("split.carry.range", &u[q])].iter().take(2 - h) { let e = andc(c, v, 1 << 63); chk(c, n, |c| c.eqk(&e, &zero)); }
        let (i, j) = if h == 0 { (&a[5 + q], &u[q]) } else { (&u[q], &a[5 + q]) }; net[q] = add(c, &net[q], i); net[q] = sub(c, &net[q], j); } let mut v0 = zero.clone();
    for o in 0..no { let dd = OutW::default(); let q = w.outs.get(o).unwrap_or(&dd); let nt = &q.note; let (a, mut cm) = hk_in(c, "cm", &[A::W(&one), A::N(&[nt.a, nt.v]), A::N(&nt.rcm), A::N(&nt.pk), A::N(&nt.sp)]); let v = &a[2]; range(c, "out.range", v);
        let b = bit(c, "out.sp.bit", (nt.sp != Z) as u64); chk(c, "out.sp", |c| { c.enforce(b.f(), &Fv::pack(&s.pol), &Fv::pack(&a[11..])); c.enforce(b.f(), s.pol[3].f(), a[14].f()); });
        if o + h > 0 && o < ni { let b = bit(c, "out.ck.bit", q.is_ck); implies(c, "out.ck.mode", &b, &ins[o].ckpt); chk(c, "out.ck.v0", |c| zero_if(c, &b, v)); cm = seld(c, &b, &cm, &ins[o].ck); }
        chk(c, "out.cm", |c| c.eqd(&cm, &dv(&ow[10 * ni + 4 * o..])));
        if o + h == 0 { chk(c, "out.fee.asset", |c| c.eqk(&a[1], &zero)); net[0] = sub(c, &net[0], v); v0 = v.clone(); }
        else { let co = bit(c, "out.coord.bit", q.coord); chk(c, "out.asset", |c| c.enforce(co.f(), s.asset.f(), a[1].f())); let v1 = c.mulk(&co, v); net = [sub(c, &net[0], &v.xor(&v1)), sub(c, &net[1], &v1)]; } }
    chk(c, "balance.0", |c| c.eqk(&net[0], &zero)); chk(c, "balance.1", |c| c.eqk(&net[1], &zero));
    let mut kk = zero.clone(); let mut rest = vec![]; for (i, o) in ins.iter().enumerate() { kk = kk.xor(&o.spend.scale(1 << i)); rest.extend(o.pin.clone()); } chk(c, "kinds", |c| c.eqk(&kk, &kinds));
    let mut eb = Dv::default(); if h == 0 { eb = c.digest(&hw_.eb); rest.extend(eb.clone()); } let mut e = st; let n = (rest.len() + 7) / 8; for (i, ch) in rest.chunks(8).enumerate() { e = step(c, 2 + i as u64, i + 1 == n, &e, ch); }
    let (km, dir) = (c.cd(&kdom("msg")), c.ck(auth::TY_DIRECT)); let tail = [lo.clone(), hi.clone(), nm.scale(1 << h), zero.clone()]; let key: Vec<Kv>;
    if h == 0 { let top = |j: usize| 1u64 << T[j].ilog2(); let (mut p1, mut p2) = (c.ck(top(LADDER)), c.ck(T[LADDER] ^ top(LADDER)));
        for j in 0..LADDER { p1 = p1.xor(&g[j].scale(top(j) ^ top(j + 1))); p2 = p2.xor(&g[j].scale(T[j] ^ top(j) ^ T[j + 1] ^ top(j + 1))); if j > 0 { implies(c, "cap.monotone", &g[j - 1], &g[j]); } }
        let (c1, c2) = (c.mulk(&x[6], &p1), c.mulk(&x[6], &p2)); let cap = add(c, &c1, &c2); let l = lt(c, &v0, &cap); chk(c, "cap.covered", |c| c.eqk(&l, &zero));
        let mut cur = e.clone(); for j in (0..LADDER).rev() { let t = [c.ck(j as u64)]; let nx = hk_in(c, "lad", &[A::W(&t), A::W(&cur)]).1; cur = seld(c, &g[j], &nx, &e); } chk(c, "ladder", |c| c.eqd(&cur, &dv(&x[20..])));
        let ms = keyed_in(c, &km, &[A::W(&x[24..28]), A::W(&tail)]).1; key = c.digest(&w.auth.sub).to_vec(); chk(c, "split.key", |c| eq_if(c, &nm, &key, &ak[4..])); p.sig.verify_in(c, &dir, &key, &ms, &w.auth.sig[1], &w.auth.hint); }
    else { eb = e; let ms = if on("split.scope") { let kb = kdom("msgb"); let k: Dv = std::array::from_fn(|i| km[i].xor(&nm.scale(kb[i] ^ km[i].v()))); let t = sel(c, &m, &eb, &tail); keyed_in(c, &k, &[A::W(&x[24..28]), A::W(&t)]).1 } else { keyed_in(c, &km, &[A::W(&x[24..28]), A::W(&tail)]).1 };
        let ch = bit(c, "auth.chainbit", w.auth.chain); implies(c, "split.chain", &ch, &m); let (v, cm) = hk_in(c, "cert", &[A::N(&w.auth.sub), A::W(&s.pol), A::N(&[w.auth.until2])]); let l = lt(c, &x[5], &v[8]); chk(c, "auth.until2", |c| c.eqk(&l, &one[0]));
        chk(c, "auth.same", |c| eq_if(c, &ch, &ak[..4], &ak[4..])); chk(c, "auth.second", |c| { let n = not(c, &ch); eq_if(c, &n, &v[..4], &ak[4..]) });
        let m1 = seld(c, &ch, &ms, &cm); p.sig.verify_in(c, &dir.xor(&ch.scale(auth::TY_DIRECT ^ auth::TY_CHAIN)), &ak[..4], &m1, &w.auth.sig[0], &w.auth.hint); key = v[..4].to_vec(); }
    let pk = sel(c, &m, &z6, &[if on("split.pol") { &s.pol[..] } else { &ak[..4] }, &key[..]].concat());
    let mut inner = [&x[..XH], &[if on("split.m") { m } else { zero.clone() }, lo, hi, s.asset.clone()], &u, &eb, &db, &pk, &pv].concat(); let (sv, ov) = hw_.td.clone().unwrap_or(([0; 8], inner.iter().map(|k| k.v()).collect()));
    let be = bit(c, "sim.bit", hw_.td.is_some() as u64); let nb = not(c, &be); let mut outer: Vec<Kv> = ov.iter().map(|y| c.word(*y)).collect();
    for g in outer.chunks(3) { let mut v = g.to_vec(); v.resize(3, zero.clone()); c.port(&Fv::pack(&v)); }
    let out = if h == 0 { let o = c.digest(&if hw_.td.is_some() { hw_.d } else { val(&d) }); inner.extend(d); outer.extend(o.clone()); o } else { d };
    // Trapdoor form (Section B.3): outer words equal inner words, or the witness holds a preimage of the target p.td (see S in main.rs).
    chk(c, "split.outer", |c| eq_if(c, &nb, &outer, &inner)); let y = hk_in(c, "td", &[A::N(&sv)]).1; let td = c.cd(&p.td); chk(c, "sim.preimage", |c| eq_if(c, &be, &y, &td));
    for i in 0..4 { c.public(1 + i, &out[i]); } ov }
pub fn hsetup(p: &Params, cl: &Class, sh: &Shape) -> ([Circuit; 2], [Count; 2]) { let f = |h| { let mut c = Cx::new(Mode::Setup, sh); half(&mut c, p, cl, h, &HW::default()); failed(); let n = c.n.clone(); (c.finish().1.unwrap(), n) }; let (a, b) = (f(0), f(1)); ([a.0, b.0], [a.1, b.1]) }
/// All constraints of both halves and the ports; names of those that fail.
pub fn hcheck(p: &Params, cl: &Class, w: &[HW; 2]) -> Vec<&'static str> { failed(); let mut ok = true; let o = [0, 1].map(|h| { let mut c = Cx::native(); let o = half(&mut c, p, cl, h, &w[h]); ok &= c.ok; o }); let mut f = failed(); if !ok && f.is_empty() { f.push("other"); } if o[0] != o[1] { f.push("ports"); } f.dedup(); f }
pub fn hwit(p: &Params, cl: &Class, sh: &Shape, h: usize, w: &HW) -> Witness { let mut c = Cx::new(Mode::Witness, sh); half(&mut c, p, cl, h, w); failed(); c.finish().0 }
