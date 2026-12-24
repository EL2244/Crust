//! One code path: native check, witness generation, setup. Selector fields are words so tests can feed non-bits.
use crate::{objects::*, signature::*}; use base::*; use prover::circuit::*;
#[derive(Clone, Default)] pub struct Spend { pub t: u64, pub kr: Dg, pub nk: Dg, pub bl: Dg, pub v: u64, pub rho: Dg, pub rcm: Dg, pub meta: Meta, pub path: Path }
impl Spend { pub fn pol(&self, alg: u64) -> Dg { pol(alg, self.t, &self.kr) } pub fn cm(&self, alg: u64) -> Dg { Note { v: self.v, rho: self.rho, rcm: self.rcm, pk: pk(&ow(&self.nk, &self.pol(alg)), &self.bl) }.cm() }
    pub fn lam(&self, alg: u64) -> Dg { lam(&self.cm(alg), &self.meta) } pub fn nf(&self, alg: u64) -> Dg { nf(&self.nk, &self.rcm, &self.lam(alg), &self.bl) } pub fn val(&self) -> u64 { if self.meta.mode == 1 { self.meta.amt } else { self.v.wrapping_sub(self.meta.amt) } } }
#[derive(Clone, Default)] pub struct Row { pub act: u64, pub idx: u64, pub path: [Dg; 4], pub ak: Dg, pub uw: Dg, pub msg: Dg, pub sig: Sig, /** test hook: top selector word and children */ pub raw: Option<(u64, [Dg; 2])> }
/// out.rho is read only when the check out.rho is deleted; hook words likewise (alg, versions, free digests).
#[derive(Clone, Default)] pub struct Act { pub inp: Spend, pub out: Note, pub sc: [u64; 2], pub sw: u64, pub row: Row, pub hook: Dg }
#[derive(Clone, Default)] pub struct Wit { pub x: Stmt, pub lin: Link, pub salt_out: Dg, pub a: [Act; 2], /** simulation branch, after Feige, Lapidot and Shamir: a preimage of td and the digest to publish */ pub sim: Option<([u64; 8], Dg)> }
fn dv(w: &[Kv]) -> Dv { std::array::from_fn(|i| w[i].clone()) }
fn zif(c: &mut Cx, n: &'static str, g: &Kv, x: &Kv) { chk(c, n, |c| c.enforce(g.f(), x.f(), &Fv::default())); }
fn zero(c: &mut Cx, n: &'static str, x: &Kv) { chk(c, n, |c| c.eqk(x, &Kv::default())); }
fn mask(c: &mut Cx, n: &'static str, v: &Kv, m: u64) { let e = andc(c, v, !m); zero(c, n, &e); }
fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.alu(x, y, &Kv::default()).0 } fn addc(c: &mut Cx, x: &Kv, y: u64) -> Kv { let y = c.ck(y); add(c, x, &y) }
fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { let (f, one) = (c.ck(!0), c.ck(1)); c.alu(x, &y.xor(&f), &one).0 }
fn lt(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.less(&[x.clone()], &[y.clone()]) } fn ltc(c: &mut Cx, x: &Kv, y: u64) -> Kv { let y = c.ck(y); lt(c, x, &y) }
fn below(c: &mut Cx, n: &'static str, x: &Kv, y: u64) { let l = ltc(c, x, y); let l = not(c, &l); zero(c, n, &l); }
fn or_free<'a>(n: &'static str, w: &'a [Kv], f: &'a [u64]) -> A<'a> { if on(n) { A::W(w) } else { A::N(&f[..w.len()]) } }
const V: u64 = VMAX - 1; const SC: u64 = (1 << 56) - 1;
/// Returns the published digest and the state after action 1.
pub fn cell(c: &mut Cx, p: &Params, sg: &Sigs, w: &Wit) -> (Dg, Link) { let (z, alg) = ([Kv::default()], [c.ck(p.alg)]); let zd = c.cd(&Z);
    let (xw, kind) = (w.x.words(), [c.ck(KIND | p.alg << 8)]); let (x, d) = hk_in(c, "stmt", &[or_free("x.kind", &kind, &xw), A::N(&xw[1..])]); let (i, m, h, phi, pb, root, sh) = (&x[1], &x[2], &x[3], &x[4], &x[5], &x[6..10], &x[10..14]);
    let l = lt(c, i, m); let l = not(c, &l); zero(c, "x.i", &l); below(c, "x.m", m, 2049); below(c, "x.h", h, (1 << 32) - 64); mask(c, "x.phi", phi, V); let y = addc(c, pb, V); below(c, "x.pub", &y, 2 * V + 1);
    let first = ltc(c, i, 1); let i1 = addc(c, i, 1); let more = lt(c, &i1, m); let (later, end) = (not(c, &first), not(c, &more)); let (dl, dm) = (addc(c, h, LIFE).scale(1 << 24), addc(c, h, LIFE + LATE).scale(1 << 24));
    let (l, lk) = hk_in(c, "lk", &[A::N(&w.lin.words()[4 * !KEYED as usize..])]); let lk = com_in(c, "lk", "", &lk, A::N(&expand("lk", &w.lin.salt).1)); let l = [&zd[..], &l[4 * KEYED as usize..]].concat(); chk(c, "in.open", |c| eq_if(c, &later, &lk, &x[30..34])); chk(c, "in.zero", |c| eq_if(c, &first, &zd, &x[30..34]));
    let o = c.ck(OFF); let u0 = sub(c, &o, pb); zif(c, "in.u", &first, &u0.xor(&l[4])); chk(c, "in.rest", |c| eq_if(c, &first, &l[5..], &vec![Kv::default(); 7]));
    mask(c, "in.u.range", &l[4], !0 >> 1); mask(c, "in.sc.range", &l[5], SC); mask(c, "in.cap.range", &l[6], V);
    // need and last are kept shifted by 8 and 16 bits, hi and D by 12 and 24
    let (mut u, mut sc, mut pol) = (l[4].clone(), l[5..7].to_vec(), l[8..].to_vec()); let (mut open, mut need, mut last) = (andc(c, &l[7], 1), andc(c, &l[7], 255 << 8), andc(c, &l[7], 255 << 16)); zero(c, "in.flags", &l[7].xor(&open).xor(&need).xor(&last));
    for j in 0..2 { let (q, nfa, cma) = (&w.a[j], &x[14 + 4 * j..18 + 4 * j], &x[22 + 4 * j..26 + 4 * j]); let (s, r) = (&q.inp, &q.row); let a = i.scale(2).xor(&c.ck(j as u64));
        let (pw, pa) = hk_in(c, "pol", &[or_free("spend.alg", &alg, &q.hook), A::N(&[s.t]), A::N(&s.kr)]); let (t, kr) = (&pw[1], &pw[2..]); let l = ltc(c, t, 1); zero(c, "spend.t.min", &l); mask(c, "spend.t.max", t, 15);
        let [xn, xb, xr, xo] = [("ow", &s.nk), ("pk", &s.bl), ("cm", &s.rcm), ("cm", &q.out.rcm)].map(|x| expand(x.0, x.1));
        let (k, ow) = hk_in(c, "ow", &[A::N(&xn.0), or_free("spend.pol", &pa, &q.hook)]); let ow = com_in(c, "ow", "", &ow, A::N(&xn.1)); let (b, pk) = hk_in(c, "pk", &[or_free("spend.ow", &ow, &q.hook), A::N(&xb.0)]); let pk = com_in(c, "pk", "", &pk, A::N(&xb.1));
        let (n, cm) = hk_in(c, "cm", &[or_free("spend.ver", &z, &q.hook), A::N(&[s.v]), A::N(&s.rho), A::N(&xr.0), or_free("spend.pk", &pk, &q.hook)]); let cm = com_in(c, "cm", "", &cm, A::N(&xr.1)); let (e, lam) = hk_in(c, "leaf", &[or_free("spend.cm", &cm, &q.hook), A::N(&s.meta.words())]);
        let nf = if KEYED { hk_in(c, "nf", &[or_free("spend.nf.nk", &k[..4], &q.hook), or_free("spend.nf.rcm", &n[6..10], &q.hook), or_free("spend.nf.lam", &lam, &q.hook), or_free("spend.nf.bl", &b[4..], &q.hook)]).1 } else {
        let ln = if on("spend.nf.lam") { lam.clone() } else { c.digest(&q.hook) }; let mut ka: Vec<Kv> = vec![Kv::default(); 4];
        for (i, (nm, dm, ky)) in [("spend.nf.nk", "ow", &k[..4]), ("spend.nf.rcm", "cm", &n[6..10]), ("spend.nf.bl", "pk", &b[4..])].into_iter().enumerate() { let ky = if on(nm) { dv(ky) } else { c.digest(&expand(dm, &q.hook).0) };
            let y = prf33_in(c, &ky, &ln, i as u8, 4); for i in 0..4 { ka[i].acc(&y[i]); } }
        let sn = prf33_in(c, &ka, &ln, 3, 12); com_in(c, "nf", "", &ln, A::W(&sn)) }; chk(c, "spend.nf", |c| c.eqd(&nf, &dv(nfa)));
        let (v, mode, amt) = (&n[1], &e[4], &e[5]); mask(c, "spend.v", v, V); mask(c, "spend.amt", amt, V); chk(c, "spend.mode", |c| c.enforce(mode.f(), mode.f(), mode.f())); zif(c, "spend.mint.v0", mode, v);
        let (l, nm) = (lt(c, v, amt), not(c, mode)); zif(c, "spend.amt.le", &nm, &l); let dd = sub(c, v, amt); let val = c.selk(mode, &dd, amt);
        let rt = climb_in(c, &lam, &s.path, p.depth()); chk(c, "member", |c| eq_if(c, &val, &rt, root));
        let (o, co) = hk_in(c, "cm", &[or_free("out.ver", &z, &q.hook), A::N(&[q.out.v]), or_free("out.rho", nfa, &q.out.rho), A::N(&xo.0), A::N(&q.out.pk)]); let co = com_in(c, "cm", ["com.o0", "com.o1"][j], &co, A::N(&xo.1)); chk(c, "out.cm", |c| c.eqd(&co, &dv(cma))); mask(c, "out.v", &o[1], V);
        let (g, ms) = hk_in(c, "msg", &[or_free("row.sh", sh, &q.hook), A::N(&q.sc)]); let g = &g[4..]; chk(c, "scope.keep", |c| eq_if(c, &open, g, &sc)); mask(c, "scope.sc.range", &g[0], SC); mask(c, "scope.cap.range", &g[1], V);
        let (lo, hi, dd, shut) = (andc(c, &g[0], 4095), andc(c, &g[0], 4095 << 12), andc(c, &g[0], 0xffff_ffff << 24), not(c, &open)); let sw = bit(c, "run.bit", q.sw); let ns = not(c, &sw);
        zif(c, "scope.lo", &shut, &lo.xor(&a)); zif(c, "scope.sw", &shut, &ns); let a12 = a.scale(1 << 12); let l = lt(c, &hi, &a12); zero(c, "scope.hi", &l); let l = lt(c, &dd, &dl); zero(c, "scope.deadline", &l); let l = lt(c, &dm, &dd); zero(c, "scope.deadline.max", &l);
        if j == 0 { let l = lt(c, &g[1], phi); zif(c, "scope.cap.phi", &first, &l); let l = lt(c, &o[1], &g[1]); zif(c, "scope.cap.v", &first, &l); }
        zif(c, "run.need", &sw, &need); chk(c, "run.pol", |c| eq_if(c, &ns, &pa, &pol)); need = c.selk(&sw, &need, &t.scale(1 << 8)); last = c.mulk(&ns, &last);
        let act = bit(c, "row.bit", r.act); let (ak, mut cur) = hk_in(c, "pl", &[A::N(&r.ak), A::N(&r.uw)]); let mp = c.digest(&r.msg); if on("row.vf") { sg.verify_in(c, &w.a[j].row.sig, &ak[..4], &mp); }
        chk(c, "row.msg", |c| eq_if(c, &act, &mp, &ms)); let mut ix = Kv::default();
        for l in 0..4 { let raw = r.raw.filter(|_| l == 3); let b = bit(c, "row.idx.bit", raw.map_or(r.idx >> l & 1, |x| x.0)); ix = ix.xor(&b.scale(1 << (16 + l))); let (k, lf) = (c.cd(&kdom(PN[l])), c.ck(prover::hash::LF));
            let m = raw.map_or(if b.v() == 1 { [r.path[l], base::val(&cur)] } else { [base::val(&cur), r.path[l]] }, |x| x.1); let e = c.ck(12).xor(&b.scale(60)); cur = c.compress(&z[0], &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(m[i / 4 - 1][i % 4]) }), Some((&cur, e))).1; } chk(c, "row.leaf", |c| eq_if(c, &act, &cur, kr));
        let l = ltc(c, &need, 1); zif(c, "row.need", &act, &l); let l = lt(c, &ix, &last); zif(c, "row.order", &act, &l); let nx = addc(c, &ix, 1 << 16); last = c.selk(&act, &last, &nx); need = sub(c, &need, &act.scale(1 << 8));
        open = lt(c, &a12, &hi); let shut = not(c, &open); zif(c, "close.need", &shut, &need); let st = sel(c, &open, &vec![Kv::default(); 7], &[g, &pa, &[last]].concat()); (sc, pol, last) = (st[..2].to_vec(), st[2..6].to_vec(), st[6].clone());
        let s1 = add(c, &u, &val); u = sub(c, &s1, &o[1]); mask(c, "bal.range", &u, !0 >> 1); }
    zif(c, "end.u", &end, &u.xor(&o)); zif(c, "end.open", &end, &open); chk(c, "end.zero", |c| eq_if(c, &end, &zd, &x[34..38]));
    let st = [&[u, sc[0].clone(), sc[1].clone(), open.xor(&need).xor(&last)][..], &pol].concat(); let lo = hk_in(c, "lk", &[A::N(&w.salt_out[..4 * KEYED as usize]), A::W(&st)]).1; let lo = com_in(c, "lk", "", &lo, A::N(&expand("lk", &w.salt_out).1)); chk(c, "end.link", |c| eq_if(c, &more, &lo, &x[34..38]));
    let (pre, out) = w.sim.unwrap_or(([0; 8], val(&d))); let sim = bit(c, "td.bit", hint("sim", &[w.sim.is_some() as u64])[0]); let ov = c.digest(&out); let ns = not(c, &sim); chk(c, "td.public", |c| eq_if(c, &ns, &ov, &d));
    let y = hk_in(c, "td", &[A::N(&pre)]).1; let td = c.cd(&p.td); chk(c, "td.preimage", |c| eq_if(c, &sim, &y, &td));
    for k in 0..4 { c.public(1 + k, &ov[k]); } (out, Link { salt: w.salt_out, u: st[0].v(), sc: [st[1].v(), st[2].v()], fl: st[3].v(), pol: val(&dv(&pol)) }) }
pub fn setup(p: &Params, sg: &Sigs, sh: &Shape) -> (Circuit, Count) { assert!(sh.lv[0].t < 64, "extraction beside honest proofs needs one more mask point"); let mut c = Cx::new(Mode::Setup, sh); c.id = 1; cell(&mut c, p, sg, &Wit::default()); failed(); let n = c.n.clone(); (c.finish().1.unwrap(), n) }
/// Evaluates every constraint without proving; Err names those that fail.
pub fn check(p: &Params, sg: &Sigs, w: &Wit) -> Result<Dg, Vec<&'static str>> { failed(); let mut c = Cx::native(); let d = cell(&mut c, p, sg, w).0; let f = failed(); if c.ok { Ok(d) } else { Err(f) } }
/// The state a cell hands on (no validity implied).
pub fn state_out(p: &Params, w: &Wit) -> Link { let l = cell(&mut Cx::native(), &Params { dblk: 0, depo: 0, dglo: 0, ..p.clone() }, &Sigs::Ideal, w).1; failed(); l }
