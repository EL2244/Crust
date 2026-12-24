//! The cell relation of Section 3. It follows cell::relation::cell line by line, under the same names for the checks.
//! What differs is marked "named": four digests in the statement, the choice (c, j), the quick bit, and no deadline.
use base::*;
use cell::{objects::*, relation::Act, signature::Sigs};
use prover::circuit::*;

/// Word 0 of the statement, which separates it from the statement of the deadline rule.
pub const KIND_NAMED: u64 = 2;
const V: u64 = VMAX - 1;
/// A scope word holds lo and hi, 12 bits each.
const SC: u64 = (1 << 24) - 1;

/// The statement: that of the deadline rule, with d_0, ..., d_3 in place of the sighash. The field x.sh is not read.
#[derive(Clone, Copy, Default)]
pub struct Named { pub x: Stmt, pub d: [Dg; 4] }
impl Named {
    pub fn words(&self) -> Vec<u64> { let w = self.x.words(); [&[KIND_NAMED | self.x.alg << 8][..], &w[1..10], &self.d.concat(), &w[14..]].concat() }
    pub fn digest(&self) -> Dg { hk("stmt", &self.words()) }
}

/// The flag word of a link is o + 2 omega + 2^8 nu + 2^16 lambda. The choices (c, j) are words, so that tests can feed values other than bits.
#[derive(Clone, Default)]
pub struct Wit { pub x: Named, pub lin: Link, pub salt_out: Dg, pub a: [Act; 2], pub pick: [(u64, u64); 2], pub sim: Option<([u64; 8], Dg)> }

fn dv(w: &[Kv]) -> Dv { std::array::from_fn(|i| w[i].clone()) }
fn zif(c: &mut Cx, n: &'static str, g: &Kv, x: &Kv) { chk(c, n, |c| c.enforce(g.f(), x.f(), &Fv::default())); }
fn zero(c: &mut Cx, n: &'static str, x: &Kv) { chk(c, n, |c| c.eqk(x, &Kv::default())); }
fn mask(c: &mut Cx, n: &'static str, v: &Kv, m: u64) { let e = andc(c, v, !m); zero(c, n, &e); }
fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.alu(x, y, &Kv::default()).0 }
fn addc(c: &mut Cx, x: &Kv, y: u64) -> Kv { let y = c.ck(y); add(c, x, &y) }
fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { let (f, one) = (c.ck(!0), c.ck(1)); c.alu(x, &y.xor(&f), &one).0 }
fn lt(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.less(&[x.clone()], &[y.clone()]) }
fn ltc(c: &mut Cx, x: &Kv, y: u64) -> Kv { let y = c.ck(y); lt(c, x, &y) }
fn below(c: &mut Cx, n: &'static str, x: &Kv, y: u64) { let l = ltc(c, x, y); let l = not(c, &l); zero(c, n, &l); }
fn or_free<'a>(n: &'static str, w: &'a [Kv], f: &'a [u64]) -> A<'a> { if on(n) { A::W(w) } else { A::N(&f[..w.len()]) } }

/// What rules S, S2 and O leave for the others: the policy, its threshold and key root, the input's value and the output's value.
struct Opened { pol: Dv, t: Kv, kr: Vec<Kv>, vin: Kv, vout: Kv }

/// Rules S, S2 and O, unchanged.
fn open_action(c: &mut Cx, p: &Params, q: &Act, j: usize, nfa: &[Kv], cma: &[Kv], root: &[Kv]) -> Opened {
    let (z, alg, s) = ([Kv::default()], [c.ck(p.alg)], &q.inp);
    let (pw, pa) = hk_in(c, "pol", &[or_free("spend.alg", &alg, &q.hook), A::N(&[s.t]), A::N(&s.kr)]);
    let l = ltc(c, &pw[1], 1); zero(c, "spend.t.min", &l); mask(c, "spend.t.max", &pw[1], 15);
    let [xn, xb, xr, xo] = [("ow", &s.nk), ("pk", &s.bl), ("cm", &s.rcm), ("cm", &q.out.rcm)].map(|x| expand(x.0, x.1));
    let (k, ow) = hk_in(c, "ow", &[A::N(&xn.0), or_free("spend.pol", &pa, &q.hook)]); let ow = com_in(c, "ow", "", &ow, A::N(&xn.1));
    let (b, pk) = hk_in(c, "pk", &[or_free("spend.ow", &ow, &q.hook), A::N(&xb.0)]); let pk = com_in(c, "pk", "", &pk, A::N(&xb.1));
    let (n, cm) = hk_in(c, "cm", &[or_free("spend.ver", &z, &q.hook), A::N(&[s.v]), A::N(&s.rho), A::N(&xr.0), or_free("spend.pk", &pk, &q.hook)]); let cm = com_in(c, "cm", "", &cm, A::N(&xr.1));
    let (e, lam) = hk_in(c, "leaf", &[or_free("spend.cm", &cm, &q.hook), A::N(&s.meta.words())]);
    let ln = if on("spend.nf.lam") { lam.clone() } else { c.digest(&q.hook) };
    let mut ka: Vec<Kv> = vec![Kv::default(); 4];
    for (i, (nm, dm, ky)) in [("spend.nf.nk", "ow", &k[..4]), ("spend.nf.rcm", "cm", &n[6..10]), ("spend.nf.bl", "pk", &b[4..])].into_iter().enumerate() {
        let ky = if on(nm) { dv(ky) } else { c.digest(&expand(dm, &q.hook).0) };
        let y = prf33_in(c, &ky, &ln, i as u8, 4); for i in 0..4 { ka[i].acc(&y[i]); }
    }
    let sn = prf33_in(c, &ka, &ln, 3, 12); let nf = com_in(c, "nf", "", &ln, A::W(&sn)); chk(c, "spend.nf", |c| c.eqd(&nf, &dv(nfa)));
    let (v, mode, amt) = (&n[1], &e[4], &e[5]);
    mask(c, "spend.v", v, V); mask(c, "spend.amt", amt, V); chk(c, "spend.mode", |c| c.enforce(mode.f(), mode.f(), mode.f())); zif(c, "spend.mint.v0", mode, v);
    let (l, nm) = (lt(c, v, amt), not(c, mode)); zif(c, "spend.amt.le", &nm, &l); let dd = sub(c, v, amt); let vin = c.selk(mode, &dd, amt);
    let rt = climb_in(c, &lam, &s.path, p.depth()); chk(c, "member", |c| eq_if(c, &vin, &rt, root));
    let (o, co) = hk_in(c, "cm", &[or_free("out.ver", &z, &q.hook), A::N(&[q.out.v]), or_free("out.rho", nfa, &q.out.rho), A::N(&xo.0), A::N(&q.out.pk)]);
    let co = com_in(c, "cm", ["com.o0", "com.o1"][j], &co, A::N(&xo.1)); chk(c, "out.cm", |c| c.eqd(&co, &dv(cma))); mask(c, "out.v", &o[1], V);
    Opened { pol: pa, t: pw[1].clone(), kr: pw[2..].to_vec(), vin, vout: o[1].clone() }
}

/// Returns the published digest and the state after action 1.
pub fn cell(c: &mut Cx, p: &Params, sg: &Sigs, w: &Wit) -> (Dg, Link) {
    let zd = c.cd(&Z);
    // named: 52 words in place of 40. The height h (word 3) is bound by the hash and read by no rule.
    let (xw, kind) = (w.x.words(), [c.ck(KIND_NAMED | p.alg << 8)]);
    let (x, d) = hk_in(c, "stmt", &[or_free("x.kind", &kind, &xw), A::N(&xw[1..])]);
    let (i, m, phi, pb, root, ds) = (&x[1], &x[2], &x[4], &x[5], &x[6..10], &x[10..26]);
    let (nfs, cms, lk_in, lk_out) = (&x[26..34], &x[34..42], &x[42..46], &x[46..50]);
    let l = lt(c, i, m); let l = not(c, &l); zero(c, "x.i", &l); below(c, "x.m", m, 2049); mask(c, "x.phi", phi, V); let y = addc(c, pb, V); below(c, "x.pub", &y, 2 * V + 1);
    let first = ltc(c, i, 1); let i1 = addc(c, i, 1); let more = lt(c, &i1, m); let (later, end) = (not(c, &first), not(c, &more));
    // the incoming state
    let (l, lk) = hk_in(c, "lk", &[A::N(&w.lin.words()[4..])]); let lk = com_in(c, "lk", "", &lk, A::N(&expand("lk", &w.lin.salt).1));
    chk(c, "in.open", |c| eq_if(c, &later, &lk, lk_in)); chk(c, "in.zero", |c| eq_if(c, &first, &zd, lk_in));
    let off = c.ck(OFF); let u0 = sub(c, &off, pb); zif(c, "in.u", &first, &u0.xor(&l[0])); chk(c, "in.rest", |c| eq_if(c, &first, &l[1..], &vec![Kv::default(); 7]));
    mask(c, "in.u.range", &l[0], !0 >> 1); mask(c, "in.sc.range", &l[1], SC); mask(c, "in.cap.range", &l[2], V);
    // nu and lambda are kept shifted by 8 and 16 bits, omega by 1 and hi by 12
    let (mut u, mut sc, mut pol) = (l[0].clone(), l[1..3].to_vec(), l[4..].to_vec());
    let (mut open, mut need, mut last) = (andc(c, &l[3], 1), andc(c, &l[3], 255 << 8), andc(c, &l[3], 255 << 16));
    let mut quick = andc(c, &l[3], 2); // named
    zero(c, "in.flags", &l[3].xor(&open).xor(&quick).xor(&need).xor(&last));
    for j in 0..2 {
        let (q, r) = (&w.a[j], &w.a[j].row); let a = i.scale(2).xor(&c.ck(j as u64));
        let s = open_action(c, p, q, j, &nfs[4 * j..4 * j + 4], &cms[4 * j..4 * j + 4], root);
        // named: the message is on d_{2c+j}
        let (cl, pj) = (bit(c, "pick.c.bit", w.pick[j].0), bit(c, "pick.j.bit", w.pick[j].1));
        let (dq, dl) = (sel(c, &pj, &ds[..4], &ds[4..8]), sel(c, &pj, &ds[8..12], &ds[12..])); let dk = sel(c, &cl, &dq, &dl);
        let (g, ms) = hk_in(c, "msg", &[or_free("row.sh", &dk, &q.hook), A::N(&q.sc)]); let g = &g[4..];
        // A1
        chk(c, "scope.keep", |c| eq_if(c, &open, g, &sc)); mask(c, "scope.sc.range", &g[0], SC); mask(c, "scope.cap.range", &g[1], V);
        let (lo, hi, shut) = (andc(c, &g[0], 4095), andc(c, &g[0], 4095 << 12), not(c, &open)); let sw = bit(c, "run.bit", q.sw); let ns = not(c, &sw);
        zif(c, "scope.lo", &shut, &lo.xor(&a)); zif(c, "scope.sw", &shut, &ns); let a12 = a.scale(1 << 12); let l = lt(c, &hi, &a12); zero(c, "scope.hi", &l);
        if j == 0 { let l = lt(c, &g[1], phi); zif(c, "scope.cap.phi", &first, &l); let l = lt(c, &s.vout, &g[1]); zif(c, "scope.cap.v", &first, &l); }
        // A2
        zif(c, "run.need", &sw, &need); chk(c, "run.pol", |c| eq_if(c, &ns, &s.pol, &pol)); need = c.selk(&sw, &need, &s.t.scale(1 << 8)); last = c.mulk(&ns, &last);
        zif(c, "run.quick", &sw, &quick); let two = c.ck(2); quick = c.selk(&sw, &quick, &two); // named
        // A3
        let act = bit(c, "row.bit", r.act); let (ak, mut cur) = hk_in(c, "pl", &[A::N(&r.ak), A::N(&r.uw)]); let mp = c.digest(&r.msg);
        if on("row.vf") { sg.verify_in(c, &r.sig, &ak[..4], &mp); }
        chk(c, "row.msg", |c| eq_if(c, &act, &mp, &ms));
        let mut ix = Kv::default();
        for l in 0..4 {
            let b = bit(c, "row.idx.bit", r.idx >> l & 1); ix = ix.xor(&b.scale(1 << (16 + l))); let (k, lf) = (c.cd(&kdom(PN[l])), c.ck(prover::hash::LF));
            let m = if b.v() == 1 { [r.path[l], base::val(&cur)] } else { [base::val(&cur), r.path[l]] }; let e = c.ck(12).xor(&b.scale(60));
            cur = c.compress(&Kv::default(), &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(m[i / 4 - 1][i % 4]) }), Some((&cur, e))).1;
        }
        chk(c, "row.leaf", |c| eq_if(c, &act, &cur, &s.kr));
        let l = ltc(c, &need, 1); zif(c, "row.need", &act, &l); let l = lt(c, &ix, &last); zif(c, "row.order", &act, &l);
        let nx = addc(c, &ix, 1 << 16); last = c.selk(&act, &last, &nx); need = sub(c, &need, &act.scale(1 << 8));
        let kept = c.mulk(&cl, &quick); quick = c.selk(&act, &quick, &kept); // named: omega := c omega at an active check
        // A4
        open = lt(c, &a12, &hi); let shut = not(c, &open); zif(c, "close.need", &shut, &need);
        zif(c, "close.quick", &shut, &quick); // named
        let st = sel(c, &open, &vec![Kv::default(); 7], &[g, &s.pol, &[last]].concat()); (sc, pol, last) = (st[..2].to_vec(), st[2..6].to_vec(), st[6].clone());
        // B
        let s1 = add(c, &u, &s.vin); u = sub(c, &s1, &s.vout); mask(c, "bal.range", &u, !0 >> 1);
    }
    zif(c, "end.u", &end, &u.xor(&off)); zif(c, "end.open", &end, &open); chk(c, "end.zero", |c| eq_if(c, &end, &zd, lk_out));
    let st = [&[u, sc[0].clone(), sc[1].clone(), open.xor(&quick).xor(&need).xor(&last)][..], &pol].concat();
    let lo = hk_in(c, "lk", &[A::W(&st)]).1; let lo = com_in(c, "lk", "", &lo, A::N(&expand("lk", &w.salt_out).1)); chk(c, "end.link", |c| eq_if(c, &more, &lo, lk_out));
    // the simulation branch, unchanged
    let (pre, out) = w.sim.unwrap_or(([0; 8], val(&d))); let sim = bit(c, "td.bit", w.sim.is_some() as u64); let ov = c.digest(&out); let ns = not(c, &sim); chk(c, "td.public", |c| eq_if(c, &ns, &ov, &d));
    let y = hk_in(c, "td", &[A::N(&pre)]).1; let td = c.cd(&p.td); chk(c, "td.preimage", |c| eq_if(c, &sim, &y, &td));
    for k in 0..4 { c.public(1 + k, &ov[k]); }
    (out, Link { salt: w.salt_out, u: st[0].v(), sc: [st[1].v(), st[2].v()], fl: st[3].v(), pol: val(&dv(&pol)) })
}

pub fn setup(p: &Params, sg: &Sigs, sh: &Shape) -> (Circuit, Count) { assert!(sh.lv[0].t < 64, "extraction beside honest proofs needs one more mask point"); let mut c = Cx::new(Mode::Setup, sh); c.id = 1; cell(&mut c, p, sg, &Wit::default()); failed(); let n = c.n.clone(); (c.finish().1.unwrap(), n) }
/// Evaluates every constraint without proving; Err names those that fail.
pub fn check(p: &Params, sg: &Sigs, w: &Wit) -> Result<Dg, Vec<&'static str>> { failed(); let mut c = Cx::native(); let d = cell(&mut c, p, sg, w).0; let f = failed(); if c.ok { Ok(d) } else { Err(f) } }
/// The state that a cell hands on (no validity implied).
pub fn state_out(p: &Params, w: &Wit) -> Link { let l = cell(&mut Cx::native(), &Params { dblk: 0, depo: 0, dglo: 0, ..p.clone() }, &Sigs::Ideal, w).1; failed(); l }
/// A proof for w, also when w does not satisfy the circuit (the verifier must then refuse it). The coins come from seed alone, which suits tests only.
pub fn prove(p: &Params, sg: &Sigs, ci: &Circuit, w: &Wit, seed: &Dg) -> Option<([u64; 8], Vec<u64>)> {
    (0..8).find_map(|i| {
        let mut c = Cx::new(Mode::Witness, &ci.sh); c.id = ci.id; cell(&mut c, p, sg, w); failed();
        let (ok, wt) = (c.ok, c.finish().0); let (x, s) = (wt.x, h2("named.coin", &bytes(&[*seed, ci.vk, [i, 0, 0, 0]].concat())));
        if ok { prover::prove::prove(ci, &ci.vk, wt, &s, false) } else { prover::prove::prove_dbg(ci, &ci.vk, wt, &s, false, &mut Default::default()) }.map(|q| (x, q))
    })
}
