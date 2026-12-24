//! The cell relation in the keyed-data mode, with the opt-in bit: the common rules, the inline checks and the check of a certificate.
use crate::{approval, merge::*, registry::*, sig, sig::*};
use base::*;
use prover::circuit::*;

pub const VMAX: u64 = 1 << 51;
pub const OFFSET: u64 = 1 << 62;
pub const DEPTH: usize = 30;
const D_NOTE: u64 = 50;
const V: u64 = VMAX - 1;
const SC: u64 = (1 << 56) - 1;
const NODE: [&str; 4] = ["pn0", "pn1", "pn2", "pn3"];
/// The id in the tweaks of a cell's accumulation calls. No circuit has it.
pub const CELL_ID: usize = 16;

/// The opening of a policy.
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Policy {
    pub alg: u64,
    pub opt: u64,
    pub t: u64,
    pub root: Dg,
}
impl Policy {
    pub fn words(&self) -> Vec<u64> {
        [&[self.alg, self.opt, self.t][..], &self.root].concat()
    }
    pub fn hash(&self) -> Dg {
        hk("pol", &self.words())
    }
}
pub fn key_leaf(ak: &Dg, uw: &Dg) -> Dg {
    hk("pl", &[*ak, *uw].concat())
}
pub fn key_levels(leaves: &[Dg]) -> Vec<Vec<Dg>> {
    let mut v = vec![leaves.to_vec()];
    (0..4).for_each(|l| v.push(v[l].chunks(2).map(|c| hk(NODE[l], &c.concat())).collect()));
    v
}
pub fn note_node(level: usize, c: &[Dg]) -> Dg {
    h3(app(D_NOTE, level as u64 + 1), &c[0], &c[1], &c[2])
}
#[derive(Clone, Copy, Default)]
pub struct Note {
    pub v: u64,
    pub rho: Dg,
    pub rcm: Dg,
    pub pk: Dg,
}
impl Note {
    pub fn cm(&self) -> Dg {
        hk("cm", &[&[0, self.v][..], &self.rho, &self.rcm, &self.pk].concat())
    }
}
#[derive(Clone, Default)]
pub struct Spend {
    pub policy: Policy,
    pub nk: Dg,
    pub bl: Dg,
    pub v: u64,
    pub rho: Dg,
    pub rcm: Dg,
    pub meta: [u64; 4],
    pub path: Path,
}
impl Spend {
    pub fn leaf(&self) -> Dg {
        let pk = hk("pk", &[hk("ow", &[self.nk, self.policy.hash()].concat()), self.bl].concat());
        hk("leaf", &[Note { v: self.v, rho: self.rho, rcm: self.rcm, pk }.cm(), self.meta].concat())
    }
    pub fn nf(&self) -> Dg {
        hk("nf", &[self.nk, self.rcm, self.leaf(), self.bl].concat())
    }
}
pub fn message(sh: &Dg, scope: &[u64; 2]) -> Dg {
    hk("msg", &[&sh[..], scope].concat())
}
/// One signature check: active or not, with a leaf index, a path and a signature.
#[derive(Clone, Default)]
pub struct Row {
    pub act: u64,
    pub idx: u64,
    pub path: [Dg; 4],
    pub ak: Dg,
    pub uw: Dg,
    pub msg: Dg,
    pub scheme: usize,
    pub sig: Sig,
    /// for an attack: the word in place of the last index bit, and the children of the root
    pub raw: Option<(u64, [Dg; 2])>,
}
impl Row {
    pub fn idle(scheme: usize) -> Row {
        Row { ak: filler(scheme).0, sig: filler(scheme).1.clone(), scheme, ..Default::default() }
    }
}
/// rows are the inline checks, and e says that the certificate covers this action's run.
#[derive(Clone, Default)]
pub struct Action {
    pub inp: Spend,
    pub out: Note,
    pub scope: [u64; 2],
    pub sw: u64,
    pub rows: Vec<Row>,
    pub e: u64,
}
/// The state between cells; flags = open + 2^8 need + 2^16 last.
#[derive(Clone, Copy, Default)]
pub struct Link {
    pub salt: Dg,
    pub u: u64,
    pub scope: [u64; 2],
    pub flags: u64,
    pub pol: Dg,
}
impl Link {
    pub fn words(&self) -> Vec<u64> {
        [self.salt, [self.u, self.scope[0], self.scope[1], self.flags], self.pol].concat()
    }
    pub fn hash(&self) -> Dg {
        hk("lk", &self.words())
    }
}
#[derive(Clone, Copy, Default)]
pub struct Statement {
    pub i: u64,
    pub m: u64,
    pub h: u64,
    pub fee: u64,
    pub public: i64,
    pub root: Dg,
    pub sh: Dg,
    pub nf: [Dg; 2],
    pub cm: [Dg; 2],
    pub lk: [Dg; 2],
    pub salt: [u64; 2],
}
impl Statement {
    pub fn words(&self) -> Vec<u64> {
        [&[1, self.i, self.m, self.h, self.fee, self.public as u64][..], &self.root, &self.sh, &self.nf.concat(), &self.cm.concat(), &self.lk.concat(), &self.salt].concat()
    }
    pub fn digest(&self) -> Dg {
        hchain("stmt", D_STMT, &self.words())
    }
}
/// A wrap, with the messages of the cell's accumulation and its output (r, y).
#[derive(Clone, Default)]
pub struct Certificate {
    pub wrap: Proof,
    pub messages: Vec<u64>,
    pub out: Vec<u64>,
}
#[derive(Clone, Default)]
pub struct Wit {
    pub x: Statement,
    pub lin: Link,
    pub salt_out: Dg,
    pub a: [Action; 2],
    pub cert: Certificate,
    /// the trapdoor branch, after Feige, Lapidot and Shamir: a preimage of the target, and the digest to publish
    pub sim: Option<([u64; 12], Dg)>,
}

/// What the common rules hand to the approval rules of one action. need and last are shifted by 8 and 16 bits.
pub struct Port {
    alg: Kv,
    opt: Kv,
    pol: Dv,
    root: Vec<Kv>,
    msg: Dv,
    before: [Kv; 2],
    after: [Kv; 2],
}

pub fn dv(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
pub fn zero_if(c: &mut Cx, n: &'static str, g: &Kv, x: &Kv) {
    chk(c, n, |c| c.enforce(g.f(), x.f(), &Fv::default()));
}
fn zero(c: &mut Cx, n: &'static str, x: &Kv) {
    chk(c, n, |c| c.eqk(x, &Kv::default()));
}
fn mask(c: &mut Cx, n: &'static str, v: &Kv, m: u64) {
    let e = andc(c, v, !m);
    zero(c, n, &e);
}
pub fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.alu(x, y, &Kv::default()).0
}
pub fn addc(c: &mut Cx, x: &Kv, y: u64) -> Kv {
    let y = c.ck(y);
    add(c, x, &y)
}
fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    let (f, one) = (c.ck(!0), c.ck(1));
    c.alu(x, &y.xor(&f), &one).0
}
pub fn lt(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.less(&[x.clone()], &[y.clone()])
}
fn ltc(c: &mut Cx, x: &Kv, y: u64) -> Kv {
    let y = c.ck(y);
    lt(c, x, &y)
}
fn require_lt(c: &mut Cx, n: &'static str, x: &Kv, y: &Kv) {
    let l = lt(c, x, y);
    let l = not(c, &l);
    zero(c, n, &l);
}

/// The counters (need, last) that an action's approvals leave.
fn counters(q: &Action, need: u64, last: u64) -> [u64; 2] {
    let f = |s: [u64; 2], r: &Row| if r.act == 1 { [s[0].wrapping_sub(1 << 8), (r.idx + 1) << 16] } else { s };
    q.rows.iter().fold([if q.e == 1 { 0 } else { need }, last], f)
}

/// The rules Com: statement, links, notes, scopes, runs and balance. target is the trapdoor's target, zero outside tests.
pub fn common(c: &mut Cx, w: &Wit, target: &Dg) -> (Vec<Port>, Link) {
    let (z, zd) = ([Kv::default()], c.cd(&Z));
    let kind = [c.ck(1)];
    let (x, d) = hchain_in(c, "stmt", D_STMT, &[A::W(&kind), A::N(&w.x.words()[1..])]);
    let (i, m, h, fee, public, root, sh) = (&x[1], &x[2], &x[3], &x[4], &x[5], &x[6..10], &x[10..14]);
    require_lt(c, "x.i", i, m);
    let (k, y) = ([2049, (1 << 32) - 64, 2 * V + 1].map(|v| c.ck(v)), addc(c, public, V));
    require_lt(c, "x.m", m, &k[0]);
    require_lt(c, "x.h", h, &k[1]);
    require_lt(c, "x.pub", &y, &k[2]);
    mask(c, "x.fee", fee, V);
    let (first, i1) = (ltc(c, i, 1), addc(c, i, 1));
    let more = lt(c, &i1, m);
    let (later, end) = (not(c, &first), not(c, &more));
    let (soon, late) = (addc(c, h, 64).scale(1 << 24), addc(c, h, 1216).scale(1 << 24));

    let (l, lk) = hk_in(c, "lk", &[A::N(&w.lin.words())]);
    chk(c, "in.open", |c| eq_if(c, &later, &lk, &x[30..34]));
    chk(c, "in.zero", |c| eq_if(c, &first, &zd, &x[30..34]));
    let o = c.ck(OFFSET);
    let u0 = sub(c, &o, public);
    zero_if(c, "in.u", &first, &u0.xor(&l[4]));
    chk(c, "in.rest", |c| eq_if(c, &first, &l[5..], &vec![Kv::default(); 7]));
    mask(c, "in.u.range", &l[4], !0 >> 1);
    mask(c, "in.sc.range", &l[5], SC);
    mask(c, "in.cap.range", &l[6], V);
    let (mut u, mut sc, mut pol) = (l[4].clone(), l[5..7].to_vec(), l[8..].to_vec());
    let (mut open, mut need, mut last) = (andc(c, &l[7], 1), andc(c, &l[7], 255 << 8), andc(c, &l[7], 255 << 16));
    zero(c, "in.flags", &l[7].xor(&open).xor(&need).xor(&last));

    let mut ports = vec![];
    for j in 0..2 {
        let (q, nfa, cma) = (&w.a[j], &x[14 + 4 * j..18 + 4 * j], &x[22 + 4 * j..26 + 4 * j]);
        let (s, a) = (&q.inp, i.scale(2).xor(&c.ck(j as u64)));
        // S1, S2 and O
        let (pw, pa) = hk_in(c, "pol", &[A::N(&s.policy.words())]);
        let t = &pw[2];
        chk(c, "spend.opt", |c| c.enforce(pw[1].f(), pw[1].f(), pw[1].f()));
        let l = ltc(c, t, 1);
        zero(c, "spend.t.min", &l);
        mask(c, "spend.t.max", t, 15);
        let (k, ow) = hk_in(c, "ow", &[A::N(&s.nk), A::W(&pa)]);
        let (b, pk) = hk_in(c, "pk", &[A::W(&ow), A::N(&s.bl)]);
        let (n, cm) = hk_in(c, "cm", &[A::W(&z), A::N(&[s.v]), A::N(&s.rho), A::N(&s.rcm), A::W(&pk)]);
        let (e, leaf) = hk_in(c, "leaf", &[A::W(&cm), A::N(&s.meta)]);
        let nf = hk_in(c, "nf", &[A::W(&k[..4]), A::W(&n[6..10]), A::W(&leaf), A::W(&b[4..])]).1;
        chk(c, "spend.nf", |c| c.eqd(&nf, &dv(nfa)));
        let (v, mode, amt) = (&n[1], &e[4], &e[5]);
        mask(c, "spend.v", v, V);
        mask(c, "spend.amt", amt, V);
        chk(c, "spend.mode", |c| c.enforce(mode.f(), mode.f(), mode.f()));
        zero_if(c, "spend.mint", mode, v);
        let (l, plain) = (lt(c, v, amt), not(c, mode));
        zero_if(c, "spend.amt.le", &plain, &l);
        let dd = sub(c, v, amt);
        let val = c.selk(mode, &dd, amt);
        let rt = climb_in(c, D_NOTE, &leaf, &s.path, DEPTH);
        chk(c, "member", |c| eq_if(c, &val, &rt, root));
        let (o, co) = hk_in(c, "cm", &[A::W(&z), A::N(&[q.out.v]), A::W(nfa), A::N(&q.out.rcm), A::N(&q.out.pk)]);
        chk(c, "out.cm", |c| c.eqd(&co, &dv(cma)));
        mask(c, "out.v", &o[1], V);
        // A1 and A2
        let (g, msg) = hk_in(c, "msg", &[A::W(sh), A::N(&q.scope)]);
        let g = &g[4..];
        chk(c, "scope.keep", |c| eq_if(c, &open, g, &sc));
        mask(c, "scope.range", &g[0], SC);
        mask(c, "scope.cap.range", &g[1], V);
        let (lo, hi, dl, shut) = (andc(c, &g[0], 4095), andc(c, &g[0], 4095 << 12), andc(c, &g[0], 0xffff_ffff << 24), not(c, &open));
        let sw = bit(c, "run.bit", q.sw);
        let (keep, a12) = (not(c, &sw), a.scale(1 << 12));
        zero_if(c, "scope.lo", &shut, &lo.xor(&a));
        zero_if(c, "scope.sw", &shut, &keep);
        for (n, x, y) in [("scope.hi", &hi, &a12), ("scope.deadline", &dl, &soon), ("scope.deadline.max", &late, &dl)] {
            let l = lt(c, x, y);
            zero(c, n, &l);
        }
        if j == 0 {
            for (n, x, y) in [("scope.cap.fee", &g[1], fee), ("scope.cap.v", &o[1], &g[1])] {
                let l = lt(c, x, y);
                zero_if(c, n, &first, &l);
            }
        }
        zero_if(c, "run.need", &sw, &need);
        chk(c, "run.pol", |c| eq_if(c, &keep, &pa, &pol));
        let before = [c.selk(&sw, &need, &t.scale(1 << 8)), c.mulk(&keep, &last)];
        // The approval rules, which differ between members, tie these two words to the counters before.
        let after = hint("after", &counters(q, before[0].v(), before[1].v()));
        let after = [c.word(after[0]), c.word(after[1])];
        (need, last) = (after[0].clone(), after[1].clone());
        ports.push(Port { alg: pw[0].clone(), opt: pw[1].clone(), pol: pa.clone(), root: pw[3..].to_vec(), msg, before, after });
        // A4 and B
        open = lt(c, &a12, &hi);
        let shut = not(c, &open);
        zero_if(c, "close.need", &shut, &need);
        let st = sel(c, &open, &vec![Kv::default(); 7], &[g, &pa, &[last]].concat());
        (sc, pol, last) = (st[..2].to_vec(), st[2..6].to_vec(), st[6].clone());
        let s1 = add(c, &u, &val);
        u = sub(c, &s1, &o[1]);
        mask(c, "bal.range", &u, !0 >> 1);
    }
    zero_if(c, "end.u", &end, &u.xor(&o));
    zero_if(c, "end.open", &end, &open);
    chk(c, "end.zero", |c| eq_if(c, &end, &zd, &x[34..38]));
    let st = [&[u, sc[0].clone(), sc[1].clone(), open.xor(&need).xor(&last)][..], &pol].concat();
    let lo = hk_in(c, "lk", &[A::N(&w.salt_out), A::W(&st)]).1;
    chk(c, "end.link", |c| eq_if(c, &more, &lo, &x[34..38]));
    let (pre, out) = w.sim.unwrap_or(([0; 12], val(&d)));
    c.publish_or_preimage(&out, &d, pre, target);
    (ports, Link { salt: w.salt_out, u: st[0].v(), scope: [st[1].v(), st[2].v()], flags: st[3].v(), pol: val(&dv(&pol)) })
}

/// Which verifiers a signature check holds.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Schemes {
    One(usize),
    Both,
}
/// The wires of a signature check: message, leaf index, root of the key path, and the bit that names the scheme when both are inline.
pub struct Checked {
    pub msg: Dv,
    pub idx: Kv,
    pub root: Dv,
    pub scheme: Kv,
}
/// A valid signature under a key, and a path from that key's leaf.
pub fn signature(c: &mut Cx, s: Schemes, r: &Row) -> Checked {
    let run = |c: &mut Cx, k: usize, r: &Row| {
        let (ak, m) = (c.digest(&r.ak), c.digest(&r.msg));
        sig::verify_in(c, k, &ak, &m, &r.sig);
        (ak, m)
    };
    let (ak, msg, scheme) = match s {
        Schemes::One(k) => {
            let (ak, m) = run(c, k, r);
            (ak, m, Kv::default())
        }
        Schemes::Both => {
            let [p, q] = [0, 1].map(|k| if k == r.scheme { run(c, k, r) } else { run(c, k, &Row::idle(k)) });
            let b = bit(c, "row.scheme", r.scheme as u64);
            (seld(c, &b, &p.0, &q.0), seld(c, &b, &p.1, &q.1), b)
        }
    };
    let (mut root, mut idx) = (hk_in(c, "pl", &[A::W(&ak), A::N(&r.uw)]).1, Kv::default());
    for l in 0..4 {
        let raw = r.raw.filter(|_| l == 3);
        let b = bit(c, "row.idx.bit", raw.map_or(r.idx >> l & 1, |x| x.0));
        idx = idx.xor(&b.scale(1 << l));
        let (k, lf, e) = (c.cd(&kdom(NODE[l])), c.ck(prover::hash::LF), c.ck(12).xor(&b.scale(60)));
        let m = raw.map_or(if b.v() == 1 { [r.path[l], val(&root)] } else { [val(&root), r.path[l]] }, |x| x.1);
        root = c.compress(&Kv::default(), &lf, &std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(m[i / 4 - 1][i % 4]) }), Some((&root, e))).1;
    }
    Checked { msg, idx, root, scheme }
}
/// The word that names the scheme of a check: a constant, or 1 + (1 + X) b.
pub fn alg_word(c: &Cx, s: Schemes, b: &Kv) -> Kv {
    match s {
        Schemes::One(k) => c.ck(ALG[k]),
        Schemes::Both => c.ck(ALG[0]).xor(&b.scale(ALG[0] ^ ALG[1])),
    }
}

/// Rule A3, n times for one action. Check number k runs in copy first + k, if the circuit repeats one check.
pub fn inline(c: &mut Cx, s: Schemes, n: usize, first: usize, p: &Port, q: &Action) {
    let [mut need, mut last] = p.before.clone();
    for k in 0..n {
        let r = q.rows.get(k).cloned().unwrap_or_default();
        let g = c.copy(first + k, |c| signature(c, s, &r));
        let word = alg_word(c, s, &g.scheme);
        zero(c, "tie", &word.xor(&p.alg));
        let act = bit(c, "row.bit", r.act);
        chk(c, "row.msg", |c| eq_if(c, &act, &g.msg, &p.msg));
        chk(c, "row.leaf", |c| eq_if(c, &act, &g.root, &p.root));
        let (l, ix) = (ltc(c, &need, 1), g.idx.scale(1 << 16));
        zero_if(c, "row.need", &act, &l);
        let l = lt(c, &ix, &last);
        zero_if(c, "row.order", &act, &l);
        let next = addc(c, &ix, 1 << 16);
        last = c.selk(&act, &last, &next);
        need = sub(c, &need, &act.scale(1 << 8));
    }
    zero(c, "row.after", &need.xor(&p.after[0]));
    zero(c, "row.after", &last.xor(&p.after[1]));
}

/// A merge proof's checks on the wrap, for the approval statement a. Returns the output accumulator.
pub fn check_wrap(c: &mut Cx, small: &Registry, a: &Dv, wrap: &Proof, ms: &mut Messages) -> Vec<Kv> {
    let (d, key, one) = (small.node(approval::WRAP).dims, c.cd(&small.key), c.ck(1));
    let (stmt, mut cl, mut bind) = (merged_statement(c, approval::WRAP, a), vec![], vec![]);
    merge_child(c, small, approval::WRAP, d, &key, &stmt, &one, wrap, 0, &mut cl, &mut bind);
    fold_claims(c, CELL_ID, &key, d, ms, &cl, &bind)
}

/// The rules of the member with a child. gate holds the words of r and y.
pub fn child(c: &mut Cx, s: Schemes, small: &Registry, ports: &[Port], gate: &[Kv], w: &Wit) {
    let (mut sides, mut flags, zd) = (vec![], Kv::default(), c.cd(&Z));
    for (j, p) in ports.iter().enumerate() {
        let b = if s == Schemes::Both { bit(c, "child.alg", (p.alg.v() == ALG[1]) as u64) } else { Kv::default() };
        let word = alg_word(c, s, &b);
        zero(c, "child.alg", &word.xor(&p.alg));
        let e = bit(c, "child.bit", w.a[j].e);
        let (out, off) = (not(c, &p.opt), not(c, &e));
        zero_if(c, "child.opt", &e, &out);
        let need = c.mulk(&off, &p.before[0]);
        zero(c, "child.after", &need.xor(&p.after[0]));
        zero(c, "child.after", &p.before[1].xor(&p.after[1]));
        sides.extend(seld(c, &e, &zd, &p.msg));
        sides.extend(seld(c, &e, &zd, &p.pol));
        flags = flags.xor(&e.scale(1 << j));
    }
    sides.push(flags);
    let own = chain_in(c, approval::D_APPROVAL, &sides);
    let a = if on("child.stmt") { own } else { c.digest(&hint("child.stmt", &val(&own)).try_into().unwrap()) };
    let out = check_wrap(c, small, &a, &w.cert.wrap, &mut Messages { words: w.cert.messages.clone(), ..Default::default() });
    chk(c, "child.gate", |c| out.iter().zip(gate).for_each(|(x, y)| c.eqk(x, y)));
}
