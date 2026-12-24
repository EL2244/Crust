//! R0 to R9 for one class. Heights and positions are ternary codes: 9 digits of epoch, 8 of block and 15 of index.
use crate::{dom::*, few, tree::*};
use auth::quorum;
use base::*;
use prover::circuit::*;

pub const D_CT: usize = 32;
pub const D_BLOCK: usize = 15;
pub const D_MAP: usize = 27;
pub const D_RT: usize = 11;
pub const D_TAB: usize = 22;
pub const VMAX: u64 = (1 << 51) - 1;
pub const VER: u64 = 1;

#[derive(Clone)]
pub enum Sig {
    None,
    Few(few::Sig),
    Hypertree(auth::Sig),
}
/// One class in the anchor. `mask` has a one in each bit of a label, and `next` is the threshold of the next class, or
/// 0 at the top.
#[derive(Clone, Copy, Default)]
pub struct Row {
    pub p: u64,
    pub a: u64,
    pub mask: u64,
    pub next: u64,
    pub sur: u64,
}
#[derive(Clone, Default)]
pub struct Slot {
    pub active: bool,
    pub p: u64,
    pub st: u64,
    pub en: u64,
    pub mask: u64,
    pub d: usize,
    pub rt: Dg,
    pub reg: Path,
    pub keys: [Dg; 3],
    pub upper: bool,
    pub path: Path,
}
#[derive(Clone, Default)]
pub struct Claim {
    pub active: bool,
    pub r: Dg,
    pub rcm: Dg,
    pub v: u64,
    pub path: Path,
    pub bits: [u64; 5],
    pub salt: Dg,
    pub map: Path,
}
#[derive(Clone, Default)]
pub struct State {
    pub id: Dg,
    pub nxt: Dg,
    pub cr: Dg,
    pub bal: u64,
    pub ctr: u64,
    pub fl: u64,
    pub bl: Dg,
}
impl State {
    pub fn words(&self) -> Vec<u64> {
        [&self.bl[..], &self.id, &self.nxt, &self.cr, &[self.bal, self.ctr, self.fl]].concat()
    }
}
#[derive(Clone)]
pub struct Wit {
    pub k: usize,
    pub ct: Dg,
    pub rt: Dg,
    pub h: u64,
    pub top: u64,
    pub rows: Vec<Row>,
    pub rest: Dg,
    pub st: State,
    pub genesis: bool,
    pub beta: u64,
    pub path: Path,
    pub pk: Dg,
    pub mk: Dg,
    pub sig: Sig,
    pub sh: Dg,
    pub nxt2: Dg,
    pub rho2: Dg,
    pub fl2: u64,
    pub fee_max: u64,
    pub burn_max: u64,
    pub exp: u64,
    pub slots: Vec<Slot>,
    pub claims: Vec<Claim>,
    pub outs: Vec<(Dg, u64)>,
    pub vb: u64,
    pub fee: u64,
    pub bal2: u64,
    /// A statement to simulate, and the trapdoor.
    pub sim: Option<(Dg, Dg)>,
    pub target: [Dg; 2],
}
pub fn gamma(s: &Dg) -> [Dg; 2] {
    [hw(app(GAMMA, 0), s), hw(app(GAMMA, 1), s)]
}
pub fn empty_map() -> Tree {
    Tree::new(MAP, D_MAP, hw(app(BM, 0), &[]))
}
/// The bit of a position in its leaf of the claim map: five digits, as nine groups of 27 bits, two groups to a word.
pub fn map_bit(p: u64) -> (usize, u64) {
    let d = |i: u64| p >> (2 * i) & 3;
    let g = d(3) + 3 * d(4);
    (g as usize / 2, 1 << (d(0) + 3 * d(1) + 9 * d(2) + 27 * (g % 2)))
}

fn dv(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
fn is(c: &mut Cx, name: &'static str, b: &Kv, v: u64) {
    let k = c.ck(v);
    chk(c, name, |c| c.eqk(b, &k));
}
fn zero_if(c: &mut Cx, name: &'static str, g: &Kv, x: &Kv) {
    chk(c, name, |c| c.enforce(g.f(), x.f(), &Fv::default()));
}
fn lt(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.less(&[x.clone()], &[y.clone()])
}
fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.alu(x, y, &Kv::default()).0
}
fn or(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.mulk(x, y).xor(x).xor(y)
}
fn range(c: &mut Cx, name: &'static str, v: &Kv) {
    let e = andc(c, v, !VMAX);
    is(c, name, &e, 0);
}
fn le(c: &mut Cx, name: &'static str, x: &Kv, y: &Kv) {
    let b = lt(c, y, x);
    is(c, name, &b, 0);
}
/// x^(w * digit) in GF(2^64)
fn power(c: &Cx, d: &Digit, w: u32) -> Kv {
    let mut k = c.ck(1);
    k.acc_bit(&d.0, 1 | 1 << w);
    k.acc_bit(&d.1, 1 | 1 << (2 * w));
    k
}
fn map_bit_in(c: &mut Cx, d: &[Digit]) -> Vec<Kv> {
    let (a, b, e) = (power(c, &d[0], 1), power(c, &d[1], 3), power(c, &d[2], 9));
    let ab = c.mulk(&a, &b);
    let low = c.mulk(&ab, &e);
    let (x, y) = (&d[3], &d[4]);
    let x0 = not(c, &x.0.xor(&x.1));
    let p: Vec<Kv> =
        [(&x.0, &y.0), (&x.1, &y.0), (&x.0, &y.1), (&x.1, &y.1)].iter().map(|(u, v)| c.mulk(u, v)).collect();
    let g = [
        x0.xor(&y.0).xor(&y.1).xor(&p[0]).xor(&p[1]).xor(&p[2]).xor(&p[3]),
        x.0.xor(&p[0]).xor(&p[2]),
        x.1.xor(&p[1]).xor(&p[3]),
        y.0.xor(&p[0]).xor(&p[1]),
        p[0].clone(),
        p[1].clone(),
        y.1.xor(&p[2]).xor(&p[3]),
        p[2].clone(),
        p[3].clone(),
    ];
    (0..5)
        .map(|w| {
            let mut s = g[2 * w].clone();
            if w < 4 {
                s.acc_bit(&g[2 * w + 1], 1 << 27);
            }
            c.mulk(&low, &s)
        })
        .collect()
}

/// R4, one slot. Returns the next value of cur.
fn slot(c: &mut Cx, j: usize, s: &Slot, act: &Kv, cur: &Kv, rt: &Dv, nf: &Dv, lk: &Dv) -> Kv {
    let jw = c.ck(j as u64);
    let (r, leaf) = call(c, RCD, 0, &[A::W(&[jw.clone()]), A::N(&[s.p, s.st, s.en, s.mask, s.d as u64]), A::N(&s.rt)]);
    let dg = digits_in(c, &s.reg);
    let root = climb_all(c, |l| app(RT, l as u64), &leaf, &dg, &s.reg).pop().unwrap();
    chk(c, "R4.record", |c| eq_if(c, act, &root, rt));
    let below = lt(c, cur, &r[2]);
    zero_if(c, "R4.start", act, &below);
    let inside = lt(c, cur, &r[3]);
    let out = not(c, &inside);
    zero_if(c, "R4.end", act, &out);
    let lab = call(c, LAB, 0, &[A::W(lk), A::W(&[jw, r[1].clone()])]).1;
    let over = and(c, &nf[3].xor(&lab[0]), &r[4]);
    let key = [nf[0].clone(), nf[1].clone(), nf[2].clone(), nf[3].xor(&over)];
    let (u, leaf) = call(c, TAB, 0, &[A::N(&s.keys.concat())]);
    let dg = digits_in(c, &s.path);
    let nodes = climb_all(c, |l| app(TAB, l as u64), &leaf, &dg, &s.path);
    let (mut any, mut d) = (Kv::default(), Kv::default());
    for (l, n) in nodes.iter().enumerate() {
        let b = c.bit(s.active && l == s.d);
        any.acc_bit(&b, 1);
        d.acc_bit(&b, l as u64);
        chk(c, "R4.table", |c| eq_if(c, &b, n, &r[6..10]));
    }
    chk(c, "R4.depth", |c| {
        c.eqk(&any, act);
        eq_if(c, act, &[d], &r[5..6]);
    });
    let up = c.bit(s.upper);
    let (lo, hi) = (sel(c, &up, &u[..4], &u[4..8]), sel(c, &up, &u[4..8], &u[8..]));
    let a = c.less(&lo, &key);
    let a = not(c, &a);
    zero_if(c, "R4.above", act, &a);
    let b = c.less(&key, &hi);
    let b = not(c, &b);
    zero_if(c, "R4.below", act, &b);
    c.selk(act, cur, &r[3])
}

/// Calls by rule.
pub type Parts = Vec<(&'static str, usize)>;
/// Builds the circuit, and returns the words of the public input x.
pub fn segment(c: &mut Cx, w: &Wit) -> (Vec<u64>, Parts) {
    let k = w.k;
    let mut parts: Parts = vec![];
    let mut seen = c.n.hash;
    let mut mark = |c: &Cx, n: &'static str| {
        parts.push((n, c.n.hash - seen));
        seen = c.n.hash;
    };
    let words = |r: &Row| [r.p, r.a, r.mask, r.next, r.sur];

    // R0: the schedule is a chain over the classes, opened as far as class k
    let mut rows: Vec<Vec<Kv>> = vec![];
    let mut link: Option<Dv> = None;
    let (mut h, mut top) = (Kv::default(), Kv::default());
    for j in (0..=k).rev() {
        let extra = if j == 0 { vec![w.h, w.top] } else { vec![] };
        let (v, s) = match &link {
            None => call(c, SCHED, j as u64, &[A::N(&w.rest), A::N(&words(&w.rows[j])), A::N(&extra)]),
            Some(l) => call(c, SCHED, j as u64, &[A::W(l), A::N(&words(&w.rows[j])), A::N(&extra)]),
        };
        if j == 0 {
            (h, top) = (v[9].clone(), v[10].clone());
        }
        rows.insert(0, v[4..9].to_vec());
        link = Some(s);
    }
    let (v, anc) = call(c, ANC, 0, &[A::N(&w.ct), A::N(&w.rt), A::W(link.as_ref().unwrap())]);
    let (ct, rt) = (dv(&v[..4]), dv(&v[4..8]));
    let kw = c.ck(k as u64);
    le(c, "R3.top", &kw, &top);
    mark(c, "anchor");

    // R1
    let (s, leaf) = chain_on(c, ST, &[A::N(&w.st.words())]);
    let (id, nxt, cr, bal, ctr, fl) = (dv(&s[4..8]), dv(&s[8..12]), dv(&s[12..16]), &s[16], &s[17], &s[18]);
    let gen = c.bit(w.genesis);
    let old = not(c, &gen);
    let d0 = digits_in(c, &w.path);
    let n0 = climb_all(c, |l| app(CT, l as u64), &leaf, &d0, &w.path);
    chk(c, "R1.leaf", |c| eq_if(c, &old, &n0[D_CT], &ct));
    let (v, id0) = call(c, ID, 0, &[A::W(&nxt), A::N(&[w.beta]), A::W(&[fl.clone()])]);
    let beta = v[4].clone();
    chk(c, "R1.id", |c| eq_if(c, &gen, &id, &id0));
    let (p0, cr0) = (code_in(&d0, 0), c.cd(&empty_map().root()));
    chk(c, "R1.map", |c| eq_if(c, &gen, &cr, &cr0));
    zero_if(c, "R1.balance", &gen, bal);
    zero_if(c, "R1.counter", &gen, ctr);
    zero_if(c, "R1.position", &gen, &p0);
    let birth = c.selk(&gen, &code_in(&d0[D_BLOCK + 8..], 16), &beta);
    le(c, "R1.born", &birth, &h);
    mark(c, "old state");

    // R2
    let (v, n) = call(c, NXT, 0, &[A::N(&w.mk), A::N(&w.pk)]);
    let (mk, pk) = (dv(&v[..4]), dv(&v[4..8]));
    chk(c, "R2.keys", |c| c.eqd(&n, &nxt));
    let [nf, lk] = [0, 1].map(|i| call(c, NF, i, &[A::W(&mk), A::W(&id), A::W(&[ctr.clone()])]).1);
    let (m, mu) = chain_on(
        c,
        MSG,
        &[A::N(&w.sh), A::W(&nf), A::N(&w.nxt2), A::N(&w.rho2), A::N(&[w.fl2, w.fee_max, w.burn_max, w.exp])],
    );
    let (sh, nxt2, rho2, fl2) = (dv(&m[..4]), dv(&m[8..12]), dv(&m[12..16]), &m[16]);
    mark(c, "keys and message");
    chk(c, "R2.signature", |c| match &w.sig {
        Sig::None => (),
        Sig::Few(s) => few::verify_in(c, &pk, &mu, s),
        Sig::Hypertree(s) => {
            let direct = c.ck(1);
            quorum::verify_in(&quorum::main_set(), c, &direct, &pk, &mu, s)
        }
    });
    mark(c, "signature");

    // R5
    let [bk2, salt2] = [0, 1].map(|i| call(c, RHO, i, &[A::W(&rho2)]).1);
    mark(c, "new keys");
    let (mut run, mut total, mut pos) = (cr.clone(), bal.clone(), vec![]);
    range(c, "R7.old", bal);
    let mut first: Option<(Kv, Dv, Kv)> = None;
    let mut last: Option<Kv> = None;
    for cl in &w.claims {
        let act = c.bit(cl.active);
        let off = not(c, &act);
        let addr = call(c, ADDR, 0, &[A::N(&cl.r), A::W(&id)]).1;
        let own = call(c, OWN, 0, &[A::N(&cl.rcm), A::W(&addr)]).1;
        let (v, cm) = call(c, NOTE, 0, &[A::W(&own), A::N(&[cl.v])]);
        let v = &v[4];
        let d = digits_in(c, &cl.path);
        let p = code_in(&d, 0);
        let n = climb_all(c, |l| app(CT, l as u64), &cm, &d, &cl.path);
        chk(c, "R5.note", |c| eq_if(c, &act, &n[D_CT], &ct));
        zero_if(c, "R5.idle value", &off, v);
        zero_if(c, "R5.idle position", &off, &p);
        range(c, "R5.range", v);
        // an idle slot has position 0, so the order also puts the active slots first
        if let Some(q) = &last {
            let b = lt(c, &p, q);
            let b = not(c, &b);
            zero_if(c, "R5.order", &act, &b);
        }
        let bit = map_bit_in(c, &d[..5]);
        let (b, was) = call(c, BM, 0, &[A::N(&cl.salt), A::N(&cl.bits)]);
        for i in 0..5 {
            let e = and(c, &b[4 + i], &bit[i]);
            is(c, "R5.clear", &e, 0);
        }
        let salt = call(c, LS, 0, &[A::W(&salt2), A::W(&[code_in(&d[5..], 0)])]).1;
        let set: Vec<Kv> = (0..5).map(|i| b[4 + i].xor(&bit[i])).collect();
        let now = call(c, BM, 0, &[A::W(&salt), A::W(&set)]).1;
        let (x, y) = update(c, MAP, &was, &now, &d[5..], &cl.map);
        chk(c, "R5.map", |c| eq_if(c, &act, &x, &run));
        run = seld(c, &act, &run, &y);
        total = add(c, &total, v);
        if first.is_none() {
            first = Some((act.clone(), n[D_BLOCK].clone(), code_in(&d[D_BLOCK..], 0)));
        }
        last = Some(p.clone());
        pos.push(p);
    }
    mark(c, "claims");

    // R3
    let (a1, w1, ht1) = first.unwrap();
    let claims = c.mulk(&gen, &a1);
    let early = lt(c, &ht1, &beta);
    zero_if(c, "R3.claim height", &claims, &early);
    let draws = old.xor(&claims);
    let root = seld(c, &gen, &n0[D_BLOCK], &w1);
    let theta = call(c, LOT, 0, &[A::W(&lk), A::W(&root)]).1[0].clone();
    let higher = lt(c, &theta, &rows[k][3]);
    zero_if(c, "R3.draw", &draws, &higher);
    let floor: Vec<Kv> = (0..=k)
        .map(|j| {
            let jw = c.ck(j as u64);
            lt(c, &jw, fl)
        })
        .collect(); // fl > j
    let aged: Vec<Kv> = (0..=k).map(|j| lt(c, &birth, &rows[j][1])).collect(); // a > j
    is(c, "R3.floor", &floor[k], 0);
    is(c, "R3.age", &aged[k], 0);
    let forced: Vec<Kv> = (0..k).map(|j| or(c, &floor[j], &aged[j])).collect(); // max(fl, a) > j
    let mut burn = Kv::default();
    for j in 1..=k {
        let e = if j < k { forced[j - 1].xor(&forced[j]) } else { forced[j - 1].clone() };
        burn = burn.xor(&c.mulk(&e, &rows[j][4]));
    }
    if k > 0 {
        let win = lt(c, &theta, &rows[k - 1][3]);
        let win = c.mulk(&win, &draws);
        let why = or(c, &win, &forced[k - 1]);
        is(c, "R3.class", &why, 1);
    }
    let lab = call(c, LAB, 0, &[A::W(&lk), A::W(&[kw.clone(), rows[k][0].clone()])]).1;
    let lab = and(c, &lab[0], &rows[k][2]);
    mark(c, "draw and label");

    // R4
    for j in 0..k {
        let free = not(c, &floor[j]);
        let act = c.mulk(&aged[j], &free);
        let cur = slot(c, j, &w.slots[2 * j], &act, &birth, &rt, &nf, &lk);
        let more = lt(c, &cur, &rows[j][1]);
        let act = c.mulk(&more, &free);
        slot(c, j, &w.slots[2 * j + 1], &act, &cur, &rt, &nf, &lk);
    }
    mark(c, "table slots");

    // R6 and R7. Every term is below 2^52 in size, so the sums modulo 2^64 are sums over the integers.
    let (vb, fee, bal2) = (c.word(w.vb), c.word(w.fee), c.word(w.bal2));
    let mut spent = add(c, &bal2, &vb);
    spent = add(c, &spent, &fee);
    spent = add(c, &spent, &burn);
    let mut cms = vec![];
    for (o, v) in &w.outs {
        let (i, cm) = call(c, NOTE, 0, &[A::N(o), A::N(&[*v])]);
        range(c, "R6.range", &i[4]);
        spent = add(c, &spent, &i[4]);
        cms.extend(cm);
    }
    chk(c, "R7.sum", |c| c.eqk(&spent, &total));
    range(c, "R7.new", &bal2);
    let (v1, v2) = (c.ck(VMAX), c.ck(2 * VMAX));
    let shifted = add(c, &vb, &v1);
    le(c, "R7.public", &shifted, &v2);
    le(c, "R7.fee", &fee, &m[17]);
    range(c, "R7.fee limit", &m[17]);
    range(c, "R7.burn range", &burn);
    le(c, "R7.burn", &burn, &m[18]);
    le(c, "R7.expiry", &h, &m[19]);
    mark(c, "outputs");

    // R8 and R9
    let (ver, kappa, one) = (c.ck(VER), c.ck(w.claims.len() as u64), c.ck(1));
    let bl2 = chain_on(
        c,
        BL,
        &[A::W(&bk2), A::W(&anc), A::W(&sh), A::W(&[fee.clone(), kw.clone(), lab.clone(), ver.clone(), kappa])],
    )
    .1;
    let ctr2 = add(c, ctr, &one);
    let e = andc(c, &ctr2, !0 << 32);
    is(c, "R8.counter", &e, 0);
    le(c, "R8.floor", fl2, &top);
    let scm2 =
        chain_on(c, ST, &[A::W(&bl2), A::W(&id), A::W(&nxt2), A::W(&run), A::W(&[bal2.clone(), ctr2, fl2.clone()])]).1;
    mark(c, "new state");
    let plain = [&run[..], &[bal2.xor(&fl2.scale(1 << 51)), p0], &pos].concat();
    let mut rec = vec![];
    for (i, ch) in plain.chunks(4).enumerate() {
        let pad = call(c, REC, i as u64, &[A::W(&rho2), A::W(&scm2)]).1;
        rec.extend(ch.iter().zip(&pad).map(|(a, b)| a.xor(b)));
    }
    mark(c, "recovery record");

    // The proof's statement is the digest of x, or the prover knows s with target = Gamma(s).
    let x = [&[ver][..], &anc, &[h, kw, lab], &nf, &cms, &[vb, fee], &scm2, &rec, &sh].concat();
    let inner = chain_on(c, STMT, &[A::W(&x)]).1;
    mark(c, "public input");
    let (claimed, s) = w.sim.unwrap_or((hint("statement", &val(&inner)).try_into().unwrap(), Z));
    let (v, g0) = call(c, GAMMA, 0, &[A::N(&s)]);
    let g1 = call(c, GAMMA, 1, &[A::W(&v[..4])]).1;
    let (out, sim) = (c.digest(&claimed), c.bit(w.sim.is_some()));
    let real = not(c, &sim);
    chk(c, "statement", |c| eq_if(c, &real, &out, &inner));
    let y = [c.cd(&w.target[0]), c.cd(&w.target[1])].concat();
    chk(c, "trapdoor", |c| eq_if(c, &sim, &[g0, g1].concat(), &y));
    for i in 0..4 {
        c.public(1 + i, &out[i]);
    }
    mark(c, "trapdoor");
    (x.iter().map(|v| v.v()).collect(), parts)
}
