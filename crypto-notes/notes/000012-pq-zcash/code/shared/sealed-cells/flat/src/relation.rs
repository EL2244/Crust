//! The relation of A. One code path runs natively, as witness generation and as set-up.
//! Selector fields are words, so that tests can feed values that are not bits.
use base::{and, bit, chk, eq_if, hint, hk_in, not, on, seld, Dg, A, Z};
use prover::circuit::*;
use prover::field::kmul;
use values::gadget::{dv as digest, is_zero as zero, node, range, zero_if};
use values::{Mask, Suite, PN};

pub const CELLS: usize = 32;

/// The slot for a signature scheme.
pub trait SignatureCheck: Sync {
    type Witness: Clone + Default + Send + Sync;
    /// The algorithm number in policies.
    fn alg(&self) -> u64;
    /// Whether the checks may be laid out as copies of one constraint matrix.
    fn copies(&self) -> bool;
    /// Called before the first check and after the last.
    fn begin(&self, _c: &mut Cx, _r: usize) {}
    fn end(&self, _c: &mut Cx) {}
    /// Constrains check j: a signature on msg under the key with digest kd.
    fn check(&self, c: &mut Cx, j: usize, w: &Self::Witness, kd: &Dv, msg: &Dv);
    /// The host's test of a signature before it lays out a proof.
    fn valid(&self, w: &Self::Witness, kd: &Dg, msg: &Dg) -> bool {
        let mut c = Cx::native();
        let (kd, msg) = (c.cd(kd), c.cd(msg));
        self.check(&mut c, 0, w, &kd, &msg);
        c.ok
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Masks {
    /// Each check has its own mask and class, and pointers have four bits.
    PerCheck,
    /// One message for all checks, and pointers have two bits.
    One,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Form {
    pub suite: Suite,
    pub r: usize,
    pub masks: Masks,
    pub trapdoor: bool,
    /// The option of two authority proofs with a hidden split.
    pub two: bool,
    /// Lay the checks out as copies when the scheme and r allow it.
    pub copies: bool,
}
impl Form {
    /// A4, A8 and A16 of the page on flat authority proofs.
    pub fn flat(r: usize) -> Form {
        Form { suite: Suite::Sealed, r, masks: Masks::PerCheck, trapdoor: true, two: false, copies: true }
    }
    /// The hash-based flat variant of the standard-parts design.
    pub fn variant(r: usize) -> Form {
        Form { suite: Suite::Standard, trapdoor: false, ..Form::flat(r) }
    }
    /// A of the standard-parts design.
    pub fn standard(r: usize) -> Form {
        Form { masks: Masks::One, ..Form::variant(r) }
    }
    pub fn pointer_bits(&self) -> usize {
        if self.masks == Masks::One { 2 } else { 4 }
    }
    /// Hash calls outside the checks, the statement included.
    pub fn shared_calls(&self) -> usize {
        119 + self.trapdoor as usize + (self.masks == Masks::One) as usize + 3 * self.two as usize
    }
}

#[derive(Clone, Default)]
pub struct Check<W> {
    pub mask: u64,
    /// The class bits x and y.
    pub class: [u64; 2],
    pub kd: Dg,
    pub uw: Dg,
    /// The bits of the seat, lowest first, and the siblings on the way up.
    pub seat: [u64; 4],
    pub path: [Dg; 4],
    pub t: u64,
    pub kr: Dg,
    pub pol_mask: Mask,
    pub nw: u64,
    pub nm: u64,
    pub sig: W,
    /// For attacks: both children of the top node.
    pub raw: Option<[Dg; 2]>,
}
#[derive(Clone, Default)]
pub struct Slot {
    pub covered: u64,
    /// The bits of the two pointers, lowest first.
    pub pointer: [[u64; 4]; 2],
    pub rk_mask: Mask,
}
#[derive(Clone, Default)]
pub struct Split {
    pub side: u64,
    /// Set if the transaction has two proofs.
    pub two: u64,
    pub all: u64,
    pub c0: u64,
    pub c0_mask: Mask,
    /// The usual commitment of cell 0.
    pub rk0: Dg,
}
#[derive(Clone)]
pub struct Witness<W> {
    pub rk: [Dg; CELLS],
    pub m: [Dg; 3],
    pub checks: Vec<Check<W>>,
    pub slots: Vec<Slot>,
    pub split: Split,
}
impl<W: Clone + Default> Witness<W> {
    pub fn empty(r: usize) -> Witness<W> {
        let (checks, slots) = (vec![Check::default(); r], vec![Slot::default(); CELLS]);
        Witness { rk: [Z; CELLS], m: [Z; 3], checks, slots, split: Split::default() }
    }
}

/// The wires, or free words from the hint of that name once the check is deleted.
fn tied(c: &mut Cx, name: &'static str, w: &[Kv]) -> Vec<Kv> {
    if on(name) {
        return w.to_vec();
    }
    hint(name, &w.iter().map(Kv::v).collect::<Vec<_>>()).iter().map(|&x| c.word(x)).collect()
}
fn message(c: &mut Cx, m: &[Kv], mask: u64, class: [u64; 2]) -> (Kv, [Kv; 2], Dv) {
    let k = class.map(|b| bit(c, "a.k.bit", b));
    let m01 = seld(c, &k[0], &digest(&m[..4]), &digest(&m[4..8]));
    let mk = seld(c, &k[1], &m01, &digest(&m[8..]));
    let mk = tied(c, "a.msg.m", &mk);
    let (w, msg) = hk_in(c, "msg", &[A::W(&mk), A::N(&[mask])]);
    (w[4].clone(), k, msg)
}

struct Checked {
    mask: Kv,
    class: [Kv; 2],
    seat: Kv,
    t: Kv,
    pol: Dv,
}
fn one_check<S: SignatureCheck>(
    c: &mut Cx, f: &Form, s: &S, j: usize, w: &Check<S::Witness>, m: &[Kv], shared: &Option<(Kv, [Kv; 2], Dv)>,
) -> Checked {
    let (mask, class, msg) = match shared {
        Some(x) => x.clone(),
        None => message(c, m, w.mask, w.class),
    };
    let (leaf, mut cur) = hk_in(c, "pl", &[A::N(&w.kd), A::N(&w.uw)]);
    let (kd, msg) = (tied(c, "sig.tie.key", &leaf[..4]), tied(c, "sig.tie.msg", &msg));
    if on("sig.check") {
        chk(c, "sig.check", |c| s.check(c, j, &w.sig, &digest(&kd), &digest(&msg)));
    }
    let mut seat = Kv::default();
    for l in 0..4 {
        let b = bit(c, "sig.idx.bit", w.seat[l]);
        seat.acc(&b.scale(1 << l));
        cur = node(c, PN[l], &cur, &b, &w.path[l], w.raw.filter(|_| l == 3));
    }
    let alg = [c.ck(s.alg())];
    let alg = tied(c, "sig.alg", &alg);
    let (p, inner) = hk_in(c, "pol", &[A::W(&alg), A::N(&[w.t]), A::N(&w.kr)]);
    chk(c, "sig.leaf", |c| c.eqd(&cur, &digest(&p[2..])));
    let pol = commit(c, f, "pol", "com.pol", &inner, &w.pol_mask);
    Checked { mask, class, seat, t: p[1].clone(), pol }
}
/// Com_dom(m; s), whose tie to m has the given name.
fn commit(c: &mut Cx, f: &Form, dom: &'static str, name: &'static str, m: &[Kv], s: &Mask) -> Dv {
    let alpha = f.suite.alpha();
    let mv = hint(name, &m.iter().map(Kv::v).collect::<Vec<_>>());
    let y = f.suite.shifted(&mv.try_into().unwrap(), s);
    let (w, out) = hk_in(c, dom, &[A::N(&y), A::N(s)]);
    chk(c, name, |c| {
        for q in 0..4 {
            let mut a = m[q].clone();
            for i in 0..12 {
                a.acc(&w[4 + i].scale(alpha[q + i]));
            }
            c.eqk(&a, &w[q]);
        }
    });
    out
}
/// g times the unit vector that the bits select
fn unit(c: &mut Cx, g: &Kv, bits: &[Kv]) -> Vec<Kv> {
    let mut e = vec![g.clone()];
    for b in bits.iter().rev() {
        e = e.iter().flat_map(|x| {
            let p = c.mulk(x, b);
            [x.xor(&p), p]
        }).collect();
    }
    e
}
/// Requires y = sum_j e_j pol_j.
fn pick(c: &mut Cx, e: &[Kv], ch: &[Checked], y: &[Kv]) {
    let z = Kv::default();
    for part in [0..3, 3..4] {
        let pack = |d: &[Kv]| {
            let d = &d[part.clone()];
            Fv::pack(&[d[0].clone(), d.get(1).unwrap_or(&z).clone(), d.get(2).unwrap_or(&z).clone()])
        };
        let pols: Vec<Fv> = ch.iter().map(|x| pack(&x.pol)).collect();
        let terms: Vec<(&Fv, &Fv)> = e.iter().map(Kv::f).zip(&pols).collect();
        let cut = terms.len().saturating_sub(8);
        let head = c.dot(terms[..cut].iter().copied(), &Fv::default());
        c.dot_is(&terms[cut..], &pack(y).add(&head));
    }
}

/// The application of A. Returns the root. The statement and the trapdoor branch belong to the step around it.
pub fn authority<S: SignatureCheck>(c: &mut Cx, f: &Form, s: &S, w: &Witness<S::Witness>) -> Dv {
    let b = fact(c, f, s, w);
    hk_in(c, "st", &[A::W(&b), A::Z(4)]).1
}
/// The relation, which returns the fact b.
pub fn fact<S: SignatureCheck>(c: &mut Cx, f: &Form, s: &S, w: &Witness<S::Witness>) -> Dv {
    let r = f.r;
    assert!(r >= 1 && r <= 1 << f.pointer_bits() && w.checks.len() == r && w.slots.len() == CELLS);
    let (rk, big_r) = hk_in(c, "R", &[A::N(&w.rk.concat())]);
    let (m, big_m) = hk_in(c, "sc", &[A::N(&w.m.concat())]);
    let shared = (f.masks == Masks::One).then(|| message(c, &m, w.checks[0].mask, w.checks[0].class));

    s.begin(c, r);
    let ch: Vec<Checked> =
        w.checks.iter().enumerate().map(|(j, x)| c.copy(j, |c| one_check(c, f, s, j, x, &m, &shared))).collect();
    s.end(c);

    // Counting.
    let one = c.ck(1);
    let (mut count, mut cov) = (vec![one.clone()], ch[0].mask.clone());
    for j in 1..r {
        let (a, b) = (&ch[j - 1], &ch[j]);
        let nw = bit(c, "a.nw.bit", w.checks[j].nw);
        let same = not(c, &nw);
        if f.masks == Masks::PerCheck {
            let nm = bit(c, "a.nm.bit", w.checks[j].nm);
            let keep = not(c, &nm);
            zero_if(c, "a.nm.nw", &nm, &same);
            let overlap = and(c, &b.mask, &cov);
            zero_if(c, "a.disjoint", &nm, &overlap);
            chk(c, "a.keep.mask", |c| eq_if(c, &keep, &[a.mask.clone()], &[b.mask.clone()]));
            chk(c, "a.keep.class", |c| eq_if(c, &keep, &a.class, &b.class));
            let added = c.mulk(&nm, &b.mask);
            cov.acc(&added);
        }
        chk(c, "a.same", |c| eq_if(c, &same, &a.pol, &b.pol));
        let rises = c.less(&[a.seat.clone()], &[b.seat.clone()]);
        let stays = not(c, &rises);
        zero_if(c, "a.order", &same, &stays);
        let before = c.mulk(&same, &count[j - 1]);
        count.push(c.alu(&before, &one, &Kv::default()).0);
    }

    // The option of two proofs: cell 0 publishes a hash of its commitment and of the split.
    let mut opened: Vec<Kv> = rk.clone();
    let mut split = None;
    if f.two {
        let x = &w.split;
        let c0 = c.word(x.c0);
        let z = Kv::default();
        let sp = commit(c, f, "sp", "com.sp", &[c0.clone(), z.clone(), z.clone(), z], &x.c0_mask);
        let sp = tied(c, "two.sp", &sp);
        let (inner, rs) = hk_in(c, "rs", &[A::N(&x.rk0), A::W(&sp)]);
        chk(c, "two.rs", |c| c.eqd(&rs, &digest(&rk[..4])));
        opened[..4].clone_from_slice(&inner[..4]);
        let (side, two) = (bit(c, "two.side.bit", x.side), bit(c, "two.two.bit", x.two));
        let all = c.word(x.all);
        range(c, "two.all.range", &all, 32);
        let part = c.mulk(&side, &all).xor(&c0);
        let mine = c.selk(&two, &all, &part);
        split = Some((side, two, all, mine));
    }

    // Pointers.
    let (mut covered, mut u) = (Kv::default(), vec![Kv::default(); 1 << f.pointer_bits()]);
    for (i, x) in w.slots.iter().enumerate() {
        let beta = bit(c, "cl.mask.bit", x.covered);
        covered.acc(&beta.scale(1 << i));
        let e = [0, 1].map(|l| {
            let p: Vec<Kv> = x.pointer[l][..f.pointer_bits()].iter().map(|&b| bit(c, "cl.ai.bit", b)).collect();
            unit(c, &beta, &p)
        });
        let mut y = vec![];
        for l in 0..2 {
            for (j, uj) in u.iter_mut().enumerate() {
                uj.acc(&e[l][j].scale(1 << (i + 32 * l)));
            }
            y.extend((0..4).map(|q| (0..r).fold(0, |a, j| a ^ kmul(e[l][j].v(), ch[j].pol[q].v()))));
        }
        if x.covered != 0 {
            y = hint("a.pick", &y);
        }
        let (y, inner) = hk_in(c, "rk", &[A::N(&y)]);
        for l in 0..2 {
            chk(c, "a.pick", |c| pick(c, &e[l][..r], &ch, &y[4 * l..4 * l + 4]));
        }
        let com = commit(c, f, "rk", "com.rk", &inner, &x.rk_mask);
        chk(c, "cl.rk", |c| eq_if(c, &beta, &com, &opened[4 * i..4 * i + 4]));
    }
    zero(c, "a.cov", &covered.xor(&cov));

    // Closing.
    for j in 0..u.len() {
        if j >= r {
            zero(c, "a.spare", &u[j]);
            continue;
        }
        zero_if(c, "a.need", &u[j], &count[j].xor(&ch[j].t));
        if f.masks == Masks::PerCheck {
            let outside = ch[j].mask.scale(1 | 1 << 32).xor(&c.ck(!0));
            let stray = and(c, &u[j], &outside);
            zero(c, "a.inmask", &stray);
        }
    }

    let mut head = c.ck(4);
    match &split {
        Some((side, two, all, mine)) => {
            zero(c, "two.cov", &covered.xor(mine));
            for (x, shift) in [(side, 8), (two, 9), (all, 32)] {
                head.acc(&x.scale(1 << shift));
            }
        }
        None => head.acc(&covered.scale(1 << 32)),
    }
    let (big_m, big_r) = (tied(c, "part.m", &big_m), tied(c, "part.r", &big_r));
    hk_in(c, "st", &[A::W(&[head]), A::W(&big_m), A::W(&big_r)]).1
}
