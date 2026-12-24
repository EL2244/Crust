//! The value proof P (A.3). One code path serves the native check, the witness and the set-up.
use crate::gadget::*;
use crate::{fact::*, note::*, suite::*};
use base::{bit, chk, climb_in, failed, hint, hk_in, not, on, prf33_in, seld, val, Dg, Path, A, Z};
use prover::circuit::*;

pub const ID: u64 = 8;
pub const OFFSET: u64 = 1 << 62;
/// Pinned shapes for block trees of depth 15 to 19 and of depth 24, and the shape without a pin.
pub const SHAPE_15: &str = "8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3@70";
pub const SHAPE_24: &str = "8,25,1,1,8,1,112,5,12,36,18,4,11,16,13/26,188,3@70";
pub const SHAPE_UNPINNED: &str = "8,25,1,1,8,1,200,5,12,35,19,3,11,28,19@70";

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Params {
    pub suite: Suite,
    /// the depth d of a block's tree; 33 levels lie above it
    pub d: usize,
    /// the target of the trapdoor branch, if the circuit has one
    pub trapdoor: Option<Dg>,
}

impl Params {
    pub fn sealed(d: usize) -> Params {
        Params { suite: Suite::Sealed, d, trapdoor: Some(Z) }
    }
    pub fn standard(d: usize) -> Params {
        Params { suite: Suite::Standard, d, trapdoor: None }
    }
    pub fn levels(&self) -> usize {
        self.d + 33
    }
}

/// A spent note or a dummy.
#[derive(Clone, Debug, Default)]
pub struct Input {
    pub pol: Dg,
    pub nk: Expanded,
    pub bl: Expanded,
    pub v: u64,
    pub rho: Dg,
    pub rcm: Expanded,
    pub meta: Meta,
    pub path: Path,
}

impl Input {
    pub fn new(su: Suite, pol: &Dg, nk: &Dg, bl: &Dg, n: &Note, meta: Meta, path: Path) -> Input {
        let (nk, bl, rcm) = (su.ex("ow", nk), su.ex("pk", bl), su.ex("cm", &n.rcm));
        Input { pol: *pol, nk, bl, v: n.v, rho: n.rho, rcm, meta, path }
    }
    pub fn cm(&self, su: Suite) -> Dg {
        let pk = address_key_x(su, &owner_x(su, &self.nk, &self.pol), &self.bl);
        commitment_x(su, self.v, &self.rho, &self.rcm, &pk)
    }
    pub fn leaf(&self, su: Suite) -> Dg {
        leaf(&self.cm(su), &self.meta)
    }
    pub fn nf(&self, su: Suite) -> Dg {
        nullifier_x(su, &self.nk.x, &self.rcm.x, &self.bl.x, &self.leaf(su))
    }
    pub fn value(&self) -> u64 {
        self.meta.value(self.v)
    }
}

/// A new note; its rho is the nullifier beside it.
#[derive(Clone, Debug, Default)]
pub struct Output {
    pub v: u64,
    pub rcm: Expanded,
    pub pk: Dg,
}

#[derive(Clone, Debug, Default)]
pub struct Witness {
    pub fact: CellFact,
    /// the gates' amounts in the first cell; the entering sum and any word in another
    pub e: [u64; 2],
    pub e_mask: [Mask; 2],
    pub input: [Input; 2],
    pub output: [Output; 2],
    pub rk_mask: Mask,
    /// the mask of the next link
    pub next_mask: Mask,
    /// the commitment to the split, under the option of two authority proofs
    pub cs: Dg,
    pub sim: Option<Simulated>,
    /// read only where a tie is deleted
    pub free: [Dg; 2],
}

impl Witness {
    /// The running sum that leaves the cell.
    pub fn sum_out(&self) -> u64 {
        let u = if self.fact.first == 1 { OFFSET.wrapping_sub(self.fact.out) } else { self.e[0] };
        (0..2).fold(u, |u, j| u.wrapping_add(self.input[j].value()).wrapping_sub(self.output[j].v))
    }
    /// Fills in nf, cm, rk and both links from the rest; first, last, out and root are given.
    pub fn seal_fact(&mut self, su: Suite) {
        for j in 0..2 {
            let o = &self.output[j];
            self.fact.nf[j] = self.input[j].nf(su);
            self.fact.cm[j] = commitment_x(su, o.v, &self.fact.nf[j], &o.rcm, &o.pk);
        }
        self.fact.rk = policy_commitment(su, &self.input[0].pol, &self.input[1].pol, &self.rk_mask);
        let g: [Dg; 2] = std::array::from_fn(|j| cv(su, self.e[j], &self.e_mask[j]));
        self.fact.lk = if self.fact.first == 1 { gates(&g[0], &g[1]) } else { g[0] };
        self.fact.lk_next = if self.fact.last == 1 { Z } else { cv(su, self.sum_out(), &self.next_mask) };
    }
}

/// What other relations read of a cell.
pub struct Wires {
    pub fact: Vec<Kv>,
    pub digest: Dv,
    pub pol: [Dv; 2],
}

/// The mask of a nullifier, from nk', rcm', bl' and the leaf.
fn nullifier_mask(c: &mut Cx, keys: &[Dv; 3], leaf: &Dv) -> Vec<Kv> {
    if let Some(h) = base::other_hash() {
        return (h.mask_in)(c, keys, leaf);
    }
    let mut kn = zero_digest();
    for (j, k) in keys.iter().enumerate() {
        let y = prf33_in(c, k, leaf, j as u8, 4);
        (0..4).for_each(|i| kn[i].acc(&y[i]));
    }
    prf33_in(c, &kn, leaf, 3, 12)
}

/// Clauses S1 and S2 for one input: returns its policy and its value.
pub fn spend(c: &mut Cx, p: &Params, s: &Input, pol: A, nf: &[Kv], root: &[Kv], free: &Dg) -> (Dv, Kv) {
    let (su, zero) = (p.suite, [Kv::default()]);
    let (a, ow) = hk_in(c, "ow", &[A::N(&s.nk.x), pol]);
    let ow = com_in(c, su, "ow", "", &ow, A::N(&s.nk.s));
    let (b, pk) = hk_in(c, "pk", &[tie("spend.ow", &ow, free), A::N(&s.bl.x)]);
    let pk = com_in(c, su, "pk", "", &pk, A::N(&s.bl.s));
    let head = tie("spend.version", &zero, free);
    let (n, cm) = hk_in(c, "cm", &[head, A::N(&[s.v]), A::N(&s.rho), A::N(&s.rcm.x), tie("spend.pk", &pk, free)]);
    let cm = com_in(c, su, "cm", "", &cm, A::N(&s.rcm.s));
    let (e, lam) = hk_in(c, "leaf", &[tie("spend.cm", &cm, free), A::N(&s.meta.words())]);
    let named = if on("spend.nf.leaf") { lam.clone() } else { c.digest(free) };
    let keys = [("spend.nf.nk", &a[..4]), ("spend.nf.rcm", &n[6..10]), ("spend.nf.bl", &b[4..])];
    let keys = keys.map(|(name, k)| if on(name) { dv(k) } else { c.digest(free) });
    let mask = nullifier_mask(c, &keys, &named);
    let y = com_in(c, su, "nf", "", &named, A::W(&mask));
    equal(c, "spend.nf", &y, nf);
    let (v, mode, amt) = (&n[1], &e[4], &e[5]);
    range(c, "spend.v", v, VALUE_BITS);
    range(c, "spend.amt", amt, VALUE_BITS);
    chk(c, "spend.mode", |c| c.enforce(mode.f(), mode.f(), mode.f()));
    zero_if(c, "spend.mint.v", mode, v);
    let (over, proved) = (less(c, v, amt), not(c, mode));
    zero_if(c, "spend.amt.le", &proved, &over);
    let rest = sub(c, v, amt);
    let value = c.selk(mode, &rest, amt);
    let top = climb_in(c, &lam, &s.path, p.levels());
    equal_if(c, "member", &value, &top, root);
    (dv(&a[4..]), value)
}

/// Clause O: returns the output's value.
pub fn create(c: &mut Cx, p: &Params, j: usize, o: &Output, nf: &[Kv], cm: &[Kv], free: &Dg) -> Kv {
    let zero = [Kv::default()];
    let (head, rho) = (tie("out.version", &zero, free), tie("out.rho", nf, free));
    let (w, y) = hk_in(c, "cm", &[head, A::N(&[o.v]), rho, A::N(&o.rcm.x), A::N(&o.pk)]);
    let y = com_in(c, p.suite, "cm", ["com.out0", "com.out1"][j], &y, A::N(&o.rcm.s));
    equal(c, "out.cm", &y, cm);
    range(c, "out.v", &w[1], VALUE_BITS);
    w[1].clone()
}

/// The relation of P, without the trapdoor branch: 155 hash calls at d = 15.
pub fn relation(c: &mut Cx, p: &Params, w: &Witness) -> Wires {
    relation_with(c, p, w, false)
}

/// With split, a first cell publishes KH_rs(rk', cs) for its usual commitment rk', which takes one more call
/// (the option of two proofs, on the page on flat authority proofs).
pub fn relation_with(c: &mut Cx, p: &Params, w: &Witness, split: bool) -> Wires {
    let su = p.suite;
    let first = bit(c, "fact.first", w.fact.first);
    let last = bit(c, "fact.last", w.fact.last);
    let kind = [c.ck(2).xor(&first.scale(1 << 8)).xor(&last.scale(1 << 9))];
    let (fw, kw) = (w.fact.words(), hint("fact.kind", &[kind[0].v()]));
    let (x, digest) = hk_in(c, "st", &[tie("fact.kind", &kind, &kw), A::N(&fw[1..])]);
    let (out, root, rk, lk, lk_next) = (&x[1], &x[2..6], &x[22..26], &x[26..30], &x[30..34]);
    let (later, more) = (not(c, &first), not(c, &last));

    let e = w.e.map(|v| c.word(v));
    let g1 = cv_in(c, su, "com.g1", &e[0], &w.e_mask[0]);
    let g2 = cv_in(c, su, "com.g2", &e[1], &w.e_mask[1]);
    let both = hk_in(c, "fg", &[tie("gate.g1", &g1, &w.free[0]), tie("gate.g2", &g2, &w.free[1])]).1;
    equal_if(c, "in.gates", &first, &both, lk);
    equal_if(c, "in.link", &later, &g1, lk);
    zero_if(c, "in.out", &later, out);
    let offset = c.ck(OFFSET);
    let start = sub(c, &offset, out);
    let mut u = c.selk(&first, &e[0], &start);
    range(c, "in.range", &u, 63);

    let mut pol = vec![];
    for j in 0..2 {
        let (nf, cm) = (&x[6 + 4 * j..10 + 4 * j], &x[14 + 4 * j..18 + 4 * j]);
        let (q, value) = spend(c, p, &w.input[j], A::N(&w.input[j].pol), nf, root, &w.free[j]);
        let v = create(c, p, j, &w.output[j], nf, cm, &w.free[j]);
        if j == 0 {
            for (name, a) in ["gate.le1", "gate.le2"].into_iter().zip(&e) {
                let over = less(c, &v, a);
                zero_if(c, name, &first, &over);
            }
        }
        let s = add(c, &u, &value);
        u = sub(c, &s, &v);
        range(c, "balance.range", &u, 63);
        pol.push(q);
    }

    let y = hk_in(c, "rk", &[tie("rk.pol0", &pol[0], &w.free[0]), tie("rk.pol1", &pol[1], &w.free[1])]).1;
    let mut y = com_in(c, su, "rk", "com.rk", &y, A::N(&w.rk_mask));
    if split {
        let z = hk_in(c, "rs", &[tie("rk.split", &y, &w.free[0]), A::N(&w.cs)]).1;
        y = seld(c, &first, &y, &z);
    }
    equal(c, "rk.open", &y, rk);
    zero_if(c, "end.sum", &last, &u.xor(&offset));
    equal_if(c, "end.zero", &last, &zero_digest(), lk_next);
    let y = cv_in(c, su, "com.next", &u, &w.next_mask);
    equal_if(c, "end.link", &more, &y, lk_next);
    Wires { fact: x, digest, pol: [pol[0].clone(), pol[1].clone()] }
}

/// The application of P: the relation and, if the parameters have one, the trapdoor branch.
pub fn application(c: &mut Cx, p: &Params, w: &Witness) -> Dv {
    let d = relation(c, p, w).digest;
    match &p.trapdoor {
        Some(t) => trapdoor(c, &d, w.sim.as_ref(), t),
        None => d,
    }
}

/// The whole circuit, with its statement; returns the root.
pub fn circuit(c: &mut Cx, p: &Params, reg: &Dg, w: &Witness) -> Dg {
    let root = application(c, p, w);
    publish_flat(c, ID, reg, &root);
    val(&root)
}

/// Evaluates every constraint without proving; Err names the checks that fail.
pub fn check(p: &Params, w: &Witness) -> Result<Dg, Vec<&'static str>> {
    failed();
    let mut c = Cx::native();
    let root = application(&mut c, p, w);
    let f = failed();
    if c.ok { Ok(val(&root)) } else { Err(f) }
}

pub fn setup(p: &Params, shape: &str) -> (Circuit, Count) {
    let mut c = Cx::new(Mode::Setup, &Shape::parse(shape));
    c.id = ID;
    circuit(&mut c, p, &Z, &Witness::default());
    failed();
    let n = c.n.clone();
    (c.finish().1.unwrap(), n)
}

/// The public words of a flat object.
pub fn public(id: u64, reg: &Dg, root: &Dg) -> [u64; 8] {
    let s = statement(id, 0, reg, root, &[]);
    [1, s[0], s[1], s[2], s[3], id, 0, 0]
}
