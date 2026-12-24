//! Small gadgets. A check has a name, so that a test can delete it (base::without).
use crate::suite::*;
use base::{andc, bit, chk, eq_if, hint, hk_in, kdom, not, on, val, Dg, A};
use prover::circuit::*;

pub fn dv(w: &[Kv]) -> Dv {
    std::array::from_fn(|i| w[i].clone())
}
pub fn zero_digest() -> Dv {
    Default::default()
}
pub fn is_zero(c: &mut Cx, name: &'static str, x: &Kv) {
    chk(c, name, |c| c.eqk(x, &Kv::default()));
}
/// g * x = 0
pub fn zero_if(c: &mut Cx, name: &'static str, g: &Kv, x: &Kv) {
    chk(c, name, |c| c.enforce(g.f(), x.f(), &Fv::default()));
}
pub fn equal(c: &mut Cx, name: &'static str, x: &[Kv], y: &[Kv]) {
    chk(c, name, |c| x.iter().zip(y).for_each(|(a, b)| c.eqk(a, b)));
}
pub fn equal_if(c: &mut Cx, name: &'static str, g: &Kv, x: &[Kv], y: &[Kv]) {
    chk(c, name, |c| eq_if(c, g, x, y));
}
/// x < 2^bits
pub fn range(c: &mut Cx, name: &'static str, x: &Kv, bits: u32) {
    let high = andc(c, x, !0 << bits);
    is_zero(c, name, &high);
}
pub fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.alu(x, y, &Kv::default()).0
}
pub fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    let (ones, one) = (c.ck(!0), c.ck(1));
    c.alu(x, &y.xor(&ones), &one).0
}
/// the bit [x < y]
pub fn less(c: &mut Cx, x: &Kv, y: &Kv) -> Kv {
    c.less(&[x.clone()], &[y.clone()])
}
/// The wires w, or free words once the named tie is deleted.
pub fn tie<'a>(name: &'static str, w: &'a [Kv], free: &'a [u64]) -> A<'a> {
    if on(name) { A::W(w) } else { A::N(&free[..w.len()]) }
}

/// Com_g(m; s). The hint named h lets an attack choose another message once com.tie is deleted.
pub fn com_in(c: &mut Cx, su: Suite, g: &'static str, h: &str, m: &[Kv], s: A) -> Dv {
    let sv: Mask = match &s {
        A::N(w) => (*w).try_into().unwrap(),
        A::W(w) => std::array::from_fn(|i| w[i].v()),
        A::Z(_) => [0; 12],
    };
    let mv = hint(h, &val(&dv(m)));
    let y = su.shifted(&mv.try_into().unwrap(), &sv);
    let (w, out) = hk_in(c, g, &[A::N(&y), s]);
    chk(c, "com.tie", |c| {
        for q in 0..4 {
            let mut a = m[q].clone();
            for i in 0..12 {
                a.acc(&w[4 + i].scale(su.alpha()[q + i]));
            }
            c.eqk(&a, &w[q]);
        }
    });
    out
}

/// cv(a; s)
pub fn cv_in(c: &mut Cx, su: Suite, h: &str, a: &Kv, s: &Mask) -> Dv {
    let z = Kv::default();
    com_in(c, su, "lk", h, &[a.clone(), z.clone(), z.clone(), z], A::N(s))
}

pub fn sn_in(c: &mut Cx, l: A, r: A) -> Dv {
    hk_in(c, "st", &[l, r]).1
}

/// One binary node under the key g: cur is the child that the bit b names. raw replaces both children.
pub fn node(c: &mut Cx, g: &'static str, cur: &Dv, b: &Kv, sib: &Dg, raw: Option<[Dg; 2]>) -> Dv {
    let (k, lf) = (c.cd(&kdom(g)), c.ck(prover::hash::LF));
    let m = raw.unwrap_or(if b.v() == 1 { [*sib, val(cur)] } else { [val(cur), *sib] });
    if base::other_hash().is_some() {
        // no selector in the block: left + b (left + right) = cur
        let (w, out) = hk_in(c, g, &[A::N(&m[0]), A::N(&m[1])]);
        let (both, rest): (Vec<Kv>, Vec<Kv>) = (0..4).map(|i| (w[i].xor(&w[4 + i]), w[i].xor(&cur[i]))).unzip();
        c.enforce(b.f(), &Fv::pack(&both), &Fv::pack(&rest));
        c.enforce(b.f(), both[3].f(), rest[3].f());
        return out;
    }
    let inp = std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(m[i / 4 - 1][i % 4]) });
    let e = c.ck(12).xor(&b.scale(60));
    c.compress(&Kv::default(), &lf, &inp, Some((cur, e))).1
}

/// The trapdoor branch: a 64-byte preimage and the root to publish in place of the application's.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Simulated {
    pub preimage: [u64; 8],
    pub root: Dg,
}

/// The root is the application's output, or the witness holds a preimage of target under td.
/// The target is Z; tests of the branch pass a digest whose preimage they know.
pub fn trapdoor(c: &mut Cx, output: &Dv, sim: Option<&Simulated>, target: &Dg) -> Dv {
    let b = bit(c, "td.bit", hint("td.bit", &[sim.is_some() as u64])[0]);
    let root = c.digest(&sim.map_or(val(output), |s| s.root));
    let real = not(c, &b);
    equal_if(c, "td.root", &real, &root, output);
    let y = hk_in(c, "td", &[A::N(&sim.map_or([0; 8], |s| s.preimage))]).1;
    let t = c.cd(target);
    equal_if(c, "td.preimage", &b, &y, &t);
    root
}

/// Publishes St = KH_agg([id, 0], reg, root) with the id, for a circuit with no child and no accumulator.
/// reg is a free witness here: the verifier computes St from its own.
pub fn publish_flat(c: &mut Cx, id: u64, reg: &Dg, root: &Dv) {
    let head = [c.ck(id), Kv::default()];
    let st = hk_in(c, "agg", &[A::W(&head), A::N(reg), A::W(root)]).1;
    for i in 0..4 {
        c.public(1 + i, &st[i]);
    }
    c.public(5, &head[0]);
}
