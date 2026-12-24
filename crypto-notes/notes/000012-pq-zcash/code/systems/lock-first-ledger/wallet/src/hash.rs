//! The hash h of the relations, natively and in a circuit. Every domain has its own tweak and a fixed input length.
use base::{app, eq_if, hw, Dg};
use prover::circuit::{Cx, Dv, In, Kv};

/// The chain's name, placed in every tweak.
const CHAIN: u64 = 0x1f1;

#[derive(Clone, Copy)]
pub enum Dom {
    Ak = 600, Pk, Cm, Leaf, ExactLeaf, NoteKey, Dummy, Nullifier, Checkpoint, Tag, Gap, Node, Empty, Link, NoLink, Statement, Aux, Public,
}

/// Tweak of call number i (or tree level i, or slot i for tags) in a domain; i < 2^16.
pub fn tweak(d: Dom, i: u64) -> u64 {
    app(d as u64, CHAIN << 16 | i)
}

/// The first call takes 12 words, and each later call the previous digest and 8 more.
pub fn h(d: Dom, w: &[u64]) -> Dg {
    let first = w.len().min(12);
    let mut s = hw(tweak(d, 0), &w[..first]);
    for (i, part) in w[first..].chunks(8).enumerate() {
        s = hw(tweak(d, i as u64 + 1), &[&s[..], part].concat());
    }
    s
}

pub fn h_in(c: &mut Cx, d: Dom, w: &[&[Kv]]) -> Dv {
    let w = w.concat();
    let first = w.len().min(12);
    let mut s = c.hw(tweak(d, 0), &w[..first]);
    for (i, part) in w[first..].chunks(8).enumerate() {
        s = c.hw(tweak(d, i as u64 + 1), &[&s[..], part].concat());
    }
    s
}

/// The 128-bit tag of input j < 256.
pub fn tag(tk: &Dg, sd: &Dg, j: u64, leaf: &Dg) -> [u64; 2] {
    let t = hw(tweak(Dom::Tag, j), &[*tk, *sd, *leaf].concat());
    [t[0], t[1]]
}

/// The caller proves that j < 256.
pub fn tag_in(c: &mut Cx, tk: &Dv, sd: &Dv, j: &Kv, leaf: &Dv) -> [Kv; 2] {
    let t = c.ck(tweak(Dom::Tag, 0)).xor(j);
    let w = [&tk[..], &sd[..], &leaf[..]].concat();
    let out = c.h(&t, &std::array::from_fn(|i| In::Wire(&w[i]))).1;
    [out[0].clone(), out[1].clone()]
}

/// A path in the ternary tree, bottom first: the position among three children, and the two siblings.
pub type Path = Vec<(u8, [Dg; 2])>;

pub fn node(level: usize, children: [&Dg; 3]) -> Dg {
    base::h3(tweak(Dom::Node, level as u64 + 1), children[0], children[1], children[2])
}

/// If gate is 1, the path leads from leaf to root.
pub fn path_in(c: &mut Cx, name: &'static str, gate: &Kv, leaf: &Dv, path: &Path, root: &Dv) {
    assert_eq!(path.len(), crate::DEPTH);
    let mut x = leaf.clone();
    for (level, (place, siblings)) in path.iter().enumerate() {
        let (e1, e2) = (c.bit(*place == 1), c.bit(*place == 2));
        c.enforce(e1.f(), e2.f(), &Default::default());
        let t = c.ck(tweak(Dom::Node, level as u64 + 1));
        x = c.node(&t, &x, &e1, &e2, [&siblings[0], &siblings[1]]);
    }
    base::chk(c, name, |c| eq_if(c, gate, &x, root));
}
