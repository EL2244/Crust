//! Ternary Merkle trees. An index is a list of digits, lowest first, and its code spends two bits on each digit,
//! so that codes compare as the indices do.
use base::*;
use prover::circuit::*;
use std::collections::HashMap;

pub fn code(mut x: u64, digits: usize) -> u64 {
    let mut c = 0;
    for i in 0..digits {
        c |= (x % 3) << (2 * i);
        x /= 3;
    }
    assert!(x == 0);
    c
}

/// A sparse tree of fixed depth, indexed by codes.
#[derive(Clone)]
pub struct Tree {
    dom: u64,
    depth: usize,
    empty: Vec<Dg>,
    node: HashMap<(usize, u64), Dg>,
}
impl Tree {
    pub fn new(dom: u64, depth: usize, leaf: Dg) -> Tree {
        let mut empty = vec![leaf];
        for l in 0..depth {
            let e = empty[l];
            empty.push(h3(app(dom, l as u64 + 1), &e, &e, &e));
        }
        Tree { dom, depth, empty, node: HashMap::new() }
    }
    pub fn at(&self, l: usize, i: u64) -> Dg {
        *self.node.get(&(l, i)).unwrap_or(&self.empty[l])
    }
    pub fn root(&self) -> Dg {
        self.at(self.depth, 0)
    }
    pub fn set(&mut self, mut i: u64, mut x: Dg) {
        for l in 0..self.depth {
            self.node.insert((l, i), x);
            let b = i & !3;
            x = h3(app(self.dom, l as u64 + 1), &self.at(l, b), &self.at(l, b + 1), &self.at(l, b + 2));
            i >>= 2;
        }
        self.node.insert((self.depth, 0), x);
    }
    pub fn path(&self, i: u64) -> Path {
        (0..self.depth)
            .map(|l| {
                let j = i >> (2 * l);
                let (p, b) = (j & 3, j & !3);
                (p as u8, [self.at(l, b + (p == 0) as u64), self.at(l, b + 2 - (p == 2) as u64)])
            })
            .collect()
    }
}

/// A digit in the circuit: the bits [digit = 1] and [digit = 2].
pub type Digit = (Kv, Kv);
pub fn digits_in(c: &mut Cx, p: &Path) -> Vec<Digit> {
    p.iter()
        .map(|(d, _)| {
            let (a, b) = (c.bit(d & 1 == 1), c.bit(d & 2 == 2));
            chk(c, "digit", |c| c.enforce(a.f(), b.f(), &Fv::default()));
            (a, b)
        })
        .collect()
}
/// Cx::node_iv, which also takes a cheating witness with both bits set: all three children are then x.
fn node(c: &mut Cx, t: &Kv, x: &Dv, a: &Kv, b: &Kv, s: [&Dg; 2]) -> ([Kv; 12], Dv) {
    if a.v() & b.v() == 0 {
        return c.node_iv(t, x, a, b, s);
    }
    let (lf, mut e) = (c.ck(prover::hash::LF), c.ck(3));
    e.acc_bit(a, 15);
    e.acc_bit(b, 51);
    c.compress(t, &lf, &std::array::from_fn(|i| In::New(x[i % 4].v())), Some((x, e)))
}
/// The code of the digits, with the first one at bit `at`.
pub fn code_in(d: &[Digit], at: usize) -> Kv {
    let mut k = Kv::default();
    for (i, (a, b)) in d.iter().enumerate() {
        k.acc_bit(a, 1 << (at + 2 * i));
        k.acc_bit(b, 2 << (at + 2 * i));
    }
    k
}
/// All nodes on a path, from the leaf to the root.
pub fn climb_all(c: &mut Cx, tw: impl Fn(usize) -> u64, x: &Dv, d: &[Digit], p: &Path) -> Vec<Dv> {
    let mut v = vec![x.clone()];
    for (l, (a, b)) in d.iter().enumerate() {
        let t = c.ck(tw(l + 1));
        let n = node(c, &t, &v[l], a, b, [&p[l].1[0], &p[l].1[1]]).1;
        v.push(n);
    }
    v
}
/// The roots over two leaves at one index, with the same siblings.
pub fn update(c: &mut Cx, dom: u64, old: &Dv, new: &Dv, d: &[Digit], p: &Path) -> (Dv, Dv) {
    let (mut x, mut y) = (old.clone(), new.clone());
    for (l, (a, b)) in d.iter().enumerate() {
        let t = c.ck(app(dom, l as u64 + 1));
        let s2: Vec<u64> = hint("R5.siblings", &p[l].1.concat());
        let (u, x2) = node(c, &t, &x, a, b, [&p[l].1[0], &p[l].1[1]]);
        let (v, y2) = node(c, &t, &y, a, b, [s2[..4].try_into().unwrap(), s2[4..].try_into().unwrap()]);
        let other = [a.xor(b), not(c, a), not(c, b)];
        chk(c, "R5.siblings", |c| {
            for j in 0..3 {
                eq_if(c, &other[j], &u[4 * j..4 * j + 4], &v[4 * j..4 * j + 4]);
            }
        });
        (x, y) = (x2, y2);
    }
    (x, y)
}
/// `base::chain` in the circuit, on fresh or wired words. Returns the words and the digest.
pub fn chain_on(c: &mut Cx, dom: u64, a: &[A]) -> (Vec<Kv>, Dv) {
    let v = ins(a);
    let n = v.len();
    let mut it = v.into_iter();
    let t = c.ck(app(dom, (n as u64) << 20));
    let (w, mut s) = c.h(&t, &std::array::from_fn(|_| it.next().unwrap_or(In::Zero)));
    let mut o = w.to_vec();
    for i in 0..n.saturating_sub(12).div_ceil(8) {
        let (t, k) = (c.ck(app(dom, (n as u64) << 20 | i as u64 + 1)), s.clone());
        let r = c.h(&t, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { it.next().unwrap_or(In::Zero) }));
        o.extend_from_slice(&r.0[4..]);
        s = r.1;
    }
    o.truncate(n);
    (o, s)
}
/// One call with index `i` in the tweak.
pub fn call(c: &mut Cx, dom: u64, i: u64, a: &[A]) -> ([Kv; 12], Dv) {
    let t = c.ck(app(dom, i));
    let mut it = ins(a).into_iter();
    c.h(&t, &std::array::from_fn(|_| it.next().unwrap_or(In::Zero)))
}
