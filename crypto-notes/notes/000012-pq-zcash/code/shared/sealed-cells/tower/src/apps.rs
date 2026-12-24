//! The applications of the tower's steps (A.3 of the sealed-cell design).
use base::{bit, chk, hk_in, kdom, seld, val, A::{N, W}, Dg, Z};
use prover::{circuit::*, field::kinv, hash::LF};
use std::any::Any;
use step::App;

/// A value and its way up to the tree u: (side, sibling) for each node, and one word for each point at which the climb may stop.
#[derive(Clone, Default)]
pub struct Climb { pub value: Dg, pub path: Vec<(u64, Dg)>, pub stop: Vec<u64>, /** attacks: both inputs of the first node */ pub raw: Option<[Dg; 2]> }
/// The prover's choices. Bits are words, so that tests can set other values.
#[derive(Clone, Default)]
pub struct Choices {
    /// the bits of the value lane and of the authority lane; in a Canon step, of the trees u and t
    pub bits: [Vec<u64>; 2],
    /// Zip: the halves of each child's root
    pub halves: Vec<(Dg, Dg)>,
    pub climbs: Vec<Climb>,
    /// Canon: export sn(t, Z)
    pub lone: u64,
}
fn choices(w: Option<&dyn Any>) -> &Choices {
    static NONE: std::sync::OnceLock<Choices> = std::sync::OnceLock::new();
    w.map_or_else(|| NONE.get_or_init(Choices::default), |w| w.downcast_ref().expect("the witness of a tower step"))
}
fn sn(c: &mut Cx, l: &Dv, r: &Dv) -> Dv { hk_in(c, "st", &[W(l), W(r)]).1 }
/// One level of a tree; bits from..
fn level(c: &mut Cx, v: &[Dv], bits: &[u64], from: usize) -> Vec<Dv> {
    v.chunks(2).enumerate().map(|(i, p)| {
        let b = bit(c, "tower.tree.bit", *bits.get(from + i).unwrap_or(&0));
        let j = sn(c, &p[0], &p[1]);
        seld(c, &b, &p[0], &j)
    }).collect()
}
fn tree(c: &mut Cx, v: &[Dv], bits: &[u64]) -> Dv {
    let (mut v, mut from) = (v.to_vec(), 0);
    while v.len() > 1 { let n = v.len() / 2; v = level(c, &v, bits, from); from += n; }
    v.pop().unwrap()
}

/// A first-level step. Each copy has a slot for a value proof and, if authority is set, one for an authority proof.
pub struct First { pub authority: bool }
impl App for First {
    fn run(&self, c: &mut Cx, roots: &[Dv], w: Option<&dyn Any>) -> Dv {
        let w = choices(w);
        if !self.authority { let (v, z) = (tree(c, roots, &w.bits[0]), c.cd(&Z)); return sn(c, &v, &z); }
        let values: Vec<Dv> = roots.iter().step_by(2).cloned().collect();
        let wrapped: Vec<Dv> = roots.iter().skip(1).step_by(2).enumerate().map(|(i, y)| c.copy(i, |c| {
            let kind = c.ck(5);
            let a = hk_in(c, "st", &[W(&[kind]), W(y)]).1;
            if base::on("tower.au") { a } else { y.clone() }
        })).collect();
        let (v, a) = (tree(c, &values, &w.bits[0]), tree(c, &wrapped, &w.bits[1]));
        sn(c, &v, &a)
    }
}

/// A Zip step joins the left halves of its children's roots, and the right halves.
pub struct Zip;
impl App for Zip {
    fn run(&self, c: &mut Cx, roots: &[Dv], w: Option<&dyn Any>) -> Dv {
        let w = choices(w);
        let (mut left, mut right) = (vec![], vec![]);
        for (i, root) in roots.iter().enumerate() {
            let (l, r) = w.halves.get(i).copied().unwrap_or_default();
            let m = c.copy(i, |c| { let (m, h) = hk_in(c, "st", &[N(&l), N(&r)]); chk(c, "tower.zip.open", |c| c.eqd(&h, root)); m });
            left.push(std::array::from_fn(|j| m[j].clone()));
            right.push(std::array::from_fn(|j| m[4 + j].clone()));
        }
        let (v, a) = (tree(c, &left, &w.bits[0]), tree(c, &right, &w.bits[1]));
        sn(c, &v, &a)
    }
}

/// A Canon step exports a tree of values that lie under the tree of its children's roots.
pub struct Canon { pub values: usize, pub climb: usize }
impl Canon {
    fn climb(&self, c: &mut Cx, u: &Dv, w: &Climb) -> Dv {
        let (key, lf, zero) = (c.cd(&kdom("st")), c.ck(LF), Kv::default());
        let value = c.digest(&w.value);
        let mut points = vec![value.clone()];
        for l in 0..self.climb {
            let (side, sibling) = w.path.get(l).copied().unwrap_or_default();
            let (cur, b) = (points[l].clone(), bit(c, "tower.climb.side", side));
            let m = w.raw.filter(|_| l == 0).unwrap_or(if side == 1 { [sibling, val(&cur)] } else { [val(&cur), sibling] });
            let place = c.ck(12).xor(&b.scale(60));
            points.push(c.compress(&zero, &lf, &std::array::from_fn(|j| if j < 4 { In::Wire(&key[j]) } else { In::New(m[j / 4 - 1][j % 4]) }), Some((&cur, place))).1);
        }
        // after the first nonzero word all are zero, and the sum is 1
        let mut sum = Kv::default();
        let stop: Vec<Kv> = (0..=self.climb).map(|l| {
            let s = c.word(*w.stop.get(l).unwrap_or(&0));
            if l > 0 { chk(c, "tower.climb.stop.one", |c| c.enforce(sum.f(), s.f(), &Fv::default())); }
            sum = sum.xor(&s); s
        }).collect();
        chk(c, "tower.climb.stop.some", |c| { let one = c.ck(1); c.eqk(&sum, &one) });
        chk(c, "tower.climb.reach", |c| {
            let low: Vec<Fv> = points.iter().map(|p| Fv::pack(&p[..3])).collect();
            let a = c.dot(stop.iter().map(|s| s.f()).zip(&low), &Fv::default());
            let b = c.dot(stop.iter().map(|s| s.f()).zip(points.iter().map(|p| p[3].f())), &Fv::default());
            c.eq(&a, &Fv::pack(&u[..3])); c.eq(&b, u[3].f());
        });
        value
    }
}
impl App for Canon {
    fn run(&self, c: &mut Cx, roots: &[Dv], w: Option<&dyn Any>) -> Dv {
        let (w, copies) = (choices(w), roots.len());
        let (each, idle) = (self.values / copies, Climb::default());
        let joined = tree(c, roots, &w.bits[0]);
        // the copies read u from words outside all copies
        let u = c.digest(&base::hint("tower.canon.u", &val(&joined)).try_into().unwrap());
        chk(c, "tower.canon.u", |c| c.eqd(&u, &joined));
        // each copy climbs its share of the values and makes their part of t
        let mut top: Vec<Dv> = (0..copies).map(|i| c.copy(i, |c| {
            let mut v: Vec<Dv> = (0..each).map(|j| self.climb(c, &u, w.climbs.get(i * each + j).unwrap_or(&idle))).collect();
            let mut from = 0;
            while v.len() > 1 { let n = v.len() / 2; v = level(c, &v, &w.bits[1], from + i * n); from += n * copies; }
            v.pop().unwrap()
        })).collect();
        let mut from = self.values - copies;
        while top.len() > 1 { let n = top.len() / 2; top = level(c, &top, &w.bits[1], from); from += n; }
        let (t, z) = (top.pop().unwrap(), c.cd(&Z));
        let (lone, b) = (sn(c, &t, &z), bit(c, "tower.canon.lone", w.lone));
        seld(c, &b, &t, &lone)
    }
}

/// The root is the child's.
pub struct Pass;
impl App for Pass { fn run(&self, _: &mut Cx, roots: &[Dv], _: Option<&dyn Any>) -> Dv { roots[0].clone() } }

/// The side word that selects neither child of a node.
pub fn no_side() -> u64 { kinv(5) }
