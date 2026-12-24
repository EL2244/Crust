//! The check modulo the large prime. Each row has a weight of its own, and each product is a whole entry.
use super::Big;
use super::Groups;
use super::Side;
use super::Whole;
use crate::large;
use crate::large::Six;
use crate::program::Folds;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Wire;
use crate::rule;
use crate::store::Data;
use crate::store::Store;
use crate::terms;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The Lagrange weight of node i among n at a point.
fn weight(n: usize, i: usize, at: &Six) -> Six {
    let (mut over, mut under) = (Six::embed(1), 1);
    for m in 0..n {
        if m != i {
            over = over.times(&at.minus(&Six::embed(m as u64)));
            under = large::mul(under, large::sub(i as u64, m as u64));
        }
    }
    over.scale(large::inverse(under))
}

/// The sum of w[m] v[m size + i].
fn mixed(v: &[Six], w: &[Six], size: usize, i: usize) -> Six {
    let mut sum = Six::default();
    for m in 0..w.len() {
        sum = sum.plus(&v[m * size + i].times(&w[m]));
    }
    sum
}

/// Appends the entries of one product, lane by lane.
fn products(w: &[Six], a: &[u64], b: &[u64], x: &mut Vec<Six>, y: &mut Vec<Six>) {
    for i in 0..w.len() {
        x.push(w[i].scale(a[i]));
        y.push(Six::embed(b[i]));
    }
}

/// The weighted sum of the coefficients that meet lane b.
fn meets(w: &[Six], left: &[u64], b: usize) -> Six {
    let mut sum = Six::default();
    for i in 0..w.len() {
        let term = w[i].scale(left[b - b % 256 + (b + i) % 256]);
        sum = if b % 256 + i < 256 { sum.plus(&term) } else { sum.minus(&term) };
    }
    sum
}

/// Appends one entry for each lane of the right side of a star.
fn star(w: &[Six], left: &[u64], right: &[u64], x: &mut Vec<Six>, y: &mut Vec<Six>) {
    for b in 0..right.len() {
        x.push(meets(w, left, b));
        y.push(Six::embed(right[b]));
    }
}

impl Whole for Six {
    fn plus(&self, b: &Six) -> Six {
        Six::plus(self, b)
    }

    fn minus(&self, b: &Six) -> Six {
        Six::minus(self, b)
    }

    fn times(&self, b: &Six) -> Six {
        Six::times(self, b)
    }

    fn draw_many(s: &mut Stream, count: usize, out: &mut Vec<Six>) {
        for _ in 0..count {
            out.push(Six::draw(s));
        }
    }

    fn node(m: usize) -> Six {
        Six::embed(m as u64)
    }

    fn is_node(&self) -> bool {
        (self.0[0] < 15) & (self.0[1] | self.0[2] | self.0[3] | self.0[4] | self.0[5] == 0)
    }

    fn basis(n: usize, at: &Six) -> Vec<Six> {
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(weight(n, i, at));
        }
        out
    }

    fn dot(a: &[Six], b: &[Six]) -> Six {
        let mut out = Six::default();
        for i in 0..a.len() {
            out = out.plus(&a[i].times(&b[i]));
        }
        out
    }

    fn of(data: &Data) -> &[Six] {
        data.large()
    }

    fn wrap(v: Vec<Six>) -> Data {
        Data::Large(v)
    }

    fn mix(v: &mut [Six], w: &[Six], size: usize, count: usize) {
        for i in 0..count {
            v[i] = mixed(v, w, size, i);
        }
    }
}

impl Big for Six {
    const PACK: usize = 1;

    fn rows(_: &Plan, store: &Store, line: &Line, weights: &[Six], products: bool) -> Six {
        let (mut rows, mut out) =
            (terms::large::evaluate(store, line.count, &line.form, products), Six::default());
        if let Some(a) = line.wire {
            terms::large::take_residues(&mut rows, store.point(a).wide());
        }
        if let Some(a) = line.public {
            terms::large::take_residues(&mut rows, store.public(a).wide());
        }
        for i in 0..rows.len() {
            out = out.plus(&weights[i].scale(rows[i]));
        }
        rows.zeroize();
        out
    }

    /// The products of a line, and then one entry for each lane of the right side of its star.
    fn joined(_: &Plan, store: &Store, line: &Line, w: &[Six], x: &mut Vec<Six>, y: &mut Vec<Six>) -> Six {
        for t in 0..line.form.products.len() {
            let (a, b) = line.form.products[t];
            products(&w[..line.count], store.point(a).wide(), store.point(b).wide(), x, y);
        }
        if let Some((left, right)) = line.form.star {
            star(&w[..line.count], store.point(left).wide(), store.point(right).wide(), x, y);
        }
        Six::default()
    }

    fn cross(_: &Plan, _: &Store, _: &Groups<Six>) -> Vec<Six> {
        Vec::new()
    }

    fn fold(_: &Plan, _: &Store, _: &Groups<Six>, _: &[Six], _: &[Six], _: &mut Vec<Six>, _: &mut Vec<Six>) {}

    fn second(_: &Plan, _: &Store, _: &Groups<Six>, _: &[Six], _: &mut [Six]) {}
}

/// The entries of a line.
fn entries(plan: &Plan, line: &Line) -> usize {
    let lanes = if let Some((_, s)) = line.form.star { plan.count(s) } else { 0 };
    line.count * line.form.products.len() + lanes
}

/// The weights of the rows of a line.
fn weights(line: &Line, coins: &mut Stream, without: u64) -> Vec<Six> {
    let mut w = Vec::new();
    Six::draw_many(coins, line.count, &mut w);
    if rule::off(without, rule::ROW_WEIGHTS | line.rule) {
        w.fill(Six::embed((without & line.rule == 0) as u64));
    }
    w
}

/// The point of the last mask.
fn last(store: &Store, mask: Wire, without: u64) -> Six {
    if rule::off(without, rule::LAST_MASK) { Six::default() } else { store.point(mask).large()[0] }
}

/// The claim on all lines.
pub(super) fn batch(
    plan: &Plan,
    folds: &Folds,
    store: &Store,
    coins: &mut Stream,
    without: u64,
) -> Side<Six> {
    let (folded, mut sum, mut room) = (!folds.blocks.is_empty(), Six::default(), 1);
    for i in 0..if folded { folds.small.len() } else { 0 } {
        room += entries(plan, &plan.lines[folds.small[i]]);
    }
    let (mut x, mut y) = (Vec::with_capacity(room), Vec::with_capacity(room));
    for i in 0..folds.small.len() {
        let line = &plan.lines[folds.small[i]];
        let w = weights(line, coins, without);
        sum = sum.plus(&Six::rows(plan, store, line, &w, !folded));
        if folded {
            Six::joined(plan, store, line, &w, &mut x, &mut y);
        }
    }
    if let Some((mask, _)) = folds.last {
        x.push(last(store, mask, without));
        y.push(Six::default());
    }
    let z = Six::default().minus(&sum);
    sum.zeroize();
    let groups = Groups { entries: Vec::new(), weights: Vec::new(), size: 0 };
    Side { groups, first: Vec::new(), x, y, z, others: Vec::new() }
}
