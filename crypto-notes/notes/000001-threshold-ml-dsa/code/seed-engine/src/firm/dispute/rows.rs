//! The rows of a check, one after another, and their terms.
use super::field::Base;
use super::field::Whole;
use super::field::pt;
use super::sums::Value;
use super::sums::View;
use super::sums::last_to;
use super::sums::lower;
use crate::bundle::add_product;
use crate::keys::Terms;
use crate::program::Dot;
use crate::program::Form;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Wire;
use crate::store::Data;
use crate::store::Store;
use crate::terms;
use crate::terms::dot;

/// The lines of a check in the order of their weights.
pub struct Rows<T> {
    pub lines: Vec<usize>,
    /// The first weight of each line.
    pub starts: Vec<usize>,
    pub weights: Vec<T>,
    /// The rows before each line, and the rows of all.
    pub before: Vec<usize>,
}

fn xor(out: &mut [u64], x: &[u64]) {
    for i in 0..x.len() {
        out[i] ^= x[i];
    }
}

fn bit_points(store: &Store, base: Base, line: &Line) -> Vec<u64> {
    let mut out = vec![0u64; base.e.m * line.count.div_ceil(64)];
    if let Some(d) = &line.dot {
        dot::points(store, d, base.e, &mut out);
    }
    for t in 0..line.form.products.len() {
        let (a, b) = line.form.products[t];
        add_product(base.e, &mut out, store.point(a).words(), store.point(b).words());
    }
    if let Some(w) = line.form.linear {
        xor(&mut out, store.point(w).words());
    }
    if let Some(w) = line.wire {
        xor(&mut out, store.point(w).words());
    }
    if let Some(p) = line.public {
        xor(&mut out, store.public(p).words());
    }
    out
}

fn add_wide(out: &mut [u64], x: &[u64]) {
    for i in 0..x.len() {
        out[i] = out[i].wrapping_add(x[i]);
    }
}

fn sub_wide(out: &mut [u64], x: &[u64]) {
    for i in 0..x.len() {
        out[i] = out[i].wrapping_sub(x[i]);
    }
}

fn wide_points(store: &Store, base: Base, line: &Line, n: usize) -> Vec<u64> {
    let mut out = vec![0u64; base.e.m * line.count];
    for t in 0..line.form.products.len() {
        let (a, b) = line.form.products[t];
        crate::lam::add_product(base.e, &mut out, store.point(a).wide(), store.point(b).wide(), n);
    }
    if let Some(w) = line.form.linear {
        add_wide(&mut out, store.point(w).wide());
    }
    if let Some(p) = line.public {
        sub_wide(&mut out, store.public(p).wide());
    }
    out
}

fn add_residues(base: Base, out: &mut [u32], x: &[u32]) {
    for i in 0..x.len() {
        out[i] = base.add(pt(out[i]), pt(x[i]))[0] as u32;
    }
}

fn sub_residues(base: Base, out: &mut [u32], x: &[u32]) {
    for i in 0..x.len() {
        out[i] = base.sub(pt(out[i]), pt(x[i]))[0] as u32;
    }
}

fn residue_points(store: &Store, base: Base, line: &Line) -> Vec<u32> {
    let mut out = terms::evaluate(store, line.ring, line.count, &line.form).residues().to_vec();
    if let Some(d) = &line.dot {
        add_residues(base, &mut out, &dot::shorts(store, d, None));
    }
    if let Some(w) = line.wire {
        sub_residues(base, &mut out, store.point(w).residues());
    }
    if let Some(p) = line.public {
        sub_residues(base, &mut out, store.public(p).residues());
    }
    out
}

/// The points of the rows of a small line in its own slot.
fn points(store: &Store, base: Base, line: &Line) -> Data {
    match line.ring {
        Ring::Bit => Data::Words(bit_points(store, base, line)),
        Ring::Z(n) => Data::Wide(wide_points(store, base, line, n)),
        _ => Data::Residues(residue_points(store, base, line)),
    }
}

/// The weighted lanes from..to of a vector whose groups lie along the basis.
fn grouped<T: Whole>(base: Base, data: &Data, count: usize, w: &[T], from: usize, to: usize) -> T {
    let (mut out, mut at) = (T::default(), from);
    while at < to {
        let next = (at / T::PACK + 1) * T::PACK;
        let end = if next < to { next } else { to };
        out = out.plus(&w[at / T::PACK].times(&T::group(base, data, count, at, end)));
        at = end;
    }
    out
}

/// The factor of a row, from the weights of its line.
pub fn factor<T: Whole>(line: &Line, w: &[T], lane: usize) -> T {
    if line.ring.whole() {
        return w[lane];
    }
    let Some(d) = line.dot else { return w[lane / T::PACK].times(&T::power(lane % T::PACK)) };
    let (entry, o, turned) = (lane / d.outer, lane % d.outer, d.checked(T::PACK).0.cols != d.cols);
    let (r, c) = if turned { (entry % d.cols, entry / d.cols) } else { (entry / d.cols, entry % d.cols) };
    w[r * d.outer + o].times(&T::power(c))
}

/// The lanes that a row reads: pairs of factors, and then linear parts with their signs and slots.
pub struct Reads {
    pub lanes: Vec<(Wire, usize)>,
    pub pairs: usize,
    /// For each linear part, whether it is subtracted, and its slot.
    pub linear: Vec<(bool, usize)>,
}

/// Appends the pairs of factors of a lane of a dot.
fn dot_reads(plan: &Plan, d: Dot, lane: usize, lanes: &mut Vec<(Wire, usize)>) {
    let (entry, o) = (lane / d.outer, lane % d.outer);
    let sizes = [plan.count(d.left.wire) / d.outer, plan.count(d.right.wire) / d.outer];
    for b in 0..d.inner {
        let sides = (d.left.entry(entry / d.cols, b, sizes[0]), d.right.entry(entry % d.cols, b, sizes[1]));
        if let (Some(x), Some(y)) = sides {
            lanes.push((d.left.wire, x * d.outer + o));
            lanes.push((d.right.wire, y * d.outer + o));
        }
    }
}

impl Reads {
    /// Appends count lanes of the linear part, one for each slot from slot on.
    fn across(&mut self, w: Wire, lane: usize, slot: usize, count: usize) {
        for s in 0..count {
            self.lanes.push((w, lane + s));
            self.linear.push((false, slot + s));
        }
    }
}

pub fn reads(plan: &Plan, line: &Line, lane: usize) -> Reads {
    let (mut lanes, slot) = (Vec::new(), line.slot.unwrap_or(0));
    for t in 0..line.form.products.len() {
        lanes.push((line.form.products[t].0, lane));
        lanes.push((line.form.products[t].1, lane));
    }
    if let Some(d) = line.dot {
        dot_reads(plan, d, lane, &mut lanes);
    }
    let mut out = Reads { pairs: lanes.len() / 2, lanes, linear: Vec::new() };
    if let Some(w) = line.form.linear {
        out.across(w, lane, slot, if line.slot.is_none() { plan.count(w) } else { 1 });
    }
    for k in 0..line.parts.len() {
        out.lanes.push((line.parts[k], lane));
        out.linear.push((false, plan.nodes[line.parts[k].0].slot));
    }
    if let Some(w) = line.wire {
        out.lanes.push((w, lane));
        out.linear.push((true, slot));
    }
    out
}

/// The parts of a row by slot, from one party's claims on its lanes. The reply of an open place is left out.
pub fn parts<T: Whole>(terms: &Terms, line: &Line, r: &Reads, claims: &[Value<T>]) -> Vec<Value<T>> {
    let (base, slot) = (Base::of(terms, T::RING), line.slot.unwrap_or(0));
    let mut out = vec![Value::<T>::default(); terms.slots];
    for t in 0..r.pairs {
        let (a, b) = (&claims[2 * t], &claims[2 * t + 1]);
        out[slot].small = base.add(out[slot].small, base.mul(a.small, b.small));
        out[slot].whole = out[slot].whole.plus(&a.whole.times(&b.whole));
    }
    for k in 0..r.linear.len() {
        let ((less, s), x) = (r.linear[k], claims[2 * r.pairs + k]);
        let x = if less { x } else { Value::default().minus(base, &x) };
        out[s] = out[s].minus(base, &x);
    }
    out
}

/// Adds a row of whole values, times its weight, to the sums by slot.
fn add_row<T: Whole>(v: View, line: &Line, lane: usize, w: &T, sums: &mut [T]) {
    let (r, mut claims, slot) = (reads(v.plan, line, lane), Vec::new(), line.slot.unwrap_or(0));
    for k in 0..r.lanes.len() {
        claims.push(Value::whole(T::of(v.store.point(r.lanes[k].0))[r.lanes[k].1]));
    }
    let mut row = parts(&v.plan.terms, line, &r, &claims);
    if let Some(p) = line.public {
        row[slot].whole = row[slot].whole.minus(&T::of(v.store.public(p))[lane]);
    }
    for s in 0..sums.len() {
        sums[s] = sums[s].plus(&w.times(&row[s].whole));
    }
}

/// The weighted lanes from..to of a further part of a small line.
fn part<T: Whole>(v: View, line: &Line, part: Wire, w: &[T], (from, to): (usize, usize)) -> T {
    if from == 0 && to == line.count {
        let plain = Line::plain((line.ring, line.count), Form::linear(part), (None, None), None, 0);
        T::rows(v.plan, v.store, &plain, w, false)
    } else {
        grouped(Base::of(&v.plan.terms, T::RING), v.store.point(part), line.count, w, from, to)
    }
}

/// All weighted rows of a small line in its own slot.
fn all_rows<T: Whole>(v: View, line: &Line, w: &[T]) -> T {
    if line.dot.is_none() {
        return T::rows(v.plan, v.store, line, w, true);
    }
    let (mut x, mut y) = (Vec::new(), Vec::new());
    T::joined(v.plan, v.store, line, w, &mut x, &mut y).plus(&T::dot(&x, &y))
}

/// The weighted rows from..to of such a line, from their points.
fn some_rows<T: Whole>(base: Base, line: &Line, points: &Data, w: &[T], (from, to): (usize, usize)) -> T {
    if line.dot.is_none() {
        return grouped(base, points, line.count, w, from, to);
    }
    T::lanes(base, points, line.count, from, &factors(line, w, from, to))
}

fn factors<T: Whole>(line: &Line, w: &[T], from: usize, to: usize) -> Vec<T> {
    let mut out = Vec::with_capacity(to - from);
    for lane in from..to {
        out.push(factor(line, w, lane));
    }
    out
}

/// The same for line number i of a list. kept holds the points of the line that was cut last.
fn own_rows<T: Whole>(
    v: View,
    (line, i): (&Line, usize),
    w: &[T],
    range: (usize, usize),
    kept: &mut Kept,
) -> T {
    if range.0 == 0 && range.1 == line.count {
        return all_rows(v, line, w);
    }
    let base = Base::of(&v.plan.terms, T::RING);
    if kept.0 != i {
        *kept = (i, points(v.store, base, line));
    }
    some_rows(base, line, &kept.1, w, range)
}

/// Adds the weighted lanes of the further parts of a small line to the sums by slot.
fn add_parts<T: Whole>(
    v: View,
    (line, parts): (&Line, &[Wire]),
    w: &[T],
    range: (usize, usize),
    sums: &mut [T],
) {
    for k in 0..parts.len() {
        let s = v.plan.nodes[parts[k].0].slot;
        sums[s] = sums[s].plus(&part(v, line, parts[k], w, range));
    }
}

/// The same for rows of whole values.
fn add_rows<T: Whole>(v: View, line: &Line, w: &[T], (from, to): (usize, usize), sums: &mut [T]) {
    for lane in from..to {
        add_row(v, line, lane, &w[lane], sums);
    }
}

/// The number of a line, and the points of its rows.
type Kept = (usize, Data);

impl<T: Whole> Rows<T> {
    pub fn new(plan: &Plan, lines: Vec<usize>, starts: Vec<usize>, weights: Vec<T>) -> Rows<T> {
        let mut before = vec![0];
        for i in 0..lines.len() {
            before.push(before[i] + plan.lines[lines[i]].count);
        }
        Rows { lines, starts, weights, before }
    }

    pub fn len(&self) -> usize {
        self.before[self.lines.len()]
    }

    /// The number of the line of a row in the list, and its lane. Of equal starts it takes the last, and lines have rows.
    pub fn find(&self, row: usize) -> (usize, usize) {
        let i = last_to(&self.before, row);
        (i, row - self.before[i])
    }

    /// Adds the weighted rows in a range of line number i to the sums by slot.
    fn add(&self, v: View, i: usize, range: (usize, usize), kept: &mut Kept, sums: &mut [T]) {
        let (line, w) = (&v.plan.lines[self.lines[i]], &self.weights[self.starts[i]..]);
        if line.ring.whole() {
            return add_rows(v, line, w, range, sums);
        }
        let slot = line.slot.unwrap_or(0);
        add_parts(v, (line, &line.parts), w, range, sums);
        sums[slot] = sums[slot].plus(&own_rows(v, (line, i), w, range, kept));
    }

    /// The weighted rows from..to, by slot.
    fn range(&self, v: View, slots: usize, (from, to): (usize, usize), kept: &mut Kept) -> Vec<T> {
        let (mut sums, mut at) = (vec![T::default(); slots], from);
        while at < to {
            let (i, lane) = self.find(at);
            let end = lower(to, self.before[i + 1]);
            self.add(v, i, (lane, end - self.before[i]), kept, &mut sums);
            at = end;
        }
        sums
    }

    /// A party's terms on the ranges between these cuts, under a factor for each slot.
    pub fn terms(&self, v: View, cuts: &[usize], factors: &[T]) -> Vec<T> {
        let (mut out, mut kept) = (Vec::with_capacity(cuts.len()), (usize::MAX, Data::None));
        for k in 0..cuts.len() - 1 {
            out.push(T::dot(factors, &self.range(v, factors.len(), (cuts[k], cuts[k + 1]), &mut kept)));
        }
        out
    }
}
