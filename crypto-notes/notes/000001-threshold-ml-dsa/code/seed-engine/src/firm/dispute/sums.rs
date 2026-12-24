//! Sums of lanes with public factors, which the search cuts.
use super::Held;
use super::Outer;
use super::Read;
use super::field::Base;
use super::field::Pt;
use super::field::Whole;
use super::field::pt;
use super::field::width;
use crate::hash::Digest;
use crate::k::K;
use crate::link::trace::Trace;
use crate::program::Line;
use crate::program::Op;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Ring;
use crate::program::Step;
use crate::program::Wire;
use crate::program::firm::Summed;
use crate::store::Data;
use crate::store::Store;
use std::collections::BTreeSet;

/// What both sides of a search read. A party's store has points too.
#[derive(Clone, Copy)]
pub struct View<'a> {
    pub plan: &'a Plan,
    pub store: &'a Store,
    pub rid: &'a Digest,
    pub views: &'a [Digest],
    pub without: u64,
}

/// What is computed once from a view.
pub struct Cache {
    /// For each wire that a reply gives, its mask and the reply, and for each such mask this wire and the reply.
    pub shown: Vec<Option<(Wire, Public)>>,
    pub masks: Vec<Option<(Wire, Public)>>,
    /// The place of each line, and the line of each place.
    pub places: Vec<Option<usize>>,
    pub lines: Vec<Option<usize>>,
    trace: Option<Trace>,
}

/// A wire or its mask, with a reply.
type Pairs = Vec<Option<(Wire, Public)>>;

/// Notes the further wires that the reply p of a place gives.
fn also(step: &Step, p: Public, shown: &mut Pairs, masks: &mut Pairs) {
    for k in 0..step.also.len() {
        let (mask, out) = step.also[k];
        (shown[out.0], masks[mask.0]) = (Some((mask, p)), Some((out, p)));
    }
}

/// The place of a line, by its wire or else by its reply.
fn place(line: &Line, by_wire: &[Option<usize>], by_public: &[Option<usize>]) -> Option<usize> {
    match (line.wire, line.public) {
        (Some(w), _) => by_wire[w.0],
        (_, Some(p)) => by_public[p.0],
        _ => None,
    }
}

impl Cache {
    pub fn new(plan: &Plan) -> Cache {
        let (mut shown, mut masks) = (vec![None; plan.nodes.len()], vec![None; plan.nodes.len()]);
        let (mut by_wire, mut by_public) = (vec![None; plan.nodes.len()], vec![None; plan.publics.len()]);
        for i in 0..plan.steps.len() {
            let step = &plan.steps[i];
            if let (Some(mask), Some(out), Some(p)) = (step.mask, step.out, step.public) {
                (shown[out.0], masks[mask.0], by_wire[out.0]) = (Some((mask, p)), Some((out, p)), Some(i));
                also(step, p, &mut shown, &mut masks);
            } else if let Some(p) = step.public {
                by_public[p.0] = Some(i);
            }
        }
        let (mut places, mut lines) = (vec![None; plan.lines.len()], vec![None; plan.steps.len()]);
        for i in 0..plan.lines.len() {
            places[i] = place(&plan.lines[i], &by_wire, &by_public);
            if let Some(place) = places[i] {
                lines[place] = Some(i);
            }
        }
        Cache { shown, masks, places, lines, trace: None }
    }

    /// The coefficients of the link. None if the plan has no link.
    pub fn link(&mut self, v: View) -> Option<&Trace> {
        if let (None, Some(link)) = (&self.trace, &v.plan.link) {
            self.trace = Some(Trace::new(v.plan, v.rid, &v.views[link.after + 3], v.store, v.without));
        }
        self.trace.as_ref()
    }
}

/// The last place in a rising list whose entry is at most x. The first entry is.
pub fn last_to(list: &[usize], x: usize) -> usize {
    let (mut low, mut high) = (0, list.len());
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if list[middle] <= x {
            low = middle;
        } else {
            high = middle;
        }
    }
    low
}

/// A value of a claim. A small value stands in both forms.
#[derive(Clone, Copy, Default)]
pub struct Value<T> {
    pub small: Pt,
    pub whole: T,
}

impl<T: Whole> Value<T> {
    pub fn small(base: Base, a: Pt) -> Value<T> {
        Value { small: a, whole: T::small(base, a) }
    }

    pub fn whole(x: T) -> Value<T> {
        Value { small: [0; 8], whole: x }
    }

    /// Lane i of a vector in a ring.
    pub fn of(base: Base, ring: Ring, data: &Data, count: usize, i: usize) -> Value<T> {
        if ring.whole() {
            Value::whole(T::of(data)[i])
        } else {
            Value::small(base, base.lane(data, count, i))
        }
    }

    pub fn minus(&self, base: Base, b: &Value<T>) -> Value<T> {
        Value { small: base.sub(self.small, b.small), whole: self.whole.minus(&b.whole) }
    }

    pub fn put(&self, base: Base, whole: bool, out: &mut Vec<u8>) {
        if whole { self.whole.put(out) } else { base.put(self.small, out) }
    }

    /// As one lane of points.
    pub fn data(&self, base: Base, ring: Ring) -> Data {
        if ring.whole() {
            return T::wrap(vec![self.whole]);
        }
        if width(ring).is_some() {
            return Data::Wide(self.small[..base.e.m].to_vec());
        }
        if ring != Ring::Bit {
            return Data::Residues(vec![self.small[0] as u32]);
        }
        Data::Words(planes(self.small[0], base.e.m))
    }
}

/// The low m bits, one in each word.
fn planes(x: u64, m: usize) -> Vec<u64> {
    let mut out = vec![0; m];
    for c in 0..m {
        out[c] = (x >> c) & 1;
    }
    out
}

/// A party's point on a lane. A mask that has moved into its wire is this wire less the reply.
pub fn point<T: Whole>(v: View, cache: &Cache, w: Wire, lane: usize) -> Value<T> {
    let (node, base) = (&v.plan.nodes[w.0], Base::of(&v.plan.terms, T::RING));
    if let (false, Some((out, p))) = (v.store.point(w).is_some(), cache.masks[w.0]) {
        let reply = Value::of(base, node.ring, v.store.public(p), node.count, lane);
        return Value::of(base, node.ring, v.store.point(out), node.count, lane).minus(base, &reply);
    }
    Value::of(base, node.ring, v.store.point(w), node.count, lane)
}

/// Lanes first..first + count of a wire. Lane i has the factor scale times entry one + i of the table, and times entry
/// two + i.
#[derive(Clone, Copy)]
pub struct Block<T> {
    pub wire: Wire,
    pub first: usize,
    pub count: usize,
    pub scale: T,
    pub one: Option<usize>,
    pub two: Option<usize>,
}

/// Blocks, then carried residues, and a constant.
pub struct Sum<T> {
    blocks: Vec<Block<T>>,
    /// The lanes before each block, and the lanes of all.
    starts: Vec<usize>,
    pub table: Vec<T>,
    pub carried: Vec<(usize, T)>,
    pub constant: T,
}

impl<T: Whole> Sum<T> {
    pub fn new() -> Sum<T> {
        let (blocks, table, carried) = (Vec::new(), Vec::new(), Vec::new());
        Sum { blocks, starts: vec![0], table, carried, constant: T::default() }
    }

    pub fn push(&mut self, b: Block<T>) {
        self.starts.push(self.starts[self.blocks.len()] + b.count);
        self.blocks.push(b);
    }

    /// Adds a lane with its factor.
    pub fn lane(&mut self, wire: Wire, first: usize, scale: T) {
        self.push(Block { wire, first, count: 1, scale, one: None, two: None });
    }

    /// Adds all lanes of a wire with their factors.
    pub fn wire(&mut self, wire: Wire, factors: &[T]) {
        let (one, count) = (Some(self.table.len()), factors.len());
        self.table.extend_from_slice(factors);
        self.push(Block { wire, first: 0, count, scale: T::node(1), one, two: None });
    }

    /// Its terms.
    pub fn len(&self) -> usize {
        self.starts[self.blocks.len()] + self.carried.len()
    }

    /// The factor of lane i of a block, with this scale.
    fn factor(&self, b: &Block<T>, scale: T, i: usize) -> T {
        let mut out = scale;
        if let Some(at) = b.one {
            out = out.times(&self.table[at + i]);
        }
        if let Some(at) = b.two {
            out = out.times(&self.table[at + i]);
        }
        out
    }

    /// Term i and its factor.
    pub fn term(&self, i: usize) -> (Read, T) {
        let (b, lanes) = (last_to(&self.starts, i), self.starts[self.blocks.len()]);
        if i >= lanes {
            return (Read::Carried(self.carried[i - lanes].0), self.carried[i - lanes].1);
        }
        let (block, k) = (&self.blocks[b], i - self.starts[b]);
        (Read::Lane(block.wire, block.first + k), self.factor(block, block.scale, k))
    }

    /// The factors of the lanes from..to of a block, less its scale.
    fn factors(&self, b: &Block<T>, from: usize, to: usize) -> Vec<T> {
        let mut out = Vec::new();
        for i in from..to {
            out.push(self.factor(b, T::node(1), i));
        }
        out
    }

    /// The factors of a block times the lanes of a vector.
    pub fn weigh(
        &self,
        v: View,
        b: &Block<T>,
        (data, shape): (&Data, (Ring, usize)),
        (from, to): (usize, usize),
    ) -> T {
        let (base, first) = (Base::of(&v.plan.terms, T::RING), b.first + from);
        let sum = match alone(b) {
            Some(at) => weighed(base, &self.table[at + from..at + to], data, shape, first),
            None => weighed(base, &self.factors(b, from, to), data, shape, first),
        };
        sum.times(&b.scale)
    }

    /// Adds a party's point of a range of a block.
    fn add(&self, v: View, cache: &Cache, sum: T, block: &Block<T>, range: (usize, usize)) -> T {
        let node = &v.plan.nodes[block.wire.0];
        let shape = (node.ring, node.count);
        match (v.store.point(block.wire).is_some(), cache.masks[block.wire.0]) {
            (false, Some((w, p))) => {
                let shown = self.weigh(v, block, (v.store.point(w), shape), range);
                sum.plus(&shown).minus(&self.weigh(v, block, (v.store.public(p), shape), range))
            }
            _ => sum.plus(&self.weigh(v, block, (v.store.point(block.wire), shape), range)),
        }
    }

    /// A party's point of the terms from..to.
    pub fn part<H: Held>(&self, v: View, cache: &Cache, held: &H, from: usize, to: usize) -> Option<T> {
        let (mut out, mut at, lanes) = (T::default(), from, self.starts[self.blocks.len()]);
        while (at < to) & (at < lanes) {
            let b = last_to(&self.starts, at);
            let (block, start) = (&self.blocks[b], self.starts[b]);
            let end = lower(to, start + block.count);
            out = self.add(v, cache, out, block, (at - start, end - start));
            at = end;
        }
        for i in at..to {
            let (number, factor) = self.carried[i - lanes];
            let x = carried(held, T::SMALL, number)?;
            out = out.plus(&factor.times(&T::small(Base::of(&v.plan.terms, T::RING), x)));
        }
        Some(out)
    }
}

/// The place of the factors of a block in the table, if they stand in one place.
fn alone<T>(b: &Block<T>) -> Option<usize> {
    if b.two.is_none() { b.one } else { None }
}

/// The smaller number.
pub fn lower(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// The factors times the lanes of a vector from first on.
fn weighed<T: Whole>(
    base: Base,
    factors: &[T],
    data: &Data,
    (ring, count): (Ring, usize),
    first: usize,
) -> T {
    if ring.whole() {
        T::dot(factors, &T::of(data)[first..first + factors.len()])
    } else {
        T::lanes(base, data, count, first, factors)
    }
}

/// A party's point of a carried value in a ring.
pub fn carried<H: Held>(held: &H, ring: Ring, number: usize) -> Option<Pt> {
    if width(ring).is_some() {
        return Some(ct::open(held.carried_wide(number)?));
    }
    Some(pt(ct::open(held.carried(number)?)))
}

/// Whether the search ends at this wire.
pub fn basic(plan: &Plan, w: Wire) -> bool {
    let from = if let Op::Low(a) = plan.nodes[w.0].op { a } else { w };
    matches!(plan.nodes[from.0].op, Op::Drawn(..) | Op::OfSet(_))
}

/// Lanes that are still to be read, by wire and lane.
type Open = BTreeSet<(usize, usize)>;

fn toggle(set: &mut Open, w: Wire, lane: usize) {
    if !set.remove(&(w.0, lane)) {
        set.insert((w.0, lane));
    }
}

fn bit(store: &Store, p: Public, lane: usize) -> u32 {
    (store.public(p).words()[lane / 64] >> (lane % 64)) as u32 & 1
}

fn toggle_all(open: &mut Open, parts: &[Wire], lane: usize) {
    for i in 0..parts.len() {
        toggle(open, parts[i], lane);
    }
}

/// The lane of the part of a joined wire in which this lane lies.
fn toggle_part(open: &mut Open, parts: &[(Wire, usize, usize)], lane: usize) {
    let mut left = lane;
    for i in 0..parts.len() {
        if left < parts[i].2 {
            toggle(open, parts[i].0, parts[i].1 + left);
            left = usize::MAX;
        } else if left != usize::MAX {
            left -= parts[i].2;
        }
    }
}

/// Lane number picked among these wires, end to end.
fn toggle_pick(open: &mut Open, plan: &Plan, from: &[Wire], picked: usize) {
    let mut left = picked;
    for i in 0..from.len() {
        if left < plan.count(from[i]) {
            toggle(open, from[i], left);
            left = usize::MAX;
        } else if left != usize::MAX {
            left -= plan.count(from[i]);
        }
    }
}

/// Puts the lanes that a lane reads in its place, and gives its constant. None if it is drawn, given or shown.
fn down(v: View, open: &mut Open, at: usize, lane: usize) -> Option<u32> {
    match &v.plan.nodes[at].op {
        Op::Xor(a, b) => {
            toggle(open, *a, lane);
            toggle(open, *b, lane);
            Some(0)
        }
        Op::Not(a) => {
            toggle(open, *a, lane);
            Some(1)
        }
        Op::And(a, p) => {
            if bit(v.store, *p, lane) == 1 {
                toggle(open, *a, lane);
            }
            Some(0)
        }
        Op::Flip(a, p) => {
            toggle(open, *a, lane);
            Some(bit(v.store, *p, lane))
        }
        Op::Sum(parts, one) => {
            toggle_all(open, parts, lane);
            Some(*one as u32)
        }
        Op::Concat(parts) => {
            toggle_part(open, parts, lane);
            Some(0)
        }
        Op::Pick(from, by) => {
            toggle_pick(open, v.plan, from, v.store.public(by.0).residues()[lane] as usize);
            Some(0)
        }
        Op::Zero => Some(0),
        _ => None,
    }
}

/// A lane of a sum of bits, down to the wires that are drawn, given or shown. Later wires read earlier ones only.
fn unfold<T: Whole>(v: View, w: Wire, lane: usize) -> Sum<T> {
    let (mut open, mut out, mut constant) = (BTreeSet::new(), Sum::new(), 0);
    open.insert((w.0, lane));
    while let Some((at, lane)) = open.pop_last() {
        match down(v, &mut open, at, lane) {
            Some(bit) => constant ^= bit,
            None => out.lane(Wire(at), lane, T::node(1)),
        }
    }
    out.constant = T::node(constant as usize);
    out
}

/// Elements of K in a ring that is K.
fn from_k<T: Whole>(x: &[K]) -> Vec<T> {
    T::of(&Data::K(x.to_vec())).to_vec()
}

fn from_link<T: Whole>(parts: &[(Wire, Vec<K>)], constant: K) -> Sum<T> {
    let mut out = Sum::new();
    for i in 0..parts.len() {
        out.wire(parts[i].0, &from_k(&parts[i].1));
    }
    out.constant = from_k::<T>(&[constant])[0];
    out
}

/// A lane of a given wire of the link.
fn linked<T: Whole>(v: View, cache: &mut Cache, w: Wire, lane: usize) -> Option<Sum<T>> {
    let (parts, constant) = cache.link(v)?.lane(v.plan, v.store, w, lane)?;
    Some(from_link(&parts, constant))
}

/// The sum place whose side is this wire.
fn side_of(plan: &Plan, w: Wire) -> Option<Summed> {
    let sums = super::asks::summed(plan);
    for i in 0..sums.len() {
        if plan.ties[sums[i].tie.0][0] == w {
            return Some(sums[i]);
        }
    }
    None
}

/// A lane as the signing layer reads it.
fn given<T: Whole, O: Outer>(base: Base, outer: &O, w: Wire, lane: usize) -> Sum<T> {
    let ((reads, constant), mut out) = (outer.reads(w, lane), Sum::new());
    for i in 0..reads.len() {
        match reads[i].0 {
            Read::Lane(x, l) => out.lane(x, l, T::small(base, pt(reads[i].1))),
            Read::Carried(n) => out.carried.push((n, T::small(base, pt(reads[i].1)))),
        }
    }
    out.constant = T::small(base, pt(constant));
    out
}

fn is_given(op: &Op) -> bool {
    matches!(op, Op::Given)
}

/// A lane of a wire that is neither basic nor shown, as a sum. None if nothing says what it reads.
pub fn expand<T: Whole, O: Outer>(
    v: View,
    cache: &mut Cache,
    outer: &O,
    w: Wire,
    lane: usize,
) -> Option<Sum<T>> {
    let (node, base) = (&v.plan.nodes[w.0], Base::of(&v.plan.terms, T::RING));
    if !is_given(&node.op) {
        return if node.ring == Ring::Bit && cache.shown[w.0].is_none() {
            Some(unfold(v, w, lane))
        } else {
            None
        };
    }
    if w.0 >= v.plan.own_wires {
        return linked(v, cache, w, lane);
    }
    if node.ring.whole() {
        return None;
    }
    let Some(one) = side_of(v.plan, w) else { return Some(given(base, outer, w, lane)) };
    let mut out = Sum::new();
    out.lane(one.mu, lane, T::node(1));
    out.constant = T::small(base, pt(v.store.public(v.plan.steps[one.place.0].public?).residues()[lane]));
    Some(out)
}
