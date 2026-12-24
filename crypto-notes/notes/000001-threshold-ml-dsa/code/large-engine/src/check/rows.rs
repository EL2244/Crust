//! Rows: groups of products with their weights, stars, and the sums of linear terms by the way in which they are read.
use super::ring::Check;
use crate::base::Base;
use crate::base::Bit;
use crate::base::Data;
use crate::base::Held;
use crate::base::Planes;
use crate::base::Ring;
use crate::base::seen;
use crate::points;
use crate::points::Element;
use crate::program::Form;
use crate::program::Kind;
use crate::program::Node;
use crate::program::Op;
use crate::program::Plan;
use crate::program::Shape;
use crate::program::Star;
use crate::program::Step;
use crate::program::To;
use crate::program::Wire;
use crate::rule;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// A way to read the slots of a wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Read {
    /// All values, each under its weight.
    Out,
    /// One lane of slot 0, with no weight.
    Lane(usize),
    /// In each slot s under the weight of value 4 s + b: the plain value, or the trace of z^i times the element.
    Seat(usize, Option<usize>),
    /// This trace in slot 0, with no weight.
    First(usize),
    /// The equations of a domain.
    Off(Shape),
    /// The trace of each slot.
    Unit,
}

/// The rows of a ring at one party.
pub(crate) struct Rows<B: Check> {
    /// One weight for each coordinate of each slot.
    pub values: Vec<B::L>,
    /// Left and right factors and the weight of each group.
    pub left: Vec<B::Group>,
    pub right: Vec<B::Group>,
    pub weights: Vec<B::L>,
    /// Each set of a star: the star, the number of the set and its weight.
    pub sets: Vec<(Star, usize, B::L)>,
    pub reads: Vec<Read>,
    pub sums: Vec<B::Sum>,
    width: usize,
    coins: Stream,
}

impl<B: Check> Drop for Rows<B> {
    fn drop(&mut self) {
        self.left.zeroize();
        self.right.zeroize();
        self.sums.zeroize();
    }
}

/// The points of a wire of this ring.
pub(crate) fn held<B: Held>(points: &[Data], w: Wire) -> &Planes<B> {
    B::view(&points[w.0]).expect("points in the ring of the plan")
}

/// Whether the points of a node came with a slice.
pub(crate) fn sliced(op: &Op) -> bool {
    matches!(op, Op::Drawn(_) | Op::Chosen(_) | Op::Kept(_) | Op::Root(_) | Op::Iota(_))
}

/// Whether the test of form of a ring with this blind reads node i.
pub(crate) fn tested(plan: &Plan, ring: Ring, blind: Wire, i: usize) -> bool {
    plan.nodes[i].ring == ring && sliced(&plan.nodes[i].op) && i != blind.0
}

/// Trace i as a row on coordinates.
fn trace<B: Base>(i: usize) -> Element {
    let mut out = [0; 8];
    out.copy_from_slice(&points::traces::<B>()[i..i + 8]);
    out
}

/// a tensor the point.
fn outer<B: Check>(a: &B::L, point: &Element) -> B::T {
    let mut out = B::NONE;
    B::add_outer(&mut out, a, point);
    out
}

/// a in lane 0.
pub(crate) fn first_lane<B: Check>(a: &B::L) -> B::T {
    let mut out = B::NONE;
    B::set_lane(&mut out, 0, a);
    out
}

/// The weights of the coordinates of slot s from number first on, each in its lane.
fn coordinates<B: Check>(values: &[B::L], s: usize, first: usize) -> B::T {
    let (w, mut out) = (B::RING.planes(), B::NONE);
    for c in first..w {
        B::set_lane(&mut out, c, &values[w * s + c]);
    }
    out
}

/// All values of slot s, each under its weight.
fn all_values<B: Check>(values: &[B::L], s: usize) -> B::T {
    let (lanes, mut out) = (B::RING.lanes(), B::NONE);
    for b in 0..lanes {
        B::add_outer(&mut out, &values[lanes * s + b], &points::lane_out::<B>(b));
    }
    out
}

/// Each slot less slot 0, on all coordinates.
fn level<B: Check>(values: &[B::L], slots: usize, s: usize) -> B::T {
    let (w, mut out) = (B::RING.planes(), B::NONE);
    let (from, to, sign) = if s == 0 { (w, w * slots, B::neg(1)) } else { (w * s, w * (s + 1), 1) };
    for i in from..to {
        let mut row = [0; 8];
        row[i % w] = sign;
        B::add_outer(&mut out, &values[i], &row);
    }
    out
}

/// Takes a times out for lane b from a row.
fn less_out<B: Base>(row: &mut Element, a: u64, b: usize) {
    for c in 0..B::RING.planes() {
        row[c] = B::add(row[c], B::neg(B::mul(a, points::lane_out::<B>(b)[c])));
    }
}

/// Coordinate k of y - in(out(y)), as a row.
fn off_lanes<B: Base>(k: usize) -> Element {
    let mut row = points::digits(1 << k);
    for b in 0..B::RING.lanes() {
        less_out::<B>(&mut row, points::lane_in::<B>(b)[k], b);
    }
    row
}

/// The equations of lanes in slot s.
fn lane_rows<B: Check>(values: &[B::L], s: usize) -> B::T {
    let (w, mut out) = (B::RING.planes(), B::NONE);
    for k in 0..w {
        B::add_outer(&mut out, &values[w * s + k], &off_lanes::<B>(k));
    }
    out
}

/// The equations of equal slots in slot 0.
fn equal<B: Check>(values: &[B::L], slots: usize) -> B::T {
    let (w, mut out) = (B::RING.planes(), coordinates::<B>(values, 0, 1));
    for other in 1..slots {
        B::add_outer(&mut out, &values[w * other], &points::constant(B::neg(1)));
    }
    out
}

/// The equations of a domain in slot s.
fn domain<B: Check>(shape: Shape, values: &[B::L], slots: usize, s: usize) -> B::T {
    match shape {
        Shape::Plain => coordinates::<B>(values, s, 1),
        Shape::Level => level::<B>(values, slots, s),
        Shape::OneTrace if s == 0 => outer::<B>(&values[0], &trace::<B>(0)),
        Shape::Low(k) if s >= k => first_lane::<B>(&values[s]),
        Shape::Lanes => lane_rows::<B>(values, s),
        Shape::OneLanes if s == 0 => lane_rows::<B>(values, s),
        Shape::Equal if s == 0 => equal::<B>(values, slots),
        Shape::Equal => coordinates::<B>(values, s, 0),
        Shape::OnePlain if s == 0 => coordinates::<B>(values, s, 1),
        _ => B::NONE,
    }
}

/// The functional of a way to read slot s, as one element for each coordinate.
pub(crate) fn functional<B: Check>(read: Read, values: &[B::L], slots: usize, s: usize) -> B::T {
    match read {
        Read::Out => all_values::<B>(values, s),
        Read::Lane(b) if s == 0 => outer::<B>(&B::node(1), &points::lane_out::<B>(b)),
        Read::Unit => outer::<B>(&B::node(1), &trace::<B>(0)),
        Read::Seat(b, None) => outer::<B>(&values[4 * s + b], &points::lane_out::<B>(0)),
        Read::Seat(b, Some(i)) => outer::<B>(&values[4 * s + b], &trace::<B>(i)),
        Read::First(i) if s == 0 => outer::<B>(&B::node(1), &trace::<B>(i)),
        Read::Off(shape) => domain::<B>(shape, values, slots, s),
        _ => B::NONE,
    }
}

/// Adds the low bits of count values.
fn add_low<A: Base>(to: &mut [u64], x: &[A::Word], count: usize) {
    for i in 0..count {
        Bit::put(to, i, A::get(x, i));
    }
}

fn low<A: Base>(x: &Planes<A>) -> Planes<Bit> {
    let mut out = Planes::new(8, x.count);
    for c in 0..8 {
        add_low::<A>(out.plane_mut(c), x.plane(c), x.count);
    }
    out
}

/// The points modulo 2.
fn parity(x: &Data) -> Planes<Bit> {
    match x {
        Data::Small(x) => low(x),
        Data::Wide(x) => low(x),
        _ => Planes::new(8, 0),
    }
}

/// The sum of a x, b y and a constant.
fn combine<B: Base>((a, x): (u64, &Planes<B>), (b, y): (u64, &Planes<B>), constant: u64) -> Planes<B> {
    let mut out = Planes::new(x.planes, x.count);
    out.add_scaled(x, a);
    out.add_scaled(y, b);
    for i in 0..x.count {
        B::put(out.plane_mut(0), i, constant);
    }
    out
}

/// The lane and the group that hold part b of value v of a place with count lanes, on len lanes from lane from on.
fn kept<B: Check>(
    to: To,
    x: &Planes<B>,
    (count, v, b): (usize, usize, usize),
    from: usize,
    len: usize,
) -> (usize, B::Group) {
    match to {
        To::Rows => (b, B::group(x, (v * count + from) / 4, len / 4, b, 4, len)),
        To::Same(_) => (0, B::group(x, from, len, 0, 1, len)),
        To::Slots => (v % 4, B::group(x, v / 4 * count + from, len, 0, 1, len)),
        _ => (0, B::group(x, v * count + from, len, 0, 1, len)),
    }
}

/// The way to read value b in each slot, plain or by trace i, or trace i in slot 0 alone.
fn seat(to: To, first: bool, b: usize, i: usize) -> Read {
    if first { Read::First(i) } else { Read::Seat(b, to.wide().then_some(i)) }
}

/// The place of a way to read in a list, or the length of the list.
fn place_of(reads: &[Read], read: Read) -> usize {
    let mut at = 0;
    while at < reads.len() && reads[at] != read {
        at += 1;
    }
    at
}

/// The lanes under one weight, and whether the new wires are wide.
fn sizes(step: &Step, ring: Ring) -> (usize, bool) {
    let chunk = if let Some(star) = step.form.star { star.period } else { ring.degree() };
    (chunk, matches!(step.kind, Kind::Values(to, _) if to.wide()))
}

/// The single wires that a place loads.
fn loaded<'a, B: Held>(step: &Step, points: &'a [Data]) -> Option<&'a Planes<B>> {
    match (&step.kind, step.form.linear) {
        (Kind::Values(To::Load | To::Level, _), Some(w)) => Some(held::<B>(points, w)),
        _ => None,
    }
}

/// Whether a node has rows of its domain in this ring.
fn bound(node: &Node, ring: Ring) -> bool {
    let free = match node.shape {
        Shape::Whole | Shape::OneWhole => true,
        Shape::Lanes | Shape::OneLanes | Shape::OnePlain => ring == Ring::Q,
        _ => false,
    };
    let kept = if node.shape == Shape::Level { matches!(node.op, Op::Cast(_)) } else { sliced(&node.op) };
    node.ring == ring && kept && !free
}

impl<B: Check> Rows<B> {
    fn sum(&mut self, read: Read) -> usize {
        let at = place_of(&self.reads, read);
        if at == self.reads.len() {
            self.reads.push(read);
            self.sums.push(B::sum());
        }
        at
    }

    /// One weight for each run of chunk lanes.
    fn family(&mut self, count: usize, chunk: usize) -> Vec<B::L> {
        let mut out = Vec::with_capacity(count.div_ceil(chunk));
        for _ in 0..count.div_ceil(chunk) {
            out.push(B::draw_one(&mut self.coins));
        }
        out
    }

    fn linear(&mut self, read: Read, x: &Planes<B>, family: &[B::L], room: &mut B::Room) {
        let (at, n) = (self.sum(read), B::RING.degree());
        for g in 0..family.len() {
            let len = n.min(x.count - n * g);
            let mut group = B::group(x, n * g, len, 0, 1, len);
            B::add_group(&mut self.sums[at], &family[g], &group, room);
            group.zeroize();
        }
    }

    fn product(&mut self, x: &Planes<B>, y: &Planes<B>, family: &[B::L]) {
        let n = B::RING.degree();
        for g in 0..family.len() {
            let len = n.min(x.count - n * g);
            self.left.push(B::group(x, n * g, len, 0, 1, self.width));
            self.right.push(B::group(y, n * g, len, 0, 1, self.width));
            self.weights.push(family[g]);
        }
    }

    fn form(&mut self, form: &Form, points: &[Data], family: &[B::L], room: &mut B::Room) {
        for i in 0..form.products.len() {
            self.product(held(points, form.products[i].0), held(points, form.products[i].1), family);
        }
        if let Some(w) = form.linear {
            self.linear(Read::Out, held(points, w), family, room);
        }
        for g in 0..family.len() {
            if let Some(star) = form.star {
                self.sets.push((star, g, family[g]));
            }
        }
    }

    /// Adds a times a group to the sum of a way to read, and wipes the group.
    fn add(&mut self, read: Read, a: &B::L, mut group: B::Group, room: &mut B::Room) {
        let at = self.sum(read);
        B::add_group(&mut self.sums[at], a, &group, room);
        group.zeroize();
    }

    /// Minus value v of the new wires, on len lanes from lane from on under this weight, and plus the loaded wires.
    fn value(
        &mut self,
        (to, count, v): (To, usize, usize),
        (x, loaded): (&Planes<B>, Option<&Planes<B>>),
        (from, len): (usize, usize),
        by: &B::L,
        room: &mut B::Room,
    ) {
        let mut weight = B::ZERO;
        B::add_value(&mut weight, &B::times(by, &self.values[v]), B::neg(1));
        for b in 0..if to == To::Rows { 4 } else { 1 } {
            let (lane, group) = kept(to, x, (count, v, b), from, len);
            self.add(Read::Lane(lane), &weight, group, room);
        }
        if let Some(y) = loaded {
            let weight = B::times(by, &self.values[v]);
            self.add(Read::Lane(v), &weight, B::group(y, from, len, 0, 1, len), room);
        }
    }

    /// Minus the new wires of a place by values.
    fn values(
        &mut self,
        step: &Step,
        to: To,
        (x, loaded): (&Planes<B>, Option<&Planes<B>>),
        family: &[B::L],
        chunk: usize,
        room: &mut B::Room,
    ) {
        let slots = if to == To::Load { 1 } else { self.values.len() / B::RING.planes() };
        let values = slots * B::RING.lanes();
        for g in 0..family.len() {
            let (from, len) = (chunk * g, chunk.min(step.count - chunk * g));
            for v in 0..values {
                self.value((to, step.count, v), (x, loaded), (from, len), &family[g], room);
            }
        }
    }

    /// The rows of seated on len lanes from lane from on, under one weight.
    fn seat(
        &mut self,
        (to, count, per): (To, usize, usize),
        (x, loaded): (&Planes<B>, Option<&Planes<B>>),
        (from, len): (usize, usize),
        by: &B::L,
        room: &mut B::Room,
    ) {
        let (mut minus, first) = (B::ZERO, loaded.is_some());
        B::add_value(&mut minus, by, B::neg(1));
        for k in 0..if first { per } else { 4 * per } {
            let (b, i) = (k / per, k % per);
            let group = B::group(x, (b * count + from) / per, len / per, i, per, len);
            self.add(seat(to, first, b, i), &minus, group, room);
        }
        if let Some(y) = loaded {
            self.add(Read::Lane(0), by, B::group(y, from, len, 0, 1, len), room);
        }
    }

    /// Minus the new wires of a place that keeps values in their slots, and plus the single wires that it loads.
    fn seated(
        &mut self,
        (to, count, chunk): (To, usize, usize),
        (x, loaded): (&Planes<B>, Option<&Planes<B>>),
        family: &[B::L],
        room: &mut B::Room,
    ) {
        let per = if let To::Coordinates(per) = to { per } else { [1, 8][to.wide() as usize] };
        for g in 0..family.len() {
            let run = (chunk * g, chunk.min(count - chunk * g));
            self.seat((to, count, per), (x, loaded), run, &family[g], room);
        }
    }

    /// The rows of a lift in its ring: on the root, and on iota.
    fn roots(
        &mut self,
        step: &Step,
        (m, rho, iota): (usize, Wire, Wire),
        points: &[Data],
        without: u64,
        room: &mut B::Room,
    ) {
        let (n, power) = (B::RING.degree(), 1u64 << (B::RING.bits() - m));
        let (root, rho, iota) =
            (held::<B>(points, step.out), held::<B>(points, rho), held::<B>(points, iota));
        let by = [
            power * !rule::off(without, rule::ROOT_ROW) as u64,
            power * !rule::off(without, rule::IOTA_ROW) as u64,
        ];
        let family = self.family(step.count, n);
        self.product(
            &combine((by[0], root), (B::neg(by[0]), rho), 0),
            &combine((1, root), (1, rho), 1),
            &family,
        );
        let family = self.family(step.count, n);
        self.product(&combine((by[1], iota), (0, iota), 0), &combine((2, root), (0, root), 1), &family);
        self.linear(Read::Out, &combine((0, root), (0, root), by[1]), &family, room);
    }

    /// The row of a lift over bits.
    fn lifted(
        &mut self,
        step: &Step,
        (rho, formed): (Wire, bool),
        points: &[Data],
        without: u64,
        room: &mut B::Room,
    ) {
        let (mut family, mut bit) = (self.family(step.count, B::RING.degree()), parity(&points[step.out.0]));
        if formed {
            bit.add_scaled(&parity(&points[rho.0]), 1);
        }
        if rule::off(without, rule::KEPT_ROWS) {
            family.fill(B::ZERO);
        }
        self.form(&step.form, points, &family, room);
        self.linear(Read::Out, seen(&Data::Bit(bit)), &family, room);
    }

    /// The rows of a gate or of a place by values.
    fn kept(&mut self, step: &Step, points: &[Data], without: u64, room: &mut B::Room) {
        let (chunk, wide) = sizes(step, B::RING);
        let (mut family, new) =
            (self.family(step.count, chunk), held::<B>(points, Wire(step.out.0 + wide as usize)));
        if rule::off(without, rule::KEPT_ROWS) {
            family.fill(B::ZERO);
        }
        let loaded = loaded::<B>(step, points);
        if loaded.is_none() {
            self.form(&step.form, points, &family, room);
        }
        if let Kind::Values(to, _) = step.kind {
            if to == To::Packed || wide {
                self.seated((to, step.count, chunk), (new, loaded), &family, room);
            } else {
                self.values(step, to, (new, loaded), &family, chunk, room);
            }
        } else {
            self.linear(Read::Out, &combine((B::neg(1), new), (0, new), 0), &family, room);
        }
    }

    /// The rows of a place in this ring.
    fn place(&mut self, step: &Step, points: &[Data], without: u64, room: &mut B::Room) {
        if let Kind::Lift { m, rho, formed, iota, .. } = step.kind {
            if B::RING == step.ring {
                self.roots(step, (m, rho, iota), points, without, room);
            }
            if B::RING == Ring::Bit {
                self.lifted(step, (rho, formed), points, without, room);
            }
        } else if B::RING == step.ring {
            self.kept(step, points, without, room);
        }
    }

    /// All rows, under the coins of the notes.
    pub fn of(
        plan: &Plan,
        points: &[Data],
        width: usize,
        mut coins: Stream,
        without: u64,
        room: &mut B::Room,
    ) -> Rows<B> {
        let (ring, n, mut values) = (B::RING, B::RING.degree(), Vec::new());
        for _ in 0..plan.terms.slots * ring.planes() {
            values.push(B::draw_one(&mut coins));
        }
        let (left, right, weights, sets) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (reads, sums) = (Vec::new(), Vec::with_capacity(64 + plan.terms.slots));
        let mut out = Rows { values, left, right, weights, sets, reads, sums, width, coins };
        let groups = super::layout::Layout::of(plan, ring);
        out.left.reserve(64 * groups.each);
        out.right.reserve(64 * groups.each);
        for i in 0..plan.steps.len() {
            out.place(&plan.steps[i], points, without, room);
        }
        for i in 0..plan.nodes.len() {
            if bound(&plan.nodes[i], ring) && !rule::off(without, rule::DOMAIN) {
                let family = out.family(plan.nodes[i].count, n);
                out.linear(Read::Off(plan.nodes[i].shape), held(points, Wire(i)), &family, room);
            }
        }
        out
    }
}
