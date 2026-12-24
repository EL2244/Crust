//! What parties and the coordinator share on places: their order in a round, forms and derived wires.
use crate::base::Base;
use crate::base::Data;
use crate::base::Held;
use crate::base::Matrix;
use crate::base::Planes;
use crate::base::RINGS;
use crate::base::Ring;
use crate::base::Small;
use crate::base::Wide;
use crate::base::on_any;
use crate::base::on_ring;
use crate::base::seen;
use crate::points;
use crate::points::Element;
use crate::points::Terms;
use crate::program::Form;
use crate::program::Kind;
use crate::program::Op;
use crate::program::Plan;
use crate::program::Star;
use crate::program::Step;
use crate::program::To;
use crate::program::deals;
use crate::supply;

/// Places of one kind and ring in a round, whose lanes travel as one vector. Seven zero bytes stand where padding
/// would take bytes of the stack into the list.
pub(crate) struct Class {
    /// 0 for gates, 1 for lifts and 2 for a place by values.
    pub kind: usize,
    pub ring: Ring,
    pub steps: Vec<usize>,
    pub lanes: usize,
    _fill: [u8; 7],
}

/// The classes of a round: gates by ring, lifts by ring, and then each place by values.
pub(crate) fn classes(plan: &Plan, round: usize) -> Vec<Class> {
    let mut out = Vec::new();
    for k in 0..3 * RINGS.len() {
        let (kind, ring) = (k / RINGS.len(), RINGS[k % RINGS.len()]);
        let mut class = Class { kind, ring, steps: Vec::new(), lanes: 0, _fill: [0; 7] };
        for i in 0..plan.steps.len() {
            let step = &plan.steps[i];
            let this = match step.kind {
                Kind::Gate(_) => 0,
                Kind::Lift { .. } => 1,
                Kind::Values(..) => 2,
            };
            if step.round == round && step.ring == ring && this == kind {
                if kind == 2 {
                    out.push(Class { kind, ring, steps: vec![i], lanes: step.count, _fill: [0; 7] });
                } else {
                    class.steps.push(i);
                    class.lanes += step.count;
                }
            }
        }
        if class.lanes > 0 {
            out.push(class);
        }
    }
    out
}

/// The drawn nodes of a pool, and their lanes.
pub(crate) fn drawn(plan: &Plan, pool: usize) -> (Vec<usize>, usize) {
    let (mut out, mut lanes) = (Vec::new(), 0);
    for i in 0..plan.nodes.len() {
        if let Op::Drawn(words) = plan.nodes[i].op
            && words.pool == pool
        {
            out.push(i);
            lanes += plan.nodes[i].count;
        }
    }
    (out, lanes)
}

/// The runs of lanes of a chosen node that a holder deals, and their sum.
pub(crate) fn dealt_by(plan: &Plan, node: usize, j: usize) -> supply::Runs {
    let (mut out, mut sum, count) = (Vec::new(), 0, plan.nodes[node].count);
    if let Op::Chosen(run) = plan.nodes[node].op {
        for k in 0..count.div_ceil(run) {
            if deals(&plan.terms, run, k * run, j) {
                out.push((k * run, run.min(count - k * run)));
                sum += run.min(count - k * run);
            }
        }
    }
    (out, sum)
}

/// The planes of values that a place by values sends.
pub(crate) fn sent(plan: &Plan, step: &Step) -> usize {
    match step.kind {
        Kind::Values(To::Same(_) | To::Level, _) => 1,
        Kind::Values(To::Load, _) => step.ring.lanes(),
        _ => plan.terms.values(step.ring),
    }
}

/// The planes of values of its new wires.
pub(crate) fn held(step: &Step) -> usize {
    if let Kind::Values(To::Rows | To::Slots, _) = step.kind { step.ring.lanes() } else { 1 }
}

/// The plane and the first wire of value v, but for rows, which go by lanes.
fn first(to: To, lanes: usize, count: usize, v: usize) -> (usize, usize) {
    if to == To::Slots { (v % lanes, v / lanes * count) } else { (0, v * count) }
}

fn to_wires<B: Base>(to: To, values: &Planes<B>, wires: &mut Planes<B>, a: u64) {
    let (count, lanes) = (values.count, B::RING.lanes());
    let mut row = Planes::<B>::new(1, count);
    for v in 0..values.planes {
        let (plane, at) = first(to, lanes, count, v);
        row.data.fill(B::Word::default());
        B::add_scaled(&mut row.data, values.plane(v), a);
        if to == To::Rows {
            for t in 0..count {
                B::put(wires.plane_mut(t % 4), (at + t) / 4, B::get(&row.data, t));
            }
        } else {
            B::add_lanes(wires.plane_mut(plane), at, &row.data, 0, count);
        }
    }
}

fn from_wires<B: Base>(to: To, values: &mut Planes<B>, wires: &Planes<B>, a: u64) {
    let (count, lanes) = (values.count, B::RING.lanes());
    let mut row = Planes::<B>::new(1, count);
    for v in 0..values.planes {
        let (plane, at) = first(to, lanes, count, v);
        row.data.fill(B::Word::default());
        if to == To::Rows {
            for t in 0..count {
                B::put(&mut row.data, t, B::get(wires.plane(t % 4), (at + t) / 4));
            }
        } else {
            B::add_lanes(&mut row.data, 0, wires.plane(plane), at, count);
        }
        B::add_scaled(values.plane_mut(v), &row.data, a);
    }
}

/// Adds a times the values of the new wires to those of the place, or the reverse.
pub(crate) fn carry<B: Base>(
    to: To,
    values: &mut Planes<B>,
    wires: &mut Planes<B>,
    into_wires: bool,
    a: u64,
) {
    if into_wires { to_wires(to, values, wires, a) } else { from_wires(to, values, wires, a) }
}

/// The points in the next narrower ring.
pub(crate) fn image(x: &Data) -> Data {
    match x {
        Data::Huge(x) => {
            let mut out = Planes::<Wide>::new(x.planes, x.count);
            for i in 0..x.data.len() {
                out.data[i] = x.data[i] as u64;
            }
            Data::Wide(out)
        }
        Data::Wide(x) => {
            let mut out = Planes::<Small>::new(x.planes, x.count);
            for i in 0..x.data.len() {
                out.data[i] = x.data[i] as u32;
            }
            Data::Small(out)
        }
        _ => Data::None,
    }
}

/// For a target that keeps values in their slots, the plane and the wire of value v of lane t. Planes go by slot, and
/// then by coordinate if the wires are whole.
pub(crate) fn seat(to: To, count: usize, v: usize, t: usize) -> (usize, usize) {
    match to {
        To::Coordinates(per) => (8 * (v / 4) + t % per, (v % 4 * count + t) / per),
        To::Level => (t % 8, t / 8),
        _ => (v / 4, v % 4 * count + t),
    }
}

/// The rows that read these planes from points under weights, which go by slot and then by holder.
pub(crate) fn seats<B: Base>(terms: &Terms, to: To, weights: &[Element]) -> Matrix {
    let (all, t) = (points::expand::<B>(weights, weights.len() / terms.slots), points::traces::<B>());
    let slots = if to == To::Level { 1 } else { terms.slots };
    let mut out = Matrix::new(if to.wide() { 8 * slots } else { slots }, all.cols);
    for r in 0..out.rows {
        let (s, lane) = (if to.wide() { r / 8 } else { r }, points::lane_out::<B>(0));
        for i in 0..8 * all.cols {
            let (c, k) = (i / all.cols, i % all.cols);
            let by = if to.wide() { t[r % 8 + c] } else { lane[c] };
            out.at[r * all.cols + k] = B::add(out.at[r * all.cols + k], B::mul(by, all.row(8 * s + c)[k]));
        }
    }
    out
}

fn star<B: Held>(points: &[Data], star: &Star, count: usize) -> Planes<B> {
    let (x, s, p, w) =
        (seen::<B>(&points[star.x.0]), seen::<B>(&points[star.s.0]), star.period, B::RING.planes());
    let (mut out, mut long) = (Planes::new(w, count), Planes::<B>::new(2 * w - 1, p));
    let (mut left, mut right) = (Planes::<B>::new(w, p), Planes::<B>::new(1, p));
    for set in 0..count / p {
        long.data.fill(B::Word::default());
        for l in 0..star.runs {
            let at = (set * star.runs + l) * p;
            let (mut twice, run) = (Planes::<B>::new(w, 2 * p), x.part(at, p));
            let mut minus = Planes::<B>::new(w, p);
            minus.add_scaled(&run, B::neg(1));
            twice.add_at(0, &run);
            twice.add_at(p, &minus);
            for i in 0..p {
                left.data.fill(B::Word::default());
                for c in 0..w {
                    B::add_lanes(left.plane_mut(c), 0, twice.plane(c), i, p);
                }
                for d in 0..w {
                    B::fill(&mut right.data, p, B::get(s.plane(d), (at + i) % s.count));
                    for c in 0..w {
                        B::add_product(long.plane_mut(c + d), left.plane(c), &right.data);
                    }
                }
            }
        }
        out.add_at(set * p, &points::lower(&long));
    }
    out
}

/// The points of a form.
pub(crate) fn form<B: Held>(points: &[Data], form: &Form, count: usize) -> Planes<B> {
    if let Some(x) = &form.star {
        return star(points, x, count);
    }
    let w = B::RING.planes();
    let mut long = Planes::<B>::new(2 * w - 1, count);
    for i in 0..form.products.len() {
        let (x, y) = (seen::<B>(&points[form.products[i].0.0]), seen::<B>(&points[form.products[i].1.0]));
        for c in 0..w {
            for d in 0..w {
                B::add_product(long.plane_mut(c + d), x.plane(c), y.plane(d));
            }
        }
    }
    let mut out = points::lower(&long);
    if let Some(linear) = form.linear {
        out.add_scaled(seen::<B>(&points[linear.0]), 1);
    }
    out
}

fn derive_on<B: Held>(plan: &Plan, points: &[Data], node: usize) -> Data {
    let (count, w) = (plan.nodes[node].count, B::RING.planes());
    match &plan.nodes[node].op {
        Op::Sum(parts, constant) => {
            let mut out = Planes::<B>::new(w, count);
            B::fill(out.plane_mut(0), count, B::of(*constant));
            for i in 0..parts.len() {
                out.add_scaled(seen::<B>(&points[parts[i].0.0]), B::of(parts[i].1));
            }
            B::hold(out)
        }
        Op::Parity(x) => {
            on_ring!(plan.nodes[x.0].ring, A, Data::Bit(supply::parity(seen::<A>(&points[x.0]))))
        }
        Op::Cast(x) => image(&points[x.0]),
        Op::Part(x, from) => B::hold(seen::<B>(&points[x.0]).part(*from, count)),
        Op::Join(parts) => {
            let (mut out, mut at) = (Planes::<B>::new(w, count), 0);
            for i in 0..parts.len() {
                out.add_at(at, seen::<B>(&points[parts[i].0]));
                at += plan.nodes[parts[i].0].count;
            }
            B::hold(out)
        }
        Op::Pick(x, lanes) => {
            let (x, mut out) = (seen::<B>(&points[x.0]), Planes::<B>::new(w, count));
            for i in 0..w * count {
                let (value, lane) = (B::get(x.plane(i / count), lanes[i % count].0), i % count);
                B::put(out.plane_mut(i / count), lane, if lanes[lane].1 { B::neg(value) } else { value });
            }
            B::hold(out)
        }
        _ => Data::None,
    }
}

fn derived(plan: &Plan, points: &[Data], node: usize) -> Data {
    on_any!(plan.nodes[node].ring, B, derive_on::<B>(plan, points, node))
}

/// Forms the sums, parts and parities that stand after this round.
pub(crate) fn derive(plan: &Plan, points: &mut [Data], round: usize) {
    for i in 0..plan.nodes.len() {
        if plan.nodes[i].ready <= round && matches!(points[i], Data::None) {
            points[i] = derived(plan, points, i);
        }
    }
}

/// What a round of a batch holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stage {
    Deal,
    Places,
    Notes,
    Level(usize),
    Echo,
    Form,
    Blind,
    Last,
    Over,
}

/// The stage of round r, from 1 on.
pub(crate) fn stage(plan: &Plan, r: usize) -> Stage {
    let (notes, end) = (plan.last + 1, plan.rounds());
    if r == 1 {
        Stage::Deal
    } else if r < notes {
        Stage::Places
    } else if r == notes {
        Stage::Notes
    } else if r + 3 < end {
        Stage::Level(r - notes - 1)
    } else if r <= end {
        [Stage::Last, Stage::Blind, Stage::Form, Stage::Echo][end - r]
    } else {
        Stage::Over
    }
}

/// The rings, planes and lanes of the public values of a round of the check: sums of a level, slots or last sums.
pub(crate) fn shown(plan: &Plan, stage: Stage) -> Vec<(Ring, usize, usize)> {
    let mut out = Vec::new();
    for i in 0..plan.tests.len() {
        let ring = plan.tests[i].ring;
        if let Some(rows) = &plan.tests[i].rows {
            match stage {
                Stage::Level(l) if l < rows.blocks.len() => {
                    out.push((ring, 1, ring.degree() * (2 * rows.blocks[l] - 2)))
                }
                Stage::Form => out.push((ring, plan.terms.slots * ring.planes(), ring.degree())),
                Stage::Blind => out.push((ring, 1, ring.degree())),
                _ => {}
            }
        }
    }
    out
}

/// The parts of the list of the test of form, or of the last list.
pub(crate) fn listed(plan: &Plan, stage: Stage) -> Vec<crate::list::Part> {
    let mut out = Vec::new();
    for i in 0..plan.tests.len() {
        let (ring, form) = (plan.tests[i].ring, stage == Stage::Form);
        if form || plan.tests[i].rows.is_some() {
            let degree = if form { plan.terms.degree() } else { plan.terms.f };
            out.push(crate::list::Part { ring, count: ring.degree() / ring.planes(), degree });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A class has no padding, which would take bytes of the stack into the list of classes.
    #[test]
    fn the_fields_of_a_class_fill_it() {
        let class = Class { kind: 0, ring: Ring::Bit, steps: Vec::new(), lanes: 0, _fill: [0; 7] };
        let Class { kind, ring, steps, lanes, _fill } = &class;
        let named = size_of_val(kind) + size_of_val(ring) + size_of_val(steps) + size_of_val(lanes);
        assert_eq!(named + size_of_val(_fill), size_of_val(&class));
    }
}
