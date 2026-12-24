//! X, Y and Z of a check, and the gap of the ties, as sums of lanes.
use super::field::Whole;
use super::rows::Rows;
use super::sums::Block;
use super::sums::Sum;
use super::sums::View;
use crate::link::trace::Trace;
use crate::program::Dealer;
use crate::program::Dot;
use crate::program::Factors;
use crate::program::Line;
use crate::program::MODULI;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Ring;
use crate::program::Sums;
use crate::program::Wire;
use crate::program::firm::Test;

/// The factors of len entries before a level with these weights, from those after it.
fn wider<T: Whole>(len: usize, near: &[T], after: &[T]) -> Vec<T> {
    let (size, mut out) = (len.div_ceil(near.len()), Vec::new());
    for i in 0..len {
        out.push(near[i / size].times(&after[i % size]));
    }
    out
}

/// The factors of a vector of len entries in the one entry that these levels leave.
fn back<T: Whole>(len: usize, near: &[Vec<T>]) -> Vec<T> {
    let (mut sizes, mut left, mut out) = (Vec::new(), len, vec![T::node(1)]);
    for l in 0..near.len() {
        sizes.push(left);
        left = left.div_ceil(near[l].len());
    }
    for k in 0..near.len() {
        let l = near.len() - 1 - k;
        out = wider(sizes[l], &near[l], &out);
    }
    out
}

/// The groups and the whole entries that a line gives to X.
fn entries(line: &Line, pack: usize) -> (usize, usize) {
    if line.ring.whole() {
        (0, line.count * line.form.products.len())
    } else {
        (line.count.div_ceil(pack) * line.form.products.len(), line.joined())
    }
}

/// The groups and the whole entries of X in a slot, with x_0.
fn counts(plan: &Plan, lines: &[usize], slot: usize, pack: usize) -> (usize, usize) {
    let (mut groups, mut single) = (0, 1);
    for i in 0..lines.len() {
        if plan.lines[lines[i]].slot.unwrap_or(0) == slot {
            let (more, whole) = entries(&plan.lines[lines[i]], pack);
            groups += more;
            single += whole;
        }
    }
    (groups, single)
}

/// How the groups of a slot go through the first levels.
#[derive(Clone, Copy)]
struct Shape {
    /// The levels before the groups enter the joint vector: none, one or two.
    early: usize,
    /// The groups of a block of the first level, and those that enter.
    size: usize,
    kept: usize,
}

/// The factor of the whole entry i in the early levels, whose blocks have these sizes, and its place after them.
fn through<T: Whole>(near: &[Vec<T>], sizes: &[usize], i: usize) -> (T, usize) {
    let (mut at, mut factor) = (i, T::node(1));
    for l in 0..sizes.len() {
        factor = factor.times(&near[l][at / sizes[l]]);
        at %= sizes[l];
    }
    (factor, at)
}

/// The factors of the lanes of the groups that enter, and then those of the whole entries.
fn table<T: Whole>(near: &[Vec<T>], shape: Shape, single: usize, left: bool) -> Vec<T> {
    let (mut sizes, mut rest, mut out) = (Vec::new(), single, Vec::new());
    for l in 0..shape.early {
        rest = rest.div_ceil(near[l].len());
        sizes.push(rest);
    }
    let joint = back(T::PACK * shape.kept + rest, &near[shape.early..]);
    for i in 0..T::PACK * shape.kept {
        out.push(if left { joint[i].times(&T::power(i % T::PACK)) } else { joint[i] });
    }
    for i in 0..single {
        let (factor, at) = through(near, &sizes, i);
        out.push(factor.times(&joint[T::PACK * shape.kept + at]));
    }
    out
}

/// The factor of group number entry in the early levels.
fn scale_of<T: Whole>(near: &[Vec<T>], shape: Shape, entry: usize) -> T {
    let scale = near[0][entry / shape.size];
    if shape.early == 2 { scale.times(&near[1][entry % shape.size / shape.kept]) } else { scale }
}

/// The lanes of group g among count lanes.
fn group(count: usize, pack: usize, g: usize) -> (usize, usize) {
    let first = pack * g;
    (first, if count - first < pack { count - first } else { pack })
}

/// Adds the groups of a factor of count lanes, from group number entry on. On the left they take the weights w.
fn add_groups<T: Whole>(
    out: &mut Sum<T>,
    (near, shape): (&[Vec<T>], Shape),
    (wire, lanes): (Wire, usize),
    (w, left): (&[T], bool),
    entry: usize,
) {
    for g in 0..lanes.div_ceil(T::PACK) {
        let ((first, count), scale) = (group(lanes, T::PACK, g), scale_of(near, shape, entry + g));
        let scale = if left { scale.times(&w[g]) } else { scale };
        let one = Some(T::PACK * ((entry + g) % shape.size % shape.kept));
        out.push(Block { wire, first, count, scale, one, two: None });
    }
}

/// The place of weights in the table, on the left side alone.
fn on_left(left: bool, at: usize) -> Option<usize> {
    if left { Some(at) } else { None }
}

/// Adds the factors of the products of a line. at holds the next group and the next whole entry. Its weights are w,
/// and stand in the table from weights on.
fn add_products<T: Whole>(
    out: &mut Sum<T>,
    (near, shape): (&[Vec<T>], Shape),
    line: &Line,
    (w, weights, left): (&[T], usize, bool),
    at: &mut [usize; 2],
) {
    for t in 0..line.form.products.len() {
        let (a, b) = line.form.products[t];
        let (wire, count) = (if left { a } else { b }, line.count);
        if line.ring.whole() {
            let (scale, two) = (T::node(1), on_left(left, weights));
            out.push(Block { wire, first: 0, count, scale, one: Some(at[1]), two });
            at[1] += count;
        } else {
            add_groups(out, (near, shape), (wire, count), (w, left), at[0]);
            at[0] += count.div_ceil(T::PACK);
        }
    }
}

/// Adds one side of a dot as the check reads it, whose joined entries start at next.
fn add_dot<T: Whole>(out: &mut Sum<T>, plan: &Plan, d: Dot, (weights, left): (usize, bool), next: usize) {
    let (view, count) = if left { (d.left, d.rows) } else { (d.right, d.cols) };
    for k in 0..count * d.inner {
        let (r, b) = (k / d.inner, k % d.inner);
        if let Some(e) = view.entry(r, b, plan.count(view.wire) / d.outer) {
            let scale = if left { T::node(1) } else { T::power(r) };
            let two = if left { Some(weights + r * d.outer) } else { None };
            let (wire, first, one) = (view.wire, e * d.outer, Some(next + b * d.outer));
            out.push(Block { wire, first, count: d.outer, scale, one, two });
        }
    }
}

/// X (left) or Y in a slot after the last level. near holds the weights of the blocks at the coin of each level.
pub fn side<T: Whole>(
    plan: &Plan,
    test: &Test,
    rows: &Rows<T>,
    near: &[Vec<T>],
    slot: usize,
    left: bool,
) -> Sum<T> {
    let ((groups, single), mut out) = (counts(plan, &rows.lines, slot, T::PACK), Sum::new());
    // Groups enter the joint vector after one level, or after two.
    let (early, size) = (if groups == 0 { 0 } else { 1 + test.split as usize }, groups.div_ceil(8));
    let kept = if early == 2 { size.div_ceil(near[1].len()) } else { size };
    let shape = Shape { early, size, kept };
    out.table = table(near, shape, single, left);
    let (weights, mut at) = (out.table.len(), [0, T::PACK * kept]);
    out.table.extend_from_slice(&rows.weights);
    for i in 0..rows.lines.len() {
        let (line, start) = (&plan.lines[rows.lines[i]], rows.starts[i]);
        if line.slot.unwrap_or(0) == slot {
            add_products(
                &mut out,
                (near, shape),
                line,
                (&rows.weights[start..], weights + start, left),
                &mut at,
            );
        }
    }
    let mut next = at[1];
    for i in 0..rows.lines.len() {
        let line = &plan.lines[rows.lines[i]];
        if let (Some(d), true) = (line.dot, line.slot.unwrap_or(0) == slot) {
            add_dot(&mut out, plan, d.checked(T::PACK).0, (weights + rows.starts[i], left), next);
            next += line.joined();
        }
    }
    for i in 0..test.lasts.len() {
        if left & (test.lasts[i].slot == slot) {
            out.lane(test.lasts[i].mask, 0, out.table[next]);
        }
    }
    out
}

/// The blocks of a vector on a dot, row by row and column by column.
fn dot_blocks<T: Whole>(d: Dot, wire: Wire, sign: T, at: usize) -> Vec<Block<T>> {
    let ((d, own), mut blocks) = (d.checked(T::PACK), Vec::new());
    for n in 0..d.rows * d.cols {
        let (r, c) = (n / d.cols, n % d.cols);
        let first = own.entry(c, r, d.rows * d.cols).unwrap_or(0) * d.outer;
        let (scale, one) = (sign.times(&T::power(c)), Some(at + r * d.outer));
        blocks.push(Block { wire, first, count: d.outer, scale, one, two: None });
    }
    blocks
}

/// The blocks of a vector of small values, group by group.
fn group_blocks<T: Whole>(lanes: usize, wire: Wire, sign: T, w: &[T]) -> Vec<Block<T>> {
    let mut blocks = Vec::new();
    for g in 0..lanes.div_ceil(T::PACK) {
        let ((first, count), scale) = (group(lanes, T::PACK, g), sign.times(&w[g]));
        blocks.push(Block { wire, first, count, scale, one: Some(0), two: None });
    }
    blocks
}

/// The blocks of a vector under the weights w of a line, which stand in the table from at on.
fn blocks<T: Whole>(line: &Line, wire: Wire, sign: T, (w, at): (&[T], usize)) -> Vec<Block<T>> {
    if line.ring.whole() {
        vec![Block { wire, first: 0, count: line.count, scale: sign, one: Some(at), two: None }]
    } else if let Some(d) = line.dot {
        dot_blocks(d, wire, sign, at)
    } else {
        group_blocks(line.count, wire, sign, w)
    }
}

fn add_blocks<T: Whole>(out: &mut Sum<T>, blocks: &[Block<T>]) {
    for b in 0..blocks.len() {
        out.push(blocks[b]);
    }
}

/// Adds the weighted reply of a line to the constant.
fn add_reply<T: Whole>(out: &mut Sum<T>, v: View, line: &Line, p: Public, blocks: &[Block<T>]) {
    for b in 0..blocks.len() {
        let (shape, all) = ((line.ring, line.count), (0, blocks[b].count));
        out.constant = out.constant.plus(&out.weigh(v, &blocks[b], (v.store.public(p), shape), all));
    }
}

/// Adds the linear part, the wire and the reply of a line.
fn add_own<T: Whole>(out: &mut Sum<T>, v: View, line: &Line, minus: T, w: (&[T], usize)) {
    if let Some(a) = line.form.linear {
        add_blocks(out, &blocks(line, a, minus, w));
    }
    if let Some(a) = line.wire {
        add_blocks(out, &blocks(line, a, T::node(1), w));
    }
    if let Some(p) = line.public {
        add_reply(out, v, line, p, &blocks(line, Wire(usize::MAX), T::node(1), w));
    }
}

/// The linear part of a row that lies across the slots.
fn across(line: &Line) -> Option<Wire> {
    if line.slot.is_none() { line.form.linear } else { None }
}

/// Adds the further parts of a line that lie in a slot.
fn add_parts<T: Whole>(
    out: &mut Sum<T>,
    plan: &Plan,
    (line, parts): (&Line, &[Wire]),
    (slot, minus): (usize, T),
    w: (&[T], usize),
) {
    for k in 0..parts.len() {
        if plan.nodes[parts[k].0].slot == slot {
            add_blocks(out, &blocks(line, parts[k], minus, w));
        }
    }
}

/// Adds what a line gives to Z in a slot.
fn add_line<T: Whole>(out: &mut Sum<T>, v: View, line: &Line, (slot, minus): (usize, T), w: (&[T], usize)) {
    if let Some(a) = across(line) {
        return out.lane(a, slot, minus.times(&w.0[0]));
    }
    add_parts(out, v.plan, (line, &line.parts), (slot, minus), w);
    if line.slot == Some(slot) {
        add_own(out, v, line, minus, w);
    }
}

/// Z in a slot before the first level.
pub fn claim<T: Whole>(v: View, rows: &Rows<T>, slot: usize) -> Sum<T> {
    let (mut out, minus) = (Sum::new(), T::default().minus(&T::node(1)));
    for i in 0..T::PACK {
        out.table.push(T::power(i));
    }
    out.table.extend_from_slice(&rows.weights);
    for i in 0..rows.lines.len() {
        let (line, start) = (&v.plan.lines[rows.lines[i]], rows.starts[i]);
        add_line(&mut out, v, line, (slot, minus), (&rows.weights[start..], T::PACK + start));
    }
    out
}

/// The weights of the lanes from..from + count of a vector of ties, each as one element over all sums.
pub fn tie_weights<T: Whole>(trace: &Trace, tie: usize, from: usize, count: usize) -> Vec<T> {
    let (weights, mut out, mut column) = (trace.weights(tie), Vec::with_capacity(count), Vec::new());
    for l in from..from + count {
        column.clear();
        for t in 0..weights.len() {
            column.push(weights[t][l]);
        }
        out.push(T::along(&column));
    }
    out
}

/// Whether a vector of ties has a sum place.
pub fn summed(plan: &Plan, tie: usize) -> bool {
    let (all, mut out) = (super::asks::summed(plan), false);
    for i in 0..all.len() {
        out |= all[i].tie.0 == tie;
    }
    out
}

/// The owners of a vector of ties.
pub fn owners(plan: &Plan, tie: usize) -> u32 {
    let mut out = 0;
    for i in 0..plan.numbers.len() {
        if let Factors::Direct(t, _) = plan.numbers[i].factors
            && t.0 == tie
        {
            out |= 1 << plan.numbers[i].owner;
        }
    }
    out
}

fn dealers(plan: &Plan) -> &[Dealer] {
    if let Some(link) = &plan.link { &link.dealers } else { Default::default() }
}

/// Adds nu, and puts e as the constant.
fn add_sums<T: Whole>(out: &mut Sum<T>, v: View, sums: Sums) {
    let mut powers = Vec::new();
    for t in 0..v.plan.count(sums.nu) {
        powers.push(T::power(t));
    }
    out.wire(sums.nu, &powers);
    if let Some(e) = v.plan.steps[sums.gaps.0].public {
        out.constant = T::along(v.store.public(e).residues());
    }
}

/// The same for the sums of a dealer in this ring.
fn add_dealer<T: Whole>(out: &mut Sum<T>, v: View, dealer: &Dealer) {
    for k in 0..dealer.sums.len() {
        if MODULI[dealer.sums[k].modulus].check == T::RING {
            add_sums(out, v, dealer.sums[k]);
        }
    }
}

fn negate<T: Whole>(x: &mut [T]) {
    for l in 0..x.len() {
        x[l] = T::default().minus(&x[l]);
    }
}

/// Takes off the sides in a slot of a vector of ties.
fn add_tie<T: Whole>(
    out: &mut Sum<T>,
    plan: &Plan,
    trace: &Trace,
    (tie, sides): (usize, &[Wire]),
    slot: usize,
) {
    let mut at = 0;
    for k in 0..sides.len() {
        if plan.nodes[sides[k].0].slot == slot {
            let mut factors = tie_weights::<T>(trace, tie, at, plan.count(sides[k]));
            negate(&mut factors);
            out.wire(sides[k], &factors);
        }
        at += plan.count(sides[k]);
    }
}

/// Whether a vector of ties lies in a check ring and has no sum place.
pub fn direct(plan: &Plan, tie: usize, ring: Ring) -> bool {
    MODULI[plan.modulus(tie)].check == ring && !summed(plan, tie)
}

/// The vectors of ties.
pub fn ties(plan: &Plan) -> usize {
    plan.ties.len()
}

/// The part in a slot of nu + e less the sides of the ties of one owner that have no sum place.
pub fn gap<T: Whole>(v: View, trace: &Trace, owner: usize, slot: usize) -> Sum<T> {
    let (plan, all, mut out) = (v.plan, dealers(v.plan), Sum::new());
    for p in 0..all.len() {
        if (all[p].owner == owner) & (slot == 0) {
            add_dealer(&mut out, v, &all[p]);
        }
    }
    for i in 0..ties(plan) {
        if direct(plan, i, T::RING) && owners(plan, i) == 1 << owner {
            add_tie(&mut out, plan, trace, (i, &plan.ties[i]), slot);
        }
    }
    out
}
