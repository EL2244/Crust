//! Questions, and what both sides derive from them.
use super::Outer;
use super::field::Base;
use super::field::Pt;
use super::field::Reader;
use super::field::Whole;
use super::field::pt;
use super::field::width;
use super::folds;
use super::rows::Rows;
use super::sums::Cache;
use super::sums::Sum;
use super::sums::Value;
use super::sums::View;
use super::sums::basic;
use super::sums::expand;
use crate::Abort;
use crate::Set;
use crate::check::trace;
use crate::firm::pads;
use crate::firm::pads::Class;
use crate::firm::pads::Label;
use crate::fp;
use crate::hash::Digest;
use crate::hash::Key;
use crate::program::MODULI;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Wire;
use crate::program::firm::Carry;
use crate::program::firm::Load;
use crate::program::firm::Summed;
use crate::program::firm::Test;
use crate::program::firm::class;
use crate::wire;
use zeroize::Zeroize;

/// The most parts of a cut.
pub const PARTS: usize = 81;

/// The kinds of questions.
pub const START: usize = 0;
pub const LEVELS: usize = 1;
pub const CUT: usize = 2;
pub const ROWS: usize = 3;
pub const ROW: usize = 4;
pub const PADS: usize = 5;
pub const TIES: usize = 6;
pub const PAIR: usize = 7;
pub const CLAIM: usize = 8;

/// The kinds of sums.
pub const LEFT: usize = 0;
pub const RIGHT: usize = 1;
pub const Z: usize = 2;
pub const LANE: usize = 3;
pub const GAP: usize = 4;
pub const MU: usize = 5;

/// A question: its kind, the number of the test, and five numbers.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Ask {
    pub kind: usize,
    pub test: usize,
    pub n: [usize; 5],
}

impl Ask {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = vec![self.kind as u8, self.test as u8];
        for i in 0..5 {
            out.extend_from_slice(&(self.n[i] as u32).to_le_bytes());
        }
        out
    }

    pub fn decode(b: &[u8]) -> Option<Ask> {
        let (mut r, mut n) = (Reader::new(), [0; 5]);
        let head = r.take(b, 2);
        for i in 0..5 {
            n[i] = r.number(b);
        }
        if r.ends(b) { Some(Ask { kind: head[0] as usize, test: head[1] as usize, n }) } else { None }
    }
}

/// The ends of the parts of a range.
pub fn cuts(from: usize, to: usize) -> Vec<usize> {
    let (count, mut out) = (if to - from < PARTS { to - from } else { PARTS }, Vec::new());
    for k in 0..count + 1 {
        out.push(from + (to - from) * k / count);
    }
    out
}

/// The tests of the last tally.
pub fn tests(plan: &Plan) -> &[Test] {
    &plan.tallies()[0].tests
}

pub fn summed(plan: &Plan) -> &[Summed] {
    if let Some(firm) = &plan.firm { &firm.summed } else { Default::default() }
}

/// The public part of one test.
pub struct Public<T> {
    pub test: usize,
    pub rows: Rows<T>,
    /// For each level the weights of its blocks and of all its nodes at the coin.
    pub near: Vec<Vec<T>>,
    pub far: Vec<Vec<T>>,
    /// The sum that was cut last.
    last: Option<([usize; 3], Sum<T>)>,
}

/// Whether a place of Open lies in this slot.
fn opens(test: &Test, slot: usize) -> bool {
    let mut out = false;
    for i in 0..test.lasts.len() {
        out |= test.lasts[i].slot == slot;
    }
    out
}

/// The weighted sum of mu for a sum place.
fn mu<T: Whole>(v: View, cache: &mut Cache, one: Summed) -> Option<Sum<T>> {
    let mut out = Sum::new();
    out.wire(one.mu, &folds::tie_weights(cache.link(v)?, one.tie.0, 0, v.plan.count(one.mu)));
    Some(out)
}

/// The weights of the blocks and of all nodes at the coin of each level.
fn at_coins<T: Whole>(
    test: &Test,
    levels: usize,
    views: &[Digest],
    without: u64,
) -> (Vec<Vec<T>>, Vec<Vec<T>>) {
    let (mut near, mut far) = (Vec::new(), Vec::new());
    for l in 0..levels {
        let coin = T::coin(&mut trace::stream(test, l + 1, views, without));
        near.push(T::basis(test.blocks[l], &coin));
        far.push(T::basis(2 * test.blocks[l] - 1, &coin));
    }
    (near, far)
}

impl<T: Whole> Public<T> {
    pub fn new(v: View, at: usize) -> Public<T> {
        let test = &tests(v.plan)[at];
        let ((weights, starts), mut lines) =
            (trace::public(v.plan, test, v.views, v.without), test.small.clone());
        lines.extend_from_slice(&test.whole);
        let (near, far) = at_coins(test, test.levels.len(), v.views, v.without);
        Public { test: at, rows: Rows::new(v.plan, lines, starts, weights), near, far, last: None }
    }

    fn build<O: Outer>(
        &self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        [kind, a, b]: [usize; 3],
    ) -> Option<Sum<T>> {
        let (plan, test) = (v.plan, &tests(v.plan)[self.test]);
        match kind {
            LEFT | RIGHT if opens(test, a) => {
                Some(folds::side(plan, test, &self.rows, &self.near, a, kind == LEFT))
            }
            Z if a < plan.terms.slots => Some(folds::claim(v, &self.rows, a)),
            LANE if lies::<T>(plan, a, b) && !basic(plan, Wire(a)) => expand(v, cache, outer, Wire(a), b),
            GAP if a < plan.terms.n && b < plan.terms.slots => Some(folds::gap(v, cache.link(v)?, a, b)),
            MU if a < summed(plan).len() && T::RING == Ring::F => mu(v, cache, summed(plan)[a]),
            _ => None,
        }
    }

    /// Whether the sum that was cut last has this name.
    fn holds(&self, of: [usize; 3]) -> bool {
        matches!(&self.last, Some((name, _)) if *name == of)
    }

    /// The sum with this name, if there is one.
    pub fn sum<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        of: [usize; 3],
    ) -> Option<&Sum<T>> {
        if !self.holds(of) {
            self.last = Some((of, self.build(v, cache, outer, of)?));
        }
        match &self.last {
            Some((_, sum)) => Some(sum),
            None => None,
        }
    }
}

/// Whether a wire of this ring or of its small values has this lane.
pub fn lies<T: Whole>(plan: &Plan, w: usize, lane: usize) -> bool {
    w < plan.nodes.len() && lane < plan.nodes[w].count && class(plan.nodes[w].ring) == class(T::RING)
}

/// The slots in which the sides of a vector of ties lie, one bit for each.
fn slots_of(plan: &Plan, tie: usize) -> u32 {
    let mut out = 0;
    for k in 0..plan.ties[tie].len() {
        out |= 1 << plan.nodes[plan.ties[tie][k].0].slot;
    }
    out
}

/// Marks these slots for the owner of each vector of ties with no sum place.
fn mark_ties(plan: &Plan, ring: Ring, slots: &mut [u32]) {
    for i in 0..folds::ties(plan) {
        if folds::direct(plan, i, ring) {
            let owner = folds::owners(plan, i).trailing_zeros() as usize;
            slots[owner % slots.len()] |= slots_of(plan, i);
        }
    }
}

/// The owners and slots of the parts of the gap.
pub fn gaps<T: Whole>(plan: &Plan) -> Vec<(usize, usize)> {
    let (mut slots, mut out) = (vec![0u32; plan.terms.n], Vec::new());
    for i in 0..plan.numbers.len() {
        slots[plan.numbers[i].owner] |= (MODULI[plan.numbers[i].modulus].check == T::RING) as u32;
    }
    mark_ties(plan, T::RING, &mut slots);
    for k in 0..plan.terms.n * plan.terms.slots {
        if (slots[k / plan.terms.slots] >> (k % plan.terms.slots)) & 1 == 1 {
            out.push((k / plan.terms.slots, k % plan.terms.slots));
        }
    }
    out
}

/// The sum places that both members of a pair send, by their numbers in the list, and the lanes before each.
pub fn shared(plan: &Plan, pair: Set) -> (Vec<usize>, Vec<usize>) {
    let (all, mut out, mut before) = (summed(plan), Vec::new(), vec![0]);
    for i in 0..all.len() {
        let step = &plan.steps[all[i].place.0];
        if step.senders & pair == pair {
            before.push(before[out.len()] + step.count);
            out.push(i);
        }
    }
    (out, before)
}

/// The first lane of a place among those of a bundle.
fn first_in(steps: &[(usize, usize, usize)], place: usize) -> Option<usize> {
    for k in 0..steps.len() {
        if steps[k].0 == place {
            return Some(steps[k].2);
        }
    }
    None
}

/// The first lane of a place in a vector that carries it.
fn first_lane(load: &Load, place: usize) -> Option<usize> {
    match &load.carry {
        Carry::Plain(at) if *at == place => Some(0),
        Carry::Packed(steps) => first_in(steps, place),
        _ => None,
    }
}

/// The vectors of the round of a place, the number of its own, and its first lane in a bundle.
pub fn carrier(plan: &Plan, place: usize) -> Option<Carrier> {
    let loads = plan.loads(plan.steps[place].round);
    for i in 0..loads.len() {
        if let Some(first) = first_lane(&loads[i], place) {
            return Some((loads, i, first));
        }
    }
    None
}

/// See carrier.
pub type Carrier = (Vec<Load>, usize, usize);

/// Whether a vector is a bundle.
pub fn packed(load: &Load) -> bool {
    matches!(load.carry, Carry::Packed(_))
}

/// The places of a bundle, or none.
fn places(load: &Load) -> &[(usize, usize, usize)] {
    if let Carry::Packed(steps) = &load.carry { steps } else { Default::default() }
}

/// The lanes in one element of a bundle.
fn each(plan: &Plan, ring: Ring) -> usize {
    if matches!(ring, Ring::Bit | Ring::Z(_)) { plan.terms.small().m } else { 1 }
}

/// The places in one element of a bundle: slot, coordinate, place and lane.
pub fn entries(plan: &Plan, load: &Load, element: usize) -> Vec<[usize; 4]> {
    let (mut out, each, steps) = (Vec::new(), each(plan, load.ring), places(load));
    for k in 0..steps.len() * each {
        let ((place, slot, first), b) = (steps[k / each], k % each);
        let lane = b * load.ask.count + element;
        if first <= lane && lane < first + plan.steps[place].count {
            out.push([slot, b, place, lane - first]);
        }
    }
    out
}

/// Values of a stream: count of them from at on, at a distance of step. Bits count one by one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Spot {
    pub class: Class,
    pub at: usize,
    pub count: usize,
    pub step: usize,
}

/// The values of a stream for one value of a ring, but for bits in bundles and values modulo 2^n.
fn units(ring: Ring) -> usize {
    match ring {
        Ring::L(n) => 256 * pads::units(n),
        Ring::K => 256,
        Ring::F => 11,
        Ring::P26 => 26,
        _ => 1,
    }
}

/// The n of values modulo 2^n and of their check ring.
fn bits_of(ring: Ring) -> Option<usize> {
    if let Ring::Z(n) | Ring::L(n) = ring { Some(n) } else { None }
}

/// The first count values modulo 2^n in these units. gap places the high unit of each, as in pads::value.
fn wide(units: &[u32], n: usize, count: usize, gap: usize) -> [u32; 256] {
    let mut all = [0; 256];
    for i in 0..count {
        all[i] = pads::value(units, n, i, gap) as u32;
    }
    all
}

fn first_eight(all: &[u32; 256]) -> Pt {
    let mut point = [0; 8];
    for c in 0..8 {
        point[c] = all[c] as u64;
    }
    point
}

impl Spot {
    /// Those under a lane of a place, for a pair of its senders or a set with a key for covers.
    pub fn of(plan: &Plan, carrier: &Carrier, lane: usize, set: Set) -> Spot {
        let (loads, i, first) = (&carrier.0, carrier.1, carrier.2);
        let (ring, points, bundle) = (loads[i].ring, loads[i].ask.count, packed(&loads[i]));
        let class = class(ring);
        if bundle & (class == Class::Bits) {
            return Spot { class, at: (first + lane) % points, count: plan.terms.small().m, step: points };
        }
        if let (true, Some(n)) = (bundle, width(ring)) {
            let count = pads::units(n) * plan.terms.small().m;
            return Spot {
                class,
                at: plan.cover_at(loads, i) + (first + lane) % points,
                count,
                step: points,
            };
        }
        if let Some(n) = width(ring) {
            let (at, count) = (plan.pad_at(loads, i, set) + lane, pads::units(n));
            return Spot { class, at, count, step: points / count };
        }
        let (count, from) = (units(ring), if bundle { first } else { plan.pad_at(loads, i, set) });
        Spot { class, at: from * if class == Class::Bits { 8 } else { 1 } + lane * count, count, step: 1 }
    }

    fn width(&self) -> usize {
        [1, 23, 10, 16][self.class as usize]
    }

    pub fn bytes(&self) -> usize {
        wire::bytes(self.count, self.width())
    }

    /// The bytes or residues of a stream that it needs.
    fn reach(&self) -> usize {
        let last = self.at + (self.count - 1) * self.step;
        if self.class == Class::Bits { last / 8 + 1 } else { last + 1 }
    }

    fn value(&self, bytes: &[u8], values: &[u32], i: usize) -> u32 {
        let at = self.at + i * self.step;
        if self.class == Class::Bits { (bytes[at / 8] as u32 >> (at % 8)) & 1 } else { values[at] }
    }

    fn read(&self, bytes: &[u8], values: &[u32], out: &mut Vec<u8>) {
        let mut these = Vec::with_capacity(self.count);
        for i in 0..self.count {
            these.push(self.value(bytes, values, i));
        }
        wire::put_values(out, &these, self.width());
        these.zeroize();
    }

    /// A value modulo 2^n from its units.
    fn join<T: Whole>(&self, base: Base, whole: bool, n: usize, x: &[u32]) -> Value<T> {
        let count = self.count / pads::units(n);
        if whole {
            Value::whole(T::along(&wide(x, n, count, 0)))
        } else {
            Value::small(base, first_eight(&wide(x, n, count, count)))
        }
    }

    fn residues(&self, b: &[u8]) -> Result<Vec<u32>, Abort> {
        match self.class {
            Class::Bits => wire::take_values(b, 1, self.count),
            Class::Long => wire::take_residues(b, self.count),
            _ => fp::take(b, self.count),
        }
    }

    /// Reads such a value from a message: a small one, or a whole one.
    pub fn take<T: Whole>(&self, base: Base, ring: Ring, r: &mut Reader, message: &[u8]) -> Value<T> {
        if (self.class == Class::Bits) & (self.count == 256) {
            return Value::whole(r.whole(message));
        }
        let b = r.take(message, self.bytes());
        if let (Some(n), Ok(x)) = (bits_of(ring), wire::take_values(b, self.count, 16)) {
            return self.join(base, ring.whole(), n, &x);
        }
        match self.residues(b) {
            Ok(x) if x.len() > 1 => Value::whole(T::along(&x)),
            Ok(x) => Value::small(base, pt(x[0])),
            Err(_) => {
                r.good = false;
                Value::default()
            }
        }
    }
}

/// The greatest reach of these spots.
fn furthest(spots: &[Spot]) -> usize {
    let mut most = 0;
    for k in 0..spots.len() {
        let reach = spots[k].reach();
        most = if reach > most { reach } else { most };
    }
    most
}

/// Appends the values of up to eight keys, each at its spot of one class.
pub fn values(label: &Label, keys: &[Key], sets: &[Set], spots: &[Spot], out: &mut Vec<u8>) {
    let from = out.len();
    let (mut bytes, mut residues) = pads::streams(label, keys, sets, furthest(spots));
    for k in 0..spots.len() {
        if label.class == Class::Bits {
            spots[k].read(&bytes[k], &[], out);
        } else {
            spots[k].read(&[], &residues[k], out);
        }
    }
    ct::open_slice(&out[from..]);
    bytes.zeroize();
    residues.zeroize();
}
