//! The check: rows, levels, the test of form, Open, Blind and the last list.
mod layout;
mod ring;
mod rows;
mod side;
#[cfg(all(test, feature = "lab"))]
mod tests;

use crate::Abort;
use crate::base::Bit;
use crate::base::Data;
use crate::base::Held;
use crate::base::Planes;
use crate::base::Q;
use crate::base::Ring;
use crate::base::Small;
use crate::base::Wide;
use crate::base::on_any;
use crate::base::seen;
use crate::hash;
use crate::hash::Digest;
use crate::points;
use crate::program::Plan;
use crate::program::SUMS;
use mldsa::keccak::Stream;
use side::Side;

/// The block counts of the levels of a ring, from the program alone.
pub(crate) fn blocks(plan: &Plan, ring: Ring) -> Vec<usize> {
    layout::Layout::of(plan, ring).blocks
}

enum One {
    Bit(Box<Side<Bit>>),
    Small(Box<Side<Small>>),
    Wide(Box<Side<Wide>>),
    Q(Box<Side<Q>>),
}

macro_rules! on {
    ($one:expr, $side:ident, $call:expr) => {
        match $one {
            One::Bit($side) => $call,
            One::Small($side) => $call,
            One::Wide($side) => $call,
            One::Q($side) => $call,
        }
    };
}

impl One {
    /// The part for test number i.
    fn new(plan: &Plan, points: &[Data], i: usize, me: usize, g: &Digest, without: u64) -> One {
        match plan.tests[i].ring {
            Ring::Bit => One::Bit(Side::new(plan, points, i, me, g, without)),
            Ring::Small => One::Small(Side::new(plan, points, i, me, g, without)),
            Ring::Wide | Ring::Huge => One::Wide(Side::new(plan, points, i, me, g, without)),
            Ring::Q => One::Q(Side::new(plan, points, i, me, g, without)),
        }
    }

    fn levels(&self) -> usize {
        on!(self, side, side.levels())
    }

    fn level(&mut self, plan: &Plan, points: &[Data], l: usize) -> Data {
        on!(self, side, side.level(plan, points, l))
    }

    fn take_level(&mut self, plan: &Plan, points: &[Data], l: usize, sums: &Data, g: &Digest) -> bool {
        on!(self, side, side.take_level(plan, points, l, sums, g))
    }

    fn form(&mut self, plan: &Plan, points: &[Data], g: &Digest) -> Data {
        on!(self, side, side.form(plan, points, g))
    }

    fn open(&self) -> Data {
        on!(self, side, side.open())
    }

    fn blind(&mut self, plan: &Plan, points: &[Data], slots: &Data) -> Data {
        on!(self, side, side.blind(plan, points, slots))
    }

    fn passes(&self, value: &Data, e: &Data) -> bool {
        on!(self, side, side.passes(value, e))
    }
}

/// Bytes of stack that a call overwrites when it ends.
const STACK: usize = 1 << 18;

/// A party's side of the check, with one part for each ring that has rows, in the order of the plan.
pub(crate) struct Prover {
    sides: Vec<One>,
}

/// Adds z^c times the point in lane t to sum number k.
fn add_turned<B: Held>(long: &mut Planes<B>, (k, c): (usize, usize), x: &Planes<B>, t: usize) {
    for d in 0..8 {
        B::add_lanes(long.plane_mut(d + c), k, x.plane(d), t, 1);
    }
}

/// Adds the point in lane t to each sum, times the byte of the sum.
fn add_weighed<B: Held>(long: &mut Planes<B>, bytes: &[u8; SUMS], x: &Planes<B>, t: usize) {
    for k in 0..8 * SUMS {
        if (bytes[k / 8] >> (k % 8)) & 1 == 1 {
            add_turned(long, (k / 8, k % 8), x, t);
        }
    }
}

/// The same for the first count lanes, each with the next bytes of the stream.
fn add_wires<B: Held>(long: &mut Planes<B>, s: &mut Stream, x: &Planes<B>, count: usize) {
    let mut bytes = [0; SUMS];
    for t in 0..count {
        s.squeeze(&mut bytes);
        add_weighed(long, &bytes, x, t);
    }
}

/// The test of form in a ring with no row: 32 sums, each with one byte as the weight of a wire.
fn sums<B: Held>(plan: &Plan, points: &[Data], test: usize, g: &Digest) -> Data {
    let (blind, mut long) = (plan.tests[test].form, Planes::<B>::new(15, SUMS));
    let mut s = hash::oracle("large-engine/sums", &[g, &[B::RING as u8]]);
    for i in 0..plan.nodes.len() {
        if rows::tested(plan, B::RING, blind, i) {
            add_wires(&mut long, &mut s, seen::<B>(&points[i]), plan.nodes[i].count);
        }
    }
    let mut out = points::lower(&long);
    out.add_scaled(seen::<B>(&points[blind.0]), 1);
    B::hold(out)
}

/// The same in the ring of the test.
fn sums_of(plan: &Plan, points: &[Data], test: usize, g: &Digest) -> Data {
    on_any!(plan.tests[test].ring, B, sums::<B>(plan, points, test, g))
}

impl Prover {
    /// From all points and the digest that holds the notes.
    pub fn new(plan: &Plan, points: &[Data], me: usize, g: &Digest, without: u64) -> Prover {
        ct::wiped!(STACK, {
            let mut sides = Vec::with_capacity(plan.tests.len());
            for i in 0..plan.tests.len() {
                if plan.tests[i].rows.is_some() {
                    sides.push(One::new(plan, points, i, me, g, without));
                }
            }
            Prover { sides }
        })
    }

    /// The terms of level l, for each ring that has it.
    pub fn level(&mut self, plan: &Plan, points: &[Data], l: usize) -> Vec<Data> {
        ct::wiped!(STACK, {
            let mut out = Vec::with_capacity(self.sides.len());
            for i in 0..self.sides.len() {
                if l < self.sides[i].levels() {
                    out.push(self.sides[i].level(plan, points, l));
                }
            }
            out
        })
    }

    /// Takes their sums and the digest after them. Test if a coin meets a node.
    pub fn take_level(
        &mut self,
        plan: &Plan,
        points: &[Data],
        l: usize,
        sums: &[Data],
        g: &Digest,
    ) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let (mut at, mut good) = (0, true);
            for i in 0..self.sides.len() {
                if l < self.sides[i].levels() {
                    good &= self.sides[i].take_level(plan, points, l, &sums[at], g);
                    at += 1;
                }
            }
            if good { Ok(()) } else { Err(Abort::Test) }
        })
    }

    /// The points of the test of form.
    pub fn form(&mut self, plan: &Plan, points: &[Data], g: &Digest) -> Vec<Data> {
        ct::wiped!(STACK, {
            let (mut out, mut at) = (Vec::with_capacity(plan.tests.len()), 0);
            for i in 0..plan.tests.len() {
                if plan.tests[i].rows.is_none() {
                    out.push(sums_of(plan, points, i, g));
                } else {
                    out.push(self.sides[at].form(plan, points, g));
                    at += 1;
                }
            }
            out
        })
    }

    /// The points of Y.
    pub fn open(&self, _: &Plan) -> Vec<Data> {
        ct::wiped!(STACK, {
            let mut out = Vec::with_capacity(self.sides.len());
            for i in 0..self.sides.len() {
                out.push(self.sides[i].open());
            }
            out
        })
    }

    /// The terms of Blind, from the slots of Y.
    pub fn blind(&mut self, plan: &Plan, points: &[Data], slots: &[Data]) -> Vec<Data> {
        ct::wiped!(STACK, {
            let mut out = Vec::with_capacity(self.sides.len());
            for i in 0..self.sides.len() {
                out.push(self.sides[i].blind(plan, points, &slots[i]));
            }
            out
        })
    }

    /// Whether the value of the last list and the reply to Blind cancel in each ring with rows.
    pub fn passes(&self, _: &Plan, values: &[Data], e: &[Data]) -> bool {
        let mut good = values.len() == self.sides.len() && e.len() == values.len();
        for i in 0..if good { self.sides.len() } else { 0 } {
            good &= self.sides[i].passes(&values[i], &e[i]);
        }
        good
    }
}
