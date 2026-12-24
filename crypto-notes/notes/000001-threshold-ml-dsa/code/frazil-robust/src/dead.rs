//! What the search in a dead batch reads of the given wires.
use crate::batch;
use crate::batch::Layout;
use crate::batch::Replies;
use crate::draw::OfKit;
use frazil::batch::Kits;
use frazil::batch::Lift;
use frazil::profile::CIRCLE;
use seed_engine::firm::dispute::Held;
use seed_engine::firm::dispute::Outer;
use seed_engine::firm::dispute::Read;
use seed_engine::gr;
use seed_engine::lifts;
use seed_engine::program::Public;
use seed_engine::program::Wire;
use zeroize::Zeroizing;

/// A lifted bit under its weight: the drawn wire, and the factor and the shift of each lane.
type Line = (Wire, Vec<(u64, u64)>);

/// For each slot the wire that e_o opens, with its lifted bits.
#[derive(Default)]
pub struct Aid {
    slots: usize,
    covered: Vec<(Wire, Vec<Line>)>,
}

/// The bit in lane k of the reply of the place that keeps a bit under the lift, or 0 if there is none.
fn kept<R: Replies>(lift: &Lift, from: &R, k: usize) -> u64 {
    match lift.kept {
        Some(p) => (from.bits(p)[k / 64] >> (k % 64)) & 1,
        None => 0,
    }
}

/// Writes the factor and the shift of each lane of a lift with this square.
fn on_square<R: Replies>((lift, weight): (&Lift, u64), square: Public, from: &R, lanes: &mut [(u64, u64)]) {
    for k in 0..from.wide(square).len() {
        lanes[k] = lifts::line(from.wide(square)[k], kept(lift, from, k), weight);
    }
}

/// Lifted bit number i of the kits of a slot.
fn line<R: Replies>(l: &Kits, i: usize, from: &R) -> Line {
    let (lift, weight) = batch::weighed(l, i);
    let mut lanes = vec![(weight, 0); from.wide(l.shown).len()];
    if let Some(square) = lift.square {
        on_square((&lift, weight), square, from, &mut lanes);
    }
    (lift.drawn, lanes)
}

/// All of them.
fn lines<R: Replies>(l: &Kits, from: &R) -> Vec<Line> {
    let mut out = Vec::new();
    for i in 0..l.circle.len() + l.low.len() {
        out.push(line(l, i, from));
    }
    out
}

/// Appends what a lane reads of these bits, and adds their shifts to the term.
fn read(lines: &[Line], lane: usize, mut term: u64, out: &mut Vec<(Read, u32)>) -> u64 {
    for i in 0..lines.len() {
        out.push((Read::Lane(lines[i].0, lane), lines[i].1[lane].0 as u32));
        term = term.wrapping_add(lines[i].1[lane].1);
    }
    term
}

impl Aid {
    /// From the replies of a batch whose last round is over.
    pub fn new<R: Replies>(layout: &Layout, slots: usize, from: &R) -> Aid {
        let mut covered = Vec::new();
        for s in 0..layout.kits.len() {
            covered.push((layout.kits[s].covered, lines(&layout.kits[s], from)));
        }
        Aid { slots, covered }
    }

    /// The part of slot s.
    fn slot(&self, s: usize, (w, lane): (Wire, usize), term: u64, out: &mut Vec<(Read, u32)>) -> u64 {
        if self.covered[s].0 != w || self.covered[s].1.is_empty() {
            return term;
        }
        let next = read(&self.covered[s].1, lane, term, out);
        out.push((Read::Carried(self.slots * lane + s), u32::MAX));
        next
    }
}

impl Outer for Aid {
    fn reads(&self, w: Wire, lane: usize) -> (Vec<(Read, u32)>, u32) {
        let (mut out, mut term) = (Vec::new(), 0);
        for s in 0..self.covered.len() {
            term = self.slot(s, (w, lane), term, &mut out);
        }
        (out, term as u32)
    }
}

/// The same at a preparer, with its points of the scaled masks.
pub struct Own {
    pub aid: Aid,
    pub kits: Zeroizing<Vec<OfKit>>,
}

impl Outer for Own {
    fn reads(&self, w: Wire, lane: usize) -> (Vec<(Read, u32)>, u32) {
        self.aid.reads(w, lane)
    }
}

impl Held for Own {
    fn carried(&self, _: usize) -> Option<u32> {
        None
    }

    fn carried_wide(&self, number: usize) -> Option<gr::Element> {
        if number >= self.kits.len() {
            return None;
        }
        let mut out = [0; 8];
        for c in 0..8 {
            out[c] = self.kits[number].scaled[c] as u64 & gr::mask(CIRCLE);
        }
        Some(out)
    }
}
