//! Single lanes of basic wires, as descriptions name them.
use super::mirror::Mirror;
use crate::Set;
use crate::fp;
use crate::program::Family;
use crate::program::Op;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Region;
use crate::program::Ring;
use crate::program::Unit;
use crate::program::Use;
use crate::program::Wire;
use crate::store::Data;
use mldsa::ring;

impl Wire {
    /// Its number in the program.
    pub fn number(self) -> usize {
        self.0
    }
}

/// The number of a ring, and its bits.
fn ring_bytes(ring: Ring) -> [u8; 2] {
    match ring {
        Ring::Bit => [0, 0],
        Ring::Residue => [1, 0],
        Ring::K => [2, 0],
        Ring::F => [3, 0],
        Ring::Z(n) => [4, n as u8],
        Ring::L(n) => [5, n as u8],
        Ring::P => [6, 0],
        Ring::Six => [7, 0],
        Ring::Short => [8, 0],
        Ring::P26 => [9, 0],
        Ring::Large => [10, 0],
        Ring::Large6 => [11, 0],
    }
}

/// The number of a stream.
fn stream_byte(stream: Use) -> u8 {
    match stream {
        Use::Source => 0,
        Use::Mask => 1,
        Use::Blind => 2,
        Use::Release => 3,
        Use::RunMask => 4,
        Use::RunBlind => 5,
    }
}

/// The set, the kind and the owner of a family.
fn family_parts(family: Family) -> (Set, u8, u8) {
    match family {
        Family::All => (0, 0, 0),
        Family::Known(owner, within) => (within, 1, owner as u8),
        Family::One(set) => (set, 2, 0),
    }
}

/// The start of an origin.
fn origin_head(kind: u8, slot: usize, count: usize, set: Set) -> Vec<u8> {
    let mut out = vec![kind, slot as u8];
    out.extend_from_slice(&(count as u32).to_le_bytes());
    out.extend_from_slice(&set.to_le_bytes());
    out
}

/// The origin of count values of a ring at a place of a region, or of their low bits. Pieces with a second form have none.
fn drawn_at(low: u8, region: Region, at: usize, ring: Ring, count: usize) -> Vec<u8> {
    if matches!(region.unit, Unit::Up | Unit::Down | Unit::Small) {
        return Vec::new();
    }
    let (set, kind, owner) = family_parts(region.family);
    let mut out = origin_head(low, region.slot, count, set);
    out.extend_from_slice(&[kind, owner, stream_byte(region.stream)]);
    out.extend_from_slice(&ring_bytes(ring));
    out.extend_from_slice(&(region.start as u64).to_le_bytes());
    out.extend_from_slice(&(at as u64).to_le_bytes());
    out
}

impl Plan {
    /// The wire with this number and its ring, if it is drawn, the low bit of a drawn wire or a value of a set, and has this lane.
    pub fn basic(&self, number: usize, lane: usize) -> Option<(Wire, Ring, Option<Set>)> {
        if number >= self.nodes.len() || lane >= self.nodes[number].count {
            return None;
        }
        match self.nodes[number].op {
            Op::Drawn(..) => Some((Wire(number), self.nodes[number].ring, None)),
            Op::Low(a) if matches!(self.nodes[a.0].op, Op::Drawn(..)) => {
                Some((Wire(number), Ring::Bit, None))
            }
            Op::OfSet(set) => Some((Wire(number), self.nodes[number].ring, Some(set))),
            _ => None,
        }
    }

    /// The origin of a drawn wire, or of its low bits.
    fn drawn_origin(&self, low: u8, w: Wire) -> Vec<u8> {
        if w.0 >= self.nodes.len() {
            return Vec::new();
        }
        let (ring, count) = (self.nodes[w.0].ring, self.nodes[w.0].count);
        match self.nodes[w.0].op {
            Op::Drawn(r, at) if r < self.regions.len() => drawn_at(low, self.regions[r], at, ring, count),
            _ => Vec::new(),
        }
    }

    /// The bytes that say where such a wire takes its points from, whatever its number. A value of a set gives its set
    /// and slot, and the caller names the value. They are empty for other wires.
    pub fn origin(&self, w: Wire) -> Vec<u8> {
        if w.0 >= self.nodes.len() {
            return Vec::new();
        }
        let (slot, count) = (self.nodes[w.0].slot, self.nodes[w.0].count);
        match self.nodes[w.0].op {
            Op::OfSet(set) => origin_head(2, slot, count, set),
            Op::Low(a) => self.drawn_origin(1, a),
            _ => self.drawn_origin(0, w),
        }
    }

    /// The reply of the place that keeps this wire. None for the wires of keep_in in further slots.
    pub fn reply(&self, w: Wire) -> Option<Public> {
        for i in 0..self.steps.len() {
            if self.steps[i].out == Some(w) {
                return self.steps[i].public;
            }
        }
        None
    }

    /// The round of the commit and the rings of the last tally of a firm batch.
    pub fn last_tally(&self) -> (usize, Vec<Ring>) {
        (self.tallies()[0].commit, self.rings_of(0))
    }
}

/// One lane of each plane of so many words.
fn bit(x: &[u64], words: usize, lane: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(x.len() / words);
    for c in 0..x.len() / words {
        out.push((x[c * words + lane / 64] >> (lane % 64)) & 1);
    }
    out
}

impl Mirror {
    /// One lane of such a wire that was formed. A point of a bit takes m planes of one word.
    pub fn lane(&self, w: Wire, lane: usize) -> Data {
        match self.store.point(w) {
            Data::Words(x) => Data::Words(bit(x, self.plan.count(w).div_ceil(64), lane)),
            Data::Residues(x) => Data::Residues(vec![x[lane]]),
            Data::K(x) => Data::K(vec![x[lane]]),
            Data::F(x) => Data::F(vec![x[lane]]),
            Data::P(x) => Data::P(vec![x[lane]]),
            _ => Data::None,
        }
    }
}

/// A public term less a claim on one lane of bits, K, residues or their check fields. Only residues have a term. Other
/// rings give nothing, which a sheet refuses.
pub fn less(ring: Ring, term: u32, claim: &Data) -> Data {
    match claim {
        Data::Residues(x) if ring == Ring::Short => Data::Residues(vec![fp::sub(term, x[0])]),
        Data::Residues(x) => Data::Residues(vec![ring::sub(term, x[0])]),
        Data::F(x) => Data::F(vec![crate::fq::F::ZERO.minus(&x[0])]),
        Data::P(x) => Data::P(vec![fp::P::ZERO.minus(&x[0])]),
        Data::Words(x) => Data::Words(x.clone()),
        Data::K(x) => Data::K(x.clone()),
        _ => Data::None,
    }
}
