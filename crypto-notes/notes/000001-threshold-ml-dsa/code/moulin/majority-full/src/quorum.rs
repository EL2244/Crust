//! The parties of a run and their roles: the set S, followed in a resharing by the parties of the new
//! committee. It fixes each party's place, index, run number and Lagrange weights. It also fixes the dealers,
//! the rounding parties, the signers and the helpers.
use core::ops::Range;

use crate::field::Scalar;
use crate::key_share::Committee;
use crate::task::{Kind, Task};

/// A group of a run's parties. Only a resharing has new parties, so in other runs `Old` and `All` are the
/// same parties.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// No party: the coordinator alone sends or reads the field.
    Coordinator,
    /// The 2f + 1 least parties of S, which round the candidates of a batch.
    Rounders,
    /// The 2f + 1 least parties of S, and in a resharing all of S.
    Dealers,
    /// The `w` least parties of S, which keep the outputs of a packed batch. In other kinds, `w` is the size
    /// of S.
    Signers,
    Old,
    New,
    All,
}

/// The parties of a run. A place numbers them from 0, first through S and then through the new parties.
#[derive(Clone, Debug)]
pub struct Quorum {
    pub kind: Kind,
    /// The indices of the parties of S, rising.
    pub old: Vec<u8>,
    /// The number of new parties, which is 0 outside a resharing.
    pub new: usize,
    /// `f`, the degree of sharings among S and the most corrupt parties that the committee of S tolerates.
    pub f: usize,
    /// The same for the new committee.
    pub new_f: usize,
    /// `k`, the packing factor of a packed batch, and 1 in other kinds.
    pub k: usize,
    /// `w`, the number of signers of a packed batch, and the size of S in other kinds.
    pub w: usize,
    /// Explicit zeros in place of padding bytes, which would otherwise carry old stack contents.
    pub spare: [u8; 7],
}

impl Quorum {
    /// The parties of a task on the committee of S, with those of the new committee in a resharing.
    pub fn of(task: &Task, committee: &Committee, new: Option<&Committee>) -> Self {
        let (new, new_f) = match new {
            Some(new) => (new.n(), new.f()),
            None => (0, 0),
        };
        // Outside a packed batch all of S sign, whatever the task holds, so that `k` and `w` read alike in
        // all kinds.
        let (k, w) = match task.kind {
            Kind::Packed => (task.k as usize, least(task.w as usize, task.parties.len())),
            _ => (1, task.parties.len()),
        };
        Self { kind: task.kind, old: task.parties.clone(), new, f: committee.f(), new_f, k, w, spare: [0; 7] }
    }

    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.old.len() + self.new
    }

    pub fn places(&self, side: Side) -> Range<usize> {
        match side {
            Side::Coordinator => 0..0,
            // The dealers and the rounding parties are the least parties among the signers.
            Side::Rounders => 0..least(self.count(Side::Signers), 2 * self.f + 1),
            Side::Dealers => {
                if matches!(self.kind, Kind::Resharing) {
                    0..self.old.len()
                } else {
                    0..least(self.count(Side::Signers), 2 * self.f + 1)
                }
            }
            // Outside a packed batch all of S sign, whatever `w` a hand-built `Quorum` holds.
            Side::Signers => {
                0..if matches!(self.kind, Kind::Packed) {
                    least(self.old.len(), self.w)
                } else {
                    self.old.len()
                }
            }
            Side::Old => 0..self.old.len(),
            Side::New => self.old.len()..self.len(),
            Side::All => 0..self.len(),
        }
    }

    /// Whether the place belongs to a side.
    pub fn has(&self, side: Side, place: usize) -> bool {
        let places = self.places(side);
        places.start <= place && place < places.end
    }

    /// The number of places of a side.
    pub fn count(&self, side: Side) -> usize {
        let places = self.places(side);
        places.end - places.start
    }

    /// The number of places of a side other than this one.
    pub fn others(&self, side: Side, place: usize) -> usize {
        self.count(side) - self.has(side, place) as usize
    }

    pub fn is_new(&self, place: usize) -> bool {
        place >= self.old.len()
    }

    pub fn is_dealer(&self, place: usize) -> bool {
        self.has(Side::Dealers, place)
    }

    pub fn is_signer(&self, place: usize) -> bool {
        self.has(Side::Signers, place)
    }

    /// Whether the place is a helper: a party of S past the signers, which occurs only in a packed batch.
    pub fn is_helper(&self, place: usize) -> bool {
        place < self.old.len() && !self.is_signer(place)
    }

    /// The places of a side that receive tags and handed entries. In a packed batch these are its signers,
    /// and otherwise all of its places. The signers are the least parties of S, so this cuts the side's
    /// places at `w`. The new parties are never cut. Helpers still get their sums and returned shares.
    pub fn targeted(&self, side: Side) -> Range<usize> {
        let places = self.places(side);
        match self.kind {
            Kind::Packed if !matches!(side, Side::New) => places.start..least(places.end, self.w),
            _ => places,
        }
    }

    /// The degree of the polynomials whose shares these parties hold.
    pub fn degree(&self, side: Side) -> usize {
        if matches!(side, Side::New) { self.new_f } else { self.f }
    }

    /// The places in whose cyclic order a dealer picks its seeded receivers: the new parties in a deal to
    /// them, and otherwise the dealers.
    fn circle(&self, to: Side) -> Range<usize> {
        self.places(if matches!(to, Side::New) { Side::New } else { Side::Dealers })
    }

    /// The places that read dealer `i`'s shares from a stream in a deal to this side, so that no message
    /// carries them. They are the degree plus one places that follow `i` in the cyclic order of the dealers,
    /// or of the new parties (Algorithm 1 of specs/moulin-majority.md).
    pub fn seeded(&self, to: Side, i: usize) -> Vec<usize> {
        let (circle, count) = (self.circle(to), self.degree(to) + 1);
        let (mut seeded, mut k) = (Vec::with_capacity(count), 1);
        while k <= count {
            seeded.push(circle.start + (i + k) % (circle.end - circle.start));
            k += 1;
        }
        seeded
    }

    /// Whether place `j` reads dealer `i`'s shares from a stream in a deal to this side.
    pub fn is_seeded(&self, to: Side, i: usize, j: usize) -> bool {
        let (circle, count) = (self.circle(to), self.degree(to) + 1);
        let (mut seeded, mut k) = (false, 1);
        while k <= count {
            seeded = seeded || circle.start + (i + k) % (circle.end - circle.start) == j;
            k += 1;
        }
        seeded
    }

    /// Whether dealer `i` sends a value to place `j` in such a deal.
    pub fn deals(&self, to: Side, i: usize, j: usize) -> bool {
        self.is_dealer(i) && self.has(to, j) && i != j && !self.is_seeded(to, i, j)
    }

    /// The places with which this one shares a run key, rising. At least one of each such pair deals.
    pub fn partners(&self, place: usize) -> Vec<usize> {
        // In a packed batch all of S deal, so each pair of S shares a run key.
        let whole = self.is_dealer(place) || matches!(self.kind, Kind::Packed);
        let side = if whole { Side::All } else { Side::Dealers };
        let (places, mut partners) = (self.places(side), Vec::new());
        let mut other = places.start;
        while other < places.end {
            if other != place {
                partners.push(other);
            }
            other += 1;
        }
        partners
    }

    /// The run number of the place as two little-endian bytes.
    pub fn wide(&self, place: usize) -> [u8; 2] {
        let number = self.number(place);
        [number as u8, (number >> 8) as u8]
    }

    /// The party's index in its own committee, which is also its evaluation point.
    pub fn point(&self, place: usize) -> u8 {
        if place < self.old.len() { self.old[place] } else { (place - self.old.len() + 1) as u8 }
    }

    /// The indices of the parties of a side.
    pub fn points(&self, side: Side) -> Vec<u8> {
        let (places, mut points) = (self.places(side), Vec::new());
        let mut place = places.start;
        while place < places.end {
            points.push(self.point(place));
            place += 1;
        }
        points
    }

    /// The number of the party in this run. New party `i` has the number 128 + `i`.
    pub fn number(&self, place: usize) -> u16 {
        let point = self.point(place) as u16;
        if self.is_new(place) { point + 128 } else { point }
    }

    /// The run number as messages and inputs encode it: two little-endian bytes in a resharing, and one byte
    /// in other runs.
    pub fn part(&self, place: usize) -> Vec<u8> {
        let number = self.number(place);
        let mut part = Vec::with_capacity(2);
        part.push(number as u8);
        if matches!(self.kind, Kind::Resharing) {
            part.push((number >> 8) as u8);
        }
        part
    }

    /// The Lagrange weight at 0 of this place among the parties of a side, and 0 at a place outside it.
    pub fn weight<F: Scalar>(&self, side: Side, place: usize) -> F {
        let (places, at) = (self.places(side), F::small(self.point(place) as i64));
        let mut above = if self.has(side, place) { F::ONE } else { F::ZERO };
        let (mut below, mut other) = (F::ONE, places.start);
        while other < places.end {
            if other != place {
                let point = F::small(self.point(other) as i64);
                above = above * point;
                below = below * (point - at);
            }
            other += 1;
        }
        above * below.inv()
    }

    /// Whether `exchange_keys` makes the pairwise key of these two places in this run. Otherwise the key
    /// comes from the task's stored share.
    pub fn made(&self, place: usize, other: usize) -> bool {
        match self.kind {
            Kind::KeyGeneration => true,
            Kind::Batch | Kind::Packed => false,
            Kind::Resharing => self.is_new(place) || self.is_new(other),
        }
    }
}

/// The least number of parties of a run on this committee: its threshold `t`.
pub fn least_set(committee: &Committee) -> usize {
    committee.t()
}

/// The lesser of two counts.
fn least(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}
