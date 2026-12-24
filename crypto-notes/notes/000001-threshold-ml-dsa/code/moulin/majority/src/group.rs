//! Who takes part in a session, and in which role.
use moulin_core::field::Scalar;

/// The four kinds of session, with their numbers on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Key generation, among all parties of a committee.
    KeyGen = 1,
    /// Preprocessing with one value in each polynomial.
    Plain = 2,
    /// Resharing of the key to a new committee.
    Reshare = 3,
    /// Preprocessing with several values in each polynomial.
    Packed = 4,
}

/// The parties of one session. A place counts them from 0, through the set S and then through the new committee.
#[derive(Clone, Debug)]
pub struct Group {
    /// The kind of session.
    pub kind: Kind,
    /// The indices of S in its committee, rising. An index is also the party's evaluation point.
    pub old: Vec<u8>,
    /// The size of the new committee, which is 0 outside resharing.
    pub new: usize,
    /// The degree of sharings in S, which is the number of corrupt parties that its committee bears.
    pub f: usize,
    /// The same for the new committee.
    pub new_f: usize,
    /// The values in one packed polynomial, and 0 outside packed preprocessing.
    pub k: usize,
    /// The places that hold the outputs, rising. They are all of S unless the session is packed.
    pub holders: Vec<usize>,
    /// The indices of the new parties in their committee, rising.
    pub joining: Vec<u8>,
}

/// The places from a to b.
pub fn span(a: usize, b: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(b - a);
    for i in a..b {
        out.push(i);
    }
    out
}

/// Where a place stands in a list, or the length of the list.
pub fn position(list: &[usize], place: usize) -> usize {
    let mut at = list.len();
    for i in 0..list.len() {
        if list[i] == place {
            at = i;
        }
    }
    at
}

/// Whether a list holds a place.
pub fn has(list: &[usize], place: usize) -> bool {
    position(list, place) < list.len()
}

/// The list without one place.
pub fn without(list: &[usize], place: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        if list[i] != place {
            out.push(list[i]);
        }
    }
    out
}

impl Group {
    /// The number of places.
    pub fn size(&self) -> usize {
        self.old.len() + self.new
    }

    /// The places of S.
    pub fn olds(&self) -> Vec<usize> {
        span(0, self.old.len())
    }

    /// The places of the new committee.
    pub fn news(&self) -> Vec<usize> {
        span(self.old.len(), self.size())
    }

    /// The 2f + 1 least holders, which multiply and round.
    pub fn rounders(&self) -> Vec<usize> {
        self.holders[..2 * self.f + 1].to_vec()
    }

    /// The parties that deal unpacked sharings: the rounders, or all of S in resharing.
    pub fn dealers(&self) -> Vec<usize> {
        if self.new > 0 { self.olds() } else { self.rounders() }
    }

    /// The party's index in its own committee.
    pub fn point(&self, place: usize) -> u8 {
        if place < self.old.len() {
            self.old[place]
        } else if place < self.size() {
            self.joining[place - self.old.len()]
        } else {
            0
        }
    }

    /// The indices at these places.
    pub fn points(&self, places: &[usize]) -> Vec<u8> {
        let mut out = Vec::with_capacity(places.len());
        for i in 0..places.len() {
            out.push(self.point(places[i]));
        }
        out
    }

    /// The party's number in this session, in two bytes. New party i has the number 128 + i.
    pub fn number(&self, place: usize) -> [u8; 2] {
        let number = self.point(place) as u16 + if place < self.old.len() { 0 } else { 128 };
        number.to_le_bytes()
    }

    /// The number as inputs under pair keys write it: two bytes in resharing, and else one.
    pub fn part(&self, place: usize) -> Vec<u8> {
        self.number(place)[..if self.new > 0 { 2 } else { 1 }].to_vec()
    }

    /// Session-key partners: the dealers, or all others if it deals or the session is packed.
    pub fn partners(&self, place: usize) -> Vec<usize> {
        let dealers = self.dealers();
        if self.k > 0 || has(&dealers, place) { without(&span(0, self.size()), place) } else { dealers }
    }

    /// The Lagrange weight at 0 of this place among these places, and 0 at a place outside them.
    pub fn weight<F: Scalar>(&self, places: &[usize], place: usize) -> F {
        if !has(places, place) {
            return F::ZERO;
        }
        let (at, mut above, mut below) = (F::small(self.point(place) as i64), F::ONE, F::ONE);
        for i in 0..places.len() {
            if places[i] != place {
                let point = F::small(self.point(places[i]) as i64);
                above = above * point;
                below = below * (point - at);
            }
        }
        above * below.inv()
    }

    /// The group after the commit point: the holders go on alone, as after plain preprocessing.
    pub fn committed(&self) -> Group {
        if self.k == 0 {
            return self.clone();
        }
        let (old, f) = (self.points(&self.holders), self.f);
        let (holders, joining) = (span(0, old.len()), Vec::new());
        Group { kind: Kind::Plain, holders, old, new: 0, f, new_f: 0, k: 0, joining }
    }
}
