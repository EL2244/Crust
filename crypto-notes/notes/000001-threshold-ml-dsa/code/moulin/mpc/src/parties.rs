//! The parties of a session: the set S of signers, which compute, and after them the new parties of a resharing.
use core::ops::Range;

use crate::field::Scalar;
use crate::task::{Kind, Task};

/// A group of a session's parties. Only a resharing has new parties, so elsewhere Signers and All are the same group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// The set S.
    Signers,
    /// The new parties.
    New,
    /// Both.
    All,
}

/// The parties of a session. A place counts them from 0, through S and then through the new parties.
#[derive(Clone, Debug)]
pub struct Parties {
    /// The kind of session.
    pub kind: Kind,
    /// The indices of S in their committee, rising.
    pub signers: Vec<u8>,
    /// The number of new parties, which is 0 outside a resharing.
    pub new: usize,
}

impl Parties {
    /// The parties of a task, with this many new ones.
    pub fn of(task: &Task, new: usize) -> Self {
        Self { kind: task.kind, signers: task.signers.clone(), new }
    }

    /// The number of places.
    pub fn count(&self) -> usize {
        self.signers.len() + self.new
    }

    /// The places of a group.
    pub fn places(&self, side: Side) -> Range<usize> {
        match side {
            Side::Signers => 0..self.signers.len(),
            Side::New => self.signers.len()..self.count(),
            Side::All => 0..self.count(),
        }
    }

    /// The number of parties of the group.
    pub fn size(&self, side: Side) -> usize {
        let places = self.places(side);
        places.end - places.start
    }

    /// Whether the party at this place belongs to the group.
    pub fn holds(&self, side: Side, place: usize) -> bool {
        let places = self.places(side);
        places.start <= place && place < places.end
    }

    /// The number of parties of the group other than the one at this place.
    pub fn others(&self, side: Side, place: usize) -> usize {
        self.size(side) - self.holds(side, place) as usize
    }

    /// Whether a new party stands at this place.
    pub fn is_new(&self, place: usize) -> bool {
        place >= self.signers.len()
    }

    /// The party's index in its own committee, which is also its evaluation point.
    pub fn index(&self, place: usize) -> u8 {
        if self.is_new(place) { (place - self.signers.len() + 1) as u8 } else { self.signers[place] }
    }

    /// The party's number in this session. New party i has the number 128 + i, so that old and new never collide.
    pub fn number(&self, place: usize) -> u16 {
        self.index(place) as u16 + 128 * self.is_new(place) as u16
    }

    /// The number as hash inputs write it.
    pub fn number_bytes(&self, place: usize) -> Vec<u8> {
        self.number(place).to_le_bytes().to_vec()
    }

    /// The Lagrange weight at 0 of this place of S, in the field of the shares that it weighs.
    pub fn lagrange<F: Scalar>(&self, place: usize) -> F {
        let (own, mut above, mut below) = (F::small(self.index(place) as i64), F::ONE, F::ONE);
        for other in 0..self.signers.len() {
            if other != place {
                let point = F::small(self.index(other) as i64);
                above = above * point;
                below = below * (point - own);
            }
        }
        above * below.inv()
    }

    /// Whether this session makes the pair key of two places. Else the key comes from the stored share.
    pub fn makes_key(&self, place: usize, other: usize) -> bool {
        match self.kind {
            Kind::KeyGen => true,
            Kind::Batch => false,
            Kind::Reshare => self.is_new(place) || self.is_new(other),
        }
    }

    /// The places with which this session makes this place a pair key, rising.
    pub fn keyed(&self, place: usize) -> Vec<usize> {
        let mut keyed = Vec::new();
        for other in 0..self.count() {
            if other != place && self.makes_key(place, other) {
                keyed.push(other);
            }
        }
        keyed
    }
}
