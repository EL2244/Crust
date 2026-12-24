//! Fragments in line for the shards of their pieces.

use super::{Chain, place, shelf::Shelf};
use crate::streams::{Name, SHARD, TABLE, Wanted, keys, remove_all};
use std::collections::BTreeMap;

/// A fragment from party k of n, with the shards of its piece.
pub(crate) struct Shard<P, S> {
    pub peer: P,
    pub name: Name,
    pub shards: S,
    /// The number of the slot.
    pub slot: u64,
    pub n: usize,
    pub k: u16,
    pub bytes: Vec<u8>,
}

pub(crate) struct Slots<P, S> {
    /// The number of a slot for each piece that the node seeks, and its shards unless they are at work.
    pub(super) shards: BTreeMap<Name, (u64, Option<S>)>,
    made: u64,
    pub(super) arrived: Vec<(P, Name, Vec<u8>)>,
}

/// The pieces of which fragments are wanted.
fn coded<P>(wanted: &Wanted<P>) -> BTreeMap<Name, bool> {
    let mut out = BTreeMap::new();
    for (key, _) in wanted.iter() {
        if key.1.0 & SHARD != 0 {
            out.insert((key.1.0 & !SHARD, key.1.1), true);
        }
    }
    out
}

impl<P: Clone + Ord, S: Default> Slots<P, S> {
    pub fn new() -> Self {
        Slots { shards: BTreeMap::new(), made: 0, arrived: Vec::new() }
    }

    pub fn seeks(&self, name: &Name) -> bool {
        self.shards.contains_key(name)
    }

    pub fn arrive(&mut self, peer: P, name: Name, bytes: Vec<u8>) {
        self.arrived.push((peer, name, bytes));
    }

    /// The session has ended, so its fragments leave the line.
    pub fn close(&mut self) {
        for one in std::mem::take(&mut self.arrived) {
            if one.1.0 >= TABLE {
                self.arrived.push(one);
            }
        }
    }

    fn stands(&self, name: &Name, slot: u64) -> bool {
        match self.shards.get(name) {
            Some(held) => held.0 == slot,
            None => false,
        }
    }

    /// The shards come back from work. They count only in the slot from which they came.
    pub fn back(&mut self, name: Name, slot: u64, shards: S) {
        if self.stands(&name, slot) {
            self.shards.insert(name, (slot, Some(shards)));
        }
    }

    fn unsought(&self, coded: &BTreeMap<Name, bool>) -> Vec<Name> {
        let mut gone = Vec::new();
        for (name, _) in self.shards.iter() {
            if !coded.contains_key(name) {
                gone.push(*name);
            }
        }
        gone
    }

    /// Keeps a slot for exactly the pieces of which fragments are wanted.
    pub fn seek(&mut self, wanted: &Wanted<P>) {
        let coded = coded(wanted);
        let gone = self.unsought(&coded);
        remove_all(&mut self.shards, &gone);
        let names = keys(&coded);
        self.made += 1;
        for i in 0..names.len() {
            if !self.shards.contains_key(&names[i]) {
                self.shards.insert(names[i], (self.made, Some(S::default())));
            }
        }
    }

    /// A fragment goes to work, waits, or is dropped if its sender has no place or its piece is not sought.
    fn hand(
        &mut self,
        (shelf, chain): (&Shelf<P>, &Chain<P>),
        (peer, name, bytes): (P, Name, Vec<u8>),
        jobs: &mut Vec<Shard<P, S>>,
    ) {
        let Some((_, names)) = shelf.committee(chain, name) else { return };
        let Some(k) = place(&names, &peer) else { return };
        let Some((slot, held)) = self.shards.remove(&name) else { return };
        self.shards.insert(name, (slot, None));
        match held {
            Some(shards) => jobs.push(Shard { peer, name, shards, slot, n: names.len(), k, bytes }),
            None => self.arrived.push((peer, name, bytes)),
        }
    }

    /// Hands fragments to the shards of their pieces, one at a time for each piece.
    pub fn decode(&mut self, shelf: &Shelf<P>, chain: &Chain<P>) -> Vec<Shard<P, S>> {
        let (arrived, mut jobs) = (std::mem::take(&mut self.arrived), Vec::new());
        for one in arrived {
            self.hand((shelf, chain), one, &mut jobs);
        }
        jobs
    }
}
