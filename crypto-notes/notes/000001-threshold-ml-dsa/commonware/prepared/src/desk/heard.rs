//! Blocks that voters have announced.

use super::{Chain, RECENT, place};
use crate::streams::remove_all;
use chain_core::committee::faults;
use std::collections::BTreeMap;
use varve::wire::Digest;

/// The view, height and digest of a block.
pub(crate) type Told = (u64, (u64, Digest));

/// A block that voters have announced.
pub(crate) struct Seen {
    /// The lengths that they name.
    pub voters: BTreeMap<u16, u32>,
    /// Whether the node lacks it, once f' + 1 voters have announced it and the store has answered.
    pub lacks: Option<bool>,
    pub(super) asked: bool,
}

impl Seen {
    pub fn lacked(&self) -> bool {
        match self.lacks {
            Some(lacks) => lacks,
            None => false,
        }
    }
}

pub(crate) struct Heard<P> {
    pub seen: BTreeMap<Told, Seen>,
    /// The last view for which each voter has announced a block, and announcements for the next epoch.
    pub(super) told: BTreeMap<u16, u64>,
    pub(super) early: BTreeMap<P, Vec<(Told, u32)>>,
    /// The heights of an epoch, and the most bytes of a block.
    length: u64,
    largest: usize,
}

impl<P: Clone + Ord> Heard<P> {
    pub fn new(length: u64, largest: usize) -> Self {
        Heard { seen: BTreeMap::new(), told: BTreeMap::new(), early: BTreeMap::new(), length, largest }
    }

    fn wait(&mut self, from: &P, key: Told, size: u32) {
        let mut early = match self.early.remove(from) {
            Some(early) => early,
            None => Vec::new(),
        };
        if early.len() < RECENT {
            early.push((key, size));
        }
        self.early.insert(from.clone(), early);
    }

    /// The blocks that voter k has announced.
    fn own(&self, k: u16) -> Vec<Told> {
        let mut own = Vec::new();
        for (key, seen) in self.seen.iter() {
            if seen.voters.contains_key(&k) {
                own.push(*key);
            }
        }
        own
    }

    /// The oldest announcement of voter k gives way if it has too many.
    fn make_room(&mut self, k: u16) {
        let own = self.own(k);
        if own.len() >= RECENT
            && let Some(mut seen) = self.seen.remove(&own[0])
        {
            seen.voters.remove(&k);
            if !seen.voters.is_empty() {
                self.seen.insert(own[0], seen);
            }
        }
    }

    fn rises(&self, k: u16, view: u64) -> bool {
        match self.told.get(&k) {
            Some(last) => *last < view,
            None => true,
        }
    }

    /// Whether a party of the session announces a block of the next epoch.
    fn ahead(&self, chain: &Chain<P>, from: &P, height: u64) -> bool {
        height / self.length == (chain.height + 1) / self.length + 1 && place(&chain.names, from).is_some()
    }

    fn counts(&self, chain: &Chain<P>, k: u16, key: &Told, size: u32) -> bool {
        key.1.0 > chain.height
            && chain.voters.len() >= 4
            && key.1.0 / self.length == (chain.height + 1) / self.length
            && size as usize <= self.largest
            && self.rises(k, key.0)
    }

    fn note(&mut self, n: usize, k: u16, key: Told, size: u32) -> (bool, bool) {
        self.told.insert(k, key.0);
        self.make_room(k);
        let mut seen = match self.seen.remove(&key) {
            Some(seen) => seen,
            None => Seen { voters: BTreeMap::new(), lacks: None, asked: false },
        };
        seen.voters.insert(k, size);
        let (news, ask) = (seen.lacked(), seen.voters.len() > faults(n) && !seen.asked);
        seen.asked = seen.asked || ask;
        self.seen.insert(key, seen);
        (news, ask)
    }

    /// Notes that a voter holds a block, once for a view. Among f' + 1 voters one is honest, so the block has
    /// passed. It says whether a lacked block has a new holder, and whether to ask the store for the block.
    pub fn have(&mut self, chain: &Chain<P>, from: &P, key: Told, size: u32) -> (bool, bool) {
        if self.ahead(chain, from, key.1.0) {
            self.wait(from, key, size);
            return (false, false);
        }
        match place(&chain.voters, from) {
            Some(k) if self.counts(chain, k, &key, size) => self.note(chain.voters.len(), k, key, size),
            _ => (false, false),
        }
    }

    /// The node votes for this block, so it holds it.
    pub fn voted(&mut self, key: Told) {
        if let Some(seen) = self.seen.get_mut(&key) {
            (seen.lacks, seen.asked) = (Some(false), true);
        }
    }

    /// A drawn block has this view, height and digest. It counts only if voters announced it so.
    pub fn taken(&mut self, key: Told) -> bool {
        match self.seen.get_mut(&key) {
            Some(seen) => {
                seen.lacks = Some(false);
                true
            }
            None => false,
        }
    }

    /// The store has answered. The answer counts only if this record asked and nothing else is known. It says whether the block is
    /// to be drawn.
    pub fn held(&mut self, key: Told, held: bool) -> bool {
        match self.seen.get_mut(&key) {
            Some(seen) if seen.asked && seen.lacks.is_none() => {
                seen.lacks = Some(!held);
                !held
            }
            _ => false,
        }
    }

    /// A block of this height is final.
    pub fn finalized(&mut self, height: u64) {
        let mut gone = Vec::new();
        for (key, _) in self.seen.iter() {
            if key.1.0 <= height {
                gone.push(*key);
            }
        }
        remove_all(&mut self.seen, &gone);
    }

    fn replay(&mut self, chain: &Chain<P>, from: &P, told: &[(Told, u32)], asks: &mut Vec<Told>) -> bool {
        let mut news = false;
        for i in 0..told.len() {
            let (new, ask) = self.have(chain, from, told[i].0, told[i].1);
            news = news || new;
            if ask {
                asks.push(told[i].0);
            }
        }
        news
    }

    /// An epoch begins, so views start again and the announcements that waited count now.
    pub fn begin(&mut self, chain: &Chain<P>) -> (bool, Vec<Told>) {
        self.told.clear();
        let early = std::mem::take(&mut self.early);
        let (mut news, mut asks) = (false, Vec::new());
        for (from, told) in early.iter() {
            let new = self.replay(chain, from, told, &mut asks);
            news = news || new;
        }
        (news, asks)
    }
}
