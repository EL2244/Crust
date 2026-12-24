//! Which entries and signatures on roots a node takes from its peers.

use super::{Chain, place};
use crate::board::{Entry, Post, Session};
use crate::posts;
use bytes::Bytes;
use std::collections::BTreeMap;
use varve::{Setup, Step, log};
use varve_keys::Step as KeyStep;

/// Whether posts of this step sign a root. They go from peer to peer alone.
pub(crate) fn vouches(step: u8) -> bool {
    step == Step::Show as u8 || step == KeyStep::Show as u8
}

/// Whether party j signed this head under its listed key. The head fits a post, and has no parts.
pub(crate) fn listed(setup: &Setup, step: u8, j: u16, signed: &[u8]) -> bool {
    let mut one = Vec::new();
    log::entry(j, signed, &[], &mut one);
    match log::read(setup.n, &setup.keys, &setup.sid, step, j, &one) {
        Ok(read) => read.len() == 1,
        Err(_) => false,
    }
}

/// Whether the pool holds an entry for this place. Roots share one place.
pub(crate) fn pooled(pool: &[Entry], entry: &Entry) -> bool {
    let mut held = false;
    for i in 0..pool.len() {
        held = held || same_place(&pool[i], entry);
    }
    held
}

fn same_place(one: &Entry, other: &Entry) -> bool {
    match (one.place(), other.place()) {
        (Some(a), Some(b)) => a.0 == b.0 && a.1 == b.1 && a.2 == b.2,
        (None, None) => true,
        _ => false,
    }
}

/// Whether two heads have one body, or both have none.
fn same_body(signed: &[u8], own: &Option<Bytes>) -> bool {
    let root = match own {
        Some(own) => posts::body(own),
        None => None,
    };
    match (posts::body(signed), root) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

fn is_party<P: Ord>(names: &[P], j: u16, peer: &P) -> bool {
    j >= 1 && usize::from(j) <= names.len() && names[usize::from(j) - 1] == *peer
}

/// The kinds of tests that a peer can spend.
const VOUCH: u8 = 0;
const ENTRY: u8 = 1;
const ROOT: u8 = 2;

/// Whether the peer may send this entry, and the kind of its test.
fn signer<P: Ord>(names: &[P], entry: &Entry, from: &P) -> (bool, u8) {
    match entry.place() {
        Some((_, _, j)) => (is_party(names, j, from), ENTRY),
        None => (place(names, from).is_some(), ROOT),
    }
}

/// What becomes of an entry.
pub(crate) enum Verdict {
    Refused,
    Pooled,
    /// A root goes to its test.
    Tested,
}

pub(crate) struct Gate<P> {
    /// Signatures on roots, by step and party.
    pub(super) vouches: BTreeMap<(u8, u16), Bytes>,
    /// When each peer last sent a false signature on a root, a false entry, or a root that went to a test.
    pub(super) tried: BTreeMap<(P, u8), u64>,
}

impl<P: Clone + Ord> Gate<P> {
    pub fn new() -> Self {
        Gate { vouches: BTreeMap::new(), tried: BTreeMap::new() }
    }

    pub fn clear(&mut self) {
        self.vouches.clear();
        self.tried.clear();
    }

    pub fn own(&mut self, step: u8, j: u16, signed: Bytes) {
        self.vouches.insert((step, j), signed);
    }

    fn spent(&self, from: &P, kind: u8, now: u64) -> bool {
        match self.tried.get(&(from.clone(), kind)) {
            Some(at) => *at == now,
            None => false,
        }
    }

    fn test(&mut self, setup: &Setup, from: &P, j: u16, signed: Bytes, now: u64) -> bool {
        let step = if signed.len() > 4 { signed[4] } else { 0 };
        let post = Post { step, size: signed.len() as u32, digest: [0; 48] };
        if !vouches(step)
            || self.vouches.contains_key(&(step, j))
            || self.spent(from, VOUCH, now)
            || !posts::fits(setup, &post, &signed)
        {
            return false;
        }
        if !listed(setup, step, j, &signed) {
            self.tried.insert((from.clone(), VOUCH), now);
            return false;
        }
        self.vouches.insert((step, j), signed);
        true
    }

    /// Keeps a party's first valid signature on a root of each kind, and says whether it is new.
    pub fn vouch(&mut self, chain: &Chain<P>, from: &P, signed: Bytes, now: u64) -> bool {
        let Some(session) = &chain.session else { return false };
        let Some(j) = place(&chain.names, from) else { return false };
        self.test(&session.setup, from, j, signed, now)
    }

    /// Whether an entry is worth a test: it comes from its signer, or from any member if it is a root, and
    /// its place is open on the board and in the pool.
    pub fn admits(&self, chain: &Chain<P>, pool: &[Entry], from: &P, entry: &Entry, now: u64) -> bool {
        let Some(session) = &chain.session else { return false };
        let (signer, kind) = signer(&chain.names, entry, from);
        signer && session.awaits(entry) && !pooled(pool, entry) && !self.spent(from, kind, now)
    }

    /// After a failed entry, or any tested root, no more of that kind is taken from the peer in the interval.
    pub fn judge(&mut self, session: &Session, from: &P, entry: &Entry, now: u64) -> Verdict {
        if entry.place().is_none() {
            self.tried.insert((from.clone(), ROOT), now);
            Verdict::Tested
        } else if entry.authentic(&session.setup) {
            Verdict::Pooled
        } else {
            self.tried.insert((from.clone(), ENTRY), now);
            Verdict::Refused
        }
    }

    /// The signatures of this step on the root that the node has signed, once they are t or more.
    pub fn quorum(&self, step: u8, own: &Option<Bytes>, t: usize) -> Option<Vec<(u16, Bytes, Bytes)>> {
        let mut held = Vec::new();
        for (key, signed) in self.vouches.iter() {
            if key.0 == step && same_body(signed, own) {
                held.push((key.1, signed.clone(), Bytes::new()));
            }
        }
        if held.len() < t { None } else { Some(held) }
    }
}
