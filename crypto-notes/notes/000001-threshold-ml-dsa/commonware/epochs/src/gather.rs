//! Attestations of one header.

use crate::wire::Attestation;
use bytes::Bytes;
use chain_core::{Digest, header::Header, vote};
use chain_scheme::{Backend, Party, Signature, Voters};
use commonware_cryptography::PublicKey;
use commonware_utils::Participant;
use std::collections::{BTreeMap, VecDeque};

/// Attestations of headers that the node has not yet taken, kept for each sender.
const EARLY: usize = 4;

/// The check of a member's signature on a body, under the domain of a term.
pub(crate) trait Checks {
    fn passes(&self, index: u32, body: &[u8], signature: &[u8]) -> bool;
}

impl<P: PublicKey, B: Backend> Checks for Party<P, B> {
    fn passes(&self, index: u32, body: &[u8], signature: &[u8]) -> bool {
        self.verify(Participant::new(index), body, signature)
    }
}

/// Attestations of one header, as they come in.
pub(crate) struct Attested<V> {
    pub(crate) header: Header,
    pub(crate) digest: Digest,
    pub(crate) party: V,
    pub(crate) signatures: BTreeMap<u32, Signature>,
}

pub(crate) type Gather<P, B> = Attested<Party<P, B>>;

impl<V: Checks> Attested<V> {
    fn of(header: &Header, party: V) -> Self {
        Attested { header: header.clone(), digest: header.digest(), party, signatures: BTreeMap::new() }
    }

    pub(crate) fn attestation(&self, index: u32, signature: Signature) -> Attestation {
        Attestation { height: self.header.height, digest: self.digest, index, signature }
    }

    /// Adds an attestation. It is false if a signature on this header is invalid.
    pub(crate) fn add(&mut self, new: Attestation) -> bool {
        if new.digest != self.digest || self.signatures.contains_key(&new.index) {
            return true;
        }
        let body = vote::attestation(self.header.height, &self.digest);
        let valid = self.party.passes(new.index, &body, new.signature.as_ref());
        if valid {
            self.signatures.insert(new.index, new.signature);
        }
        valid
    }

    /// Takes what a sender attested early, up to this header's height. It is false if a signature on this
    /// header is invalid.
    pub(crate) fn add_early(&mut self, waiting: &mut VecDeque<Attestation>) -> bool {
        let mut valid = true;
        while !waiting.is_empty() && waiting[0].height <= self.header.height {
            valid = self.add_due(waiting.pop_front()) && valid;
        }
        valid
    }

    fn add_due(&mut self, early: Option<Attestation>) -> bool {
        match early {
            Some(early) if early.height == self.header.height => self.add(early),
            _ => true,
        }
    }
}

impl<P: PublicKey, B: Backend> Gather<P, B> {
    pub(crate) fn new(header: &Header, voters: Voters<P, B>) -> Self {
        Self::of(header, Party::verifier(voters))
    }

    pub(crate) fn list(&self, count: usize) -> Option<Bytes> {
        let signatures = self.signatures.iter().map(|(i, s)| (Participant::new(*i), s.clone()));
        self.party.voters().assemble(count, signatures).ok()
    }
}

/// Keeps an attestation that came early, if it lies above those of its sender. The lowest gives way.
pub(crate) fn keep_early(waiting: &mut VecDeque<Attestation>, new: Attestation) {
    if waiting.is_empty() || waiting[waiting.len() - 1].height < new.height {
        waiting.push_back(new);
    }
    if waiting.len() > EARLY {
        waiting.pop_front();
    }
}

/// What a node does with an attested turn that ends its term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Course {
    /// It is the turn that the node waits on.
    Pass,
    /// The node has not reached its height.
    Fetch,
    /// The node is on a false branch.
    Halt,
}

/// The course for a turn with this height and digest. `pending` is the digest of the turn that the node waits on.
pub(crate) fn course(pending: Option<&Digest>, tip: u64, height: u64, digest: &Digest) -> Course {
    match pending {
        Some(pending) if *pending == *digest => Course::Pass,
        None if height > tip => Course::Fetch,
        _ => Course::Halt,
    }
}
