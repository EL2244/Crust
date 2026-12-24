//! A client that holds the committee of a term, and reads one card for each epoch and one signature for each block.

use crate::record::vouched;
use crate::session::message;
use chain_core::{
    Digest,
    committee::{Committee, faults},
    header::{Header, epoch, is_last},
    vote::Proposal,
};
use freshet::{Carded, Setting};

/// The keys of one epoch.
pub struct Keys {
    domain: Digest,
    epoch: u64,
    carded: Carded,
}

impl Keys {
    /// Takes a card with the vouches of f + 1 members.
    pub fn new(committee: &Committee, domain: &Digest, epoch: u64, card: &[u8]) -> Option<Self> {
        let (_, end) = vouched(committee, domain, epoch, faults(committee.size()) + 1, card)?;
        let (carded, _) = Carded::read(&Setting::new(committee.size()).ok()?, card).ok()?;
        if end == card.len() { Some(Self { domain: *domain, epoch, carded }) } else { None }
    }

    /// Whether the header is final, on a chain with epochs of `length` heights. A last block is never signed.
    pub fn is_final(
        &self,
        length: u64,
        header: &Header,
        view: u64,
        parent: u64,
        finalization: &[u8],
    ) -> bool {
        let proposal = Proposal { epoch: self.epoch, view, parent, payload: header.digest().to_vec() };
        length >= 2
            && !is_last(length, header.height)
            && !header.is_turn()
            && header.domain == self.domain
            && epoch(length, header.height) == self.epoch
            && self.carded.verify(&message(&self.domain, &proposal), finalization)
    }
}
