//! A light client.
//!
//! The client holds a committee and the domain of its term. Honest members sign under a domain only
//! as members of its term, and a header names its domain. So a list that passes shows a final header
//! of the term, whatever its epoch, and the client skips all epochs of a term. It enters the next
//! term only on attestations of the turn by a quorum. These stay sound whatever leaks later, once
//! f + 1 members have erased keys of the term that had not leaked.

use crate::bytes::same;
use crate::committee::{Committee, faults, quorum};
use crate::header::{Header, epoch};
use crate::vote::{Proposal, Subject, attestation, body};
use crate::{Digest, list};

/// What a client holds: the height it has reached, the committee that votes after it, and the domain
/// of that committee's term.
#[derive(Clone)]
pub struct Client {
    length: u64,
    height: u64,
    domain: Digest,
    committee: Committee,
}

/// The committee that `input` encodes, if `turn` names it.
fn named(turn: &Header, input: &[u8]) -> Option<Committee> {
    let committee = Committee::decode(input)?;
    if turn.is_turn() && same(&committee.digest(), &turn.next) { Some(committee) } else { None }
}

impl Client {
    /// A client that trusts `turn` to be final: genesis, or a turn from a checkpoint. It needs the
    /// encoding of the committee that `turn` names.
    pub fn start(length: u64, turn: &Header, committee: &[u8]) -> Option<Client> {
        if length < 2 {
            return None;
        }
        let committee = named(turn, committee)?;
        Some(Client { length, height: turn.height, domain: turn.digest(), committee })
    }

    /// The height of the newest header taken.
    pub fn height(&self) -> u64 {
        self.height
    }

    /// The domain of the term in hand.
    pub fn domain(&self) -> &Digest {
        &self.domain
    }

    /// The committee in hand.
    pub fn committee(&self) -> &Committee {
        &self.committee
    }

    /// Whether `list` holds a quorum of finalize votes for `header`, proposed in `view` of the epoch
    /// of its height on the view `parent`, and the header belongs to the term in hand.
    pub fn finalized(&self, header: &Header, view: u64, parent: u64, list: &[u8]) -> bool {
        let proposal = Proposal {
            epoch: epoch(self.length, header.height),
            view,
            parent,
            payload: header.digest().to_vec(),
        };
        same(&header.domain, &self.domain)
            && list::check(
                &self.committee,
                &self.domain,
                &body(&Subject::Finalize(proposal)),
                quorum(self.committee.size()),
                list,
            )
    }

    /// Whether `list` holds `count` statements that `header` is final, with `count` from f + 1 to
    /// the quorum, and the header belongs to the term in hand.
    pub fn attested(&self, header: &Header, count: usize, list: &[u8]) -> bool {
        let n = self.committee.size();
        count > faults(n)
            && count <= quorum(n)
            && same(&header.domain, &self.domain)
            && list::check(
                &self.committee,
                &self.domain,
                &attestation(header.height, &header.digest()),
                count,
                list,
            )
    }

    /// Moves to a higher header of the term in hand that has passed and is no turn.
    fn climb(&mut self, header: &Header) -> bool {
        if header.height <= self.height || header.is_turn() {
            return false;
        }
        self.height = header.height;
        true
    }

    /// Takes a higher header of the term in hand on its finalization list. A turn is refused here.
    pub fn step(&mut self, header: &Header, view: u64, parent: u64, list: &[u8]) -> bool {
        self.finalized(header, view, parent, list) && self.climb(header)
    }

    /// Takes a higher header of the term in hand on `count` attestations. A turn is refused here.
    pub fn step_attested(&mut self, header: &Header, count: usize, list: &[u8]) -> bool {
        self.attested(header, count, list) && self.climb(header)
    }

    /// Enters the next term: `list` holds attestations of the turn `header` by a quorum, and
    /// `committee` encodes the committee that it names. The client is unchanged if this is refused.
    /// The domain ties the turn to the term, so its height is not tested against earlier steps.
    pub fn turn(&mut self, header: &Header, list: &[u8], committee: &[u8]) -> bool {
        if !self.attested(header, quorum(self.committee.size()), list) {
            return false;
        }
        match named(header, committee) {
            Some(next) => {
                self.committee = next;
                self.domain = header.digest();
                self.height = header.height;
                true
            }
            None => false,
        }
    }
}
