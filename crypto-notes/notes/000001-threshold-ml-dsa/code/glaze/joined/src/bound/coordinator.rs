//! The coordinator in the bound form: it forms the nodes, adds up the gates and takes the seals off. It holds no
//! secret, and no signer trusts it.
use super::pool::CUT;
use super::{GATE, Gate, PROVE, SCORE, STRING};
use crate::coordinator;
use crate::keys::Group;
use crate::pool::{Pool, Request};
use crate::steer::Pick;
use crate::wire::{Digest, HEAD};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use moulin_mpc::error::{Abort, check};
use moulin_mpc::session::{Coordinator, Replies};

/// What the coordinator holds of a ready pool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Public {
    /// What it holds in the plain form.
    pub plain: crate::pool::Public,
    /// The last node.
    pub trunk: Digest,
}

/// The sum of the gates toward each member, from replies that begin with the gates of their sender. None unless each
/// member has replied with its gates.
pub fn sums(members: usize, replies: &[Vec<u8>]) -> Option<Vec<Gate>> {
    let mut out = vec![[0u8; GATE]; members];
    if replies.len() != members {
        return None;
    }
    for from in 0..members {
        if replies[from].len() < GATE * (members - 1) {
            return None;
        }
        for to in 0..members {
            if to != from {
                let at = GATE * if to > from { to - 1 } else { to };
                for i in 0..GATE {
                    out[to][i] ^= replies[from][at + i];
                }
            }
        }
    }
    Some(out)
}

/// The requests of one round.
pub struct Requests {
    front: Vec<u8>,
    replies: Replies,
    /// The pool, if this is the last request.
    pub done: Option<Public>,
}

impl Requests {
    /// The request to the party at this place.
    pub fn to(&self, place: usize) -> Vec<u8> {
        let mut out = self.front.clone();
        out.extend_from_slice(self.replies.common(place));
        out.extend_from_slice(self.replies.private(place));
        out
    }
}

/// The coordinator of a pool.
pub struct Trunk<E> {
    plain: Coordinator<Pool<E>>,
    group: Digest,
    set: Vec<usize>,
    task: Vec<u8>,
    node: Digest,
    round: u32,
}

impl<E: Engine> Trunk<E> {
    /// The coordinator, and the task to send to the signers.
    pub fn new(request: &Request) -> Result<(Self, Vec<u8>), Abort> {
        let ((plain, task), s) = (Pool::coordinator(request)?, request.setting());
        let (group, set) = (s.group, s.set.clone());
        Ok((Self { plain, group, set, task: task.clone(), node: [0; 64], round: 0 }, task))
    }

    /// The first request, from the strings in the order of the set.
    pub fn strings(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let mut out = Vec::with_capacity(STRING * self.set.len());
        check(Abort::OutOfTurn, self.round == 0 && replies.len() == self.set.len())?;
        for i in 0..replies.len() {
            check(Abort::Message, replies[i].len() == STRING)?;
            out.extend_from_slice(&replies[i]);
        }
        (self.node, self.round) = (super::first(&self.group, &self.task, &out), 1);
        Ok(out)
    }

    /// The second half of a round: the sum of the gates toward each member.
    pub fn gates(&self, replies: &[Vec<u8>]) -> Result<Vec<Gate>, Abort> {
        for i in 0..replies.len() {
            check(Abort::Message, replies[i].len() == GATE * (self.set.len() - 1))?;
        }
        sums(self.set.len(), replies).ok_or(Abort::Message)
    }

    /// Takes the message of the party at this place. A refused message changes nothing.
    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        check(Abort::OutOfTurn, self.round > 0)?;
        self.plain.take(place, message)
    }

    /// Closes the round once all messages are in, and gives the next requests.
    pub fn close(&mut self, crs: &Crs) -> Result<Requests, Abort> {
        let turn = self.plain.close(crs)?;
        let common = turn.replies.common(0);
        let mut front = (common.len() as u32).to_le_bytes().to_vec();
        for place in 0..self.set.len() {
            front.extend_from_slice(&super::part(self.set[place], turn.replies.private(place)));
        }
        self.node = super::next(&self.node, self.round, common, &front[CUT..]);
        self.round += 1;
        let done = turn.done.map(|plain| Public { plain, trunk: self.node });
        Ok(Requests { front, replies: turn.replies, done })
    }
}

/// One block at the coordinator, from the replies to Commit on.
pub struct Block<'a> {
    plain: coordinator::Block<'a>,
    group: &'a Group,
    pool: &'a Public,
    block: usize,
    /// For Reveal, Score and Prove: the node, and the sums of the gates on it.
    nodes: [Digest; 3],
    sums: [Vec<Gate>; 3],
}

impl<'a> Block<'a> {
    /// Sums the padded cells of the replies to Commit, as in the plain form.
    pub fn new(group: &'a Group, pool: &'a Public, block: usize, replies: &[Vec<u8>]) -> Option<Block<'a>> {
        let plain = coordinator::Block::new(group, &pool.plain, block, replies)?;
        let (nodes, sums) = ([[0; 64]; 3], [Vec::new(), Vec::new(), Vec::new()]);
        Some(Block { plain, group, pool, block, nodes, sums })
    }

    /// The request for Reveal.
    pub fn reveal_request(&self) -> Vec<u8> {
        self.plain.listed_request(super::lists_sums(self.group))
    }

    /// The replies to step number at of the three, with gates and seals taken off. It keeps the sums of the gates.
    fn open(&mut self, at: usize, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let set = &self.pool.plain.set;
        let (sums, mut out) = (sums(set.len(), replies)?, Vec::with_capacity(set.len()));
        for l in 0..set.len() {
            let mut reply = replies[l][GATE * (set.len() - 1)..].to_vec();
            super::seal(&self.group.digest, set, &self.nodes[at], set[l], &sums[l], &mut reply);
            out.push(reply);
        }
        self.sums[at] = sums;
        Some(out)
    }

    /// A request to each member, with the sum of its gates on the node of step number at after the head.
    fn each(&self, at: usize, plain: &[&[u8]]) -> Vec<Vec<u8>> {
        let sums = &self.sums[at];
        let mut out = Vec::with_capacity(sums.len());
        for l in 0..sums.len() {
            let request = plain[l % plain.len()];
            let mut own = request[..HEAD].to_vec();
            own.extend_from_slice(&sums[l]);
            own.extend_from_slice(&request[HEAD..]);
            out.push(own);
        }
        out
    }

    /// Takes the sealed seeds. False unless each opens its commitment.
    pub fn take_seeds(&mut self, message: &[u8], replies: &[Vec<u8>]) -> bool {
        let (mu, mut bound) = (glaze::fips::mu(&self.group.public, message), [0u8; 64]);
        bound.copy_from_slice(&self.plain.reveal_request()[HEAD..]);
        self.nodes[0] = super::revealed(&self.pool.trunk, self.block, &mu, &bound);
        let Some(seeds) = self.open(0, replies) else { return false };
        self.plain.take_seeds(message, &seeds)
    }

    /// The pick of attempt k, if it has one. Calls for different attempts may run side by side.
    pub fn steer(&self, k: usize) -> Option<Pick> {
        self.plain.steer(k)
    }

    /// The request for Score to each member.
    pub fn score_requests(&mut self, picks: Vec<Option<Pick>>) -> Vec<Vec<u8>> {
        let plain = self.plain.score_request(picks);
        self.nodes[1] = super::branch(&self.nodes[0], SCORE, &plain);
        self.each(0, &[&plain])
    }

    /// Takes the sealed scores. False unless each reply holds one value for each attempt.
    pub fn take_scores(&mut self, replies: &[Vec<u8>]) -> bool {
        let Some(scores) = self.open(1, replies) else { return false };
        self.plain.take_scores(&scores)
    }

    /// The attempts whose scores sum into the window.
    pub fn passing(&self) -> Vec<usize> {
        self.plain.passing()
    }

    /// The attempt to call, as in the plain form.
    pub fn call(&self) -> Option<usize> {
        self.plain.call()
    }

    /// The request for Prove on attempt k to each member, or none if it has no scores.
    pub fn prove_requests(&mut self, k: usize) -> Vec<Vec<u8>> {
        let plain = self.plain.prove_request(k);
        if plain.len() < HEAD {
            return Vec::new();
        }
        self.nodes[2] = super::branch(&self.nodes[1], PROVE, &plain);
        self.each(1, &[&plain])
    }

    /// The request for Answer to each member, from the sealed replies to Prove. None unless each length fits.
    pub fn answer_requests(&mut self, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let proofs = self.open(2, replies)?;
        let plain = self.plain.answer_requests(&proofs)?;
        let mut parts = Vec::with_capacity(plain.len());
        for l in 0..plain.len() {
            parts.push(&plain[l][..]);
        }
        Some(self.each(2, &parts))
    }

    /// The signature on attempt k from the responses, as in the plain form.
    pub fn combine(&self, k: usize, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        self.plain.combine(k, replies)
    }
}
