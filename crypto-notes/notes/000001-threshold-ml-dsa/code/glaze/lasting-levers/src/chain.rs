//! The chain of a session from Multiply on: which blocks open what in each round. Signers and the coordinator keep the
//! same value.
use crate::claims::LANES;
use crate::layout::Layout;
use crate::pairs::Digest;
use glaze_joined::wire::digest;

/// The digest after bytes that came beside the channel.
pub(crate) fn fold(before: &Digest, bytes: &[u8]) -> Digest {
    digest("glaze-levers/fold", &[before, bytes])
}

/// The state of the chain before a round.
pub(crate) struct Chain {
    /// For each opened block its step: 0 for the squares, 1 + r for round r of its program, and R + 2 once it is ready.
    steps: Vec<usize>,
    blocks: usize,
    end: usize,
    /// Rounds so far.
    round: usize,
}

impl Chain {
    /// The round of Multiply, in which the first two blocks open, or all.
    pub(crate) fn new(layout: &Layout, ahead: bool) -> Chain {
        let first = if ahead && layout.blocks > 2 { 2 } else { layout.blocks };
        Chain { steps: vec![0; first], blocks: layout.blocks, end: layout.rounds() + 2, round: 0 }
    }

    /// Whether this is the round of Multiply.
    pub(crate) fn first(&self) -> bool {
        self.round == 0
    }

    /// Whether the spare sums open in this round, after all other values.
    pub(crate) fn spare(&self) -> bool {
        self.round == 1
    }

    /// The blocks whose squares open in this round.
    pub(crate) fn squared(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for b in 0..self.steps.len() {
            if self.steps[b] == 0 {
                out.push(b);
            }
        }
        out
    }

    /// The blocks in their programs, each with the round of its program.
    pub(crate) fn running(&self) -> Vec<[usize; 2]> {
        let mut out = Vec::new();
        for b in 0..self.steps.len() {
            if 0 < self.steps[b] && self.steps[b] < self.end {
                out.push([b, self.steps[b] - 1]);
            }
        }
        out
    }

    /// The count of values in this round.
    pub(crate) fn values(&self, layout: &Layout) -> usize {
        let (running, mut out) = (self.running(), self.squared().len() * layout.per_block * layout.sources());
        for i in 0..running.len() {
            out += layout.openings(running[i][1]);
        }
        out + if self.spare() { LANES * layout.groups } else { 0 }
    }

    /// Whether a block is unopened, so that the reply holds a byte for the word.
    pub(crate) fn waits(&self) -> bool {
        self.steps.len() < self.blocks
    }

    /// Whether no block is in its steps.
    pub(crate) fn empty(&self) -> bool {
        self.squared().is_empty() && self.running().is_empty()
    }

    /// Whether all blocks are ready.
    pub(crate) fn over(&self) -> bool {
        self.empty() && !self.waits()
    }

    /// After a reply, with the word or without.
    pub(crate) fn advance(&mut self, word: bool) {
        for b in 0..self.steps.len() {
            self.steps[b] += (self.steps[b] < self.end) as usize;
        }
        if word {
            self.steps.push(0);
        }
        self.round += 1;
    }
}
