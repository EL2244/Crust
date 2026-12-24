//! The process of one party under one key. It holds pools, blocks in work, free attempts and open lists in memory. A
//! mark is a place of ownership: an attempt is free in the stock, listed in its list, and spent once it is dropped.
use crate::Abort;
use crate::Digest;
use crate::Name;
use crate::Parties;
use crate::block::Block;
use crate::list::List;
use crate::pool::Pool;
use crate::score::Noise;
use crate::signer::Signer;
use crate::wipe::Wiped;
use mldsa::Poly;
use rime::parts::Vector;

/// The most pools, blocks in work and open lists, and the most attempts in all three states.
const STATES: usize = 16;
const ATTEMPTS: usize = 1024;
/// The most pools in the life of a process.
pub(crate) const NAMES: usize = 1 << 16;

/// What a group draws for an attempt: the nonce, and the noise of its score or the coins of its test.
pub(crate) struct Drawn {
    pub y: Vector,
    pub noise: Noise,
    pub coins: Wiped<[u64; 64]>,
}
/// An attempt whose commitment has opened.
pub(crate) struct Attempt {
    pub pool: Name,
    pub set: Parties,
    pub j: u16,
    pub ct: Digest,
    pub w: Vec<Poly>,
    /// The draws of the own groups, in the order of the pool's links.
    pub drawn: Vec<Drawn>,
}

/// A party at work. It is never stored, copied or resumed, and a restart spends all that it holds.
pub struct Keeper {
    pub(crate) s: Signer,
    pub(crate) pools: Vec<Pool>,
    pub(crate) blocks: Vec<Block>,
    pub(crate) free: Vec<Attempt>,
    pub(crate) lists: Vec<List>,
    /// The names of all pools that the process has kept, those that have ended too.
    named: Vec<Name>,
}

/// The name with which a request starts.
pub(crate) fn head(request: &[u8]) -> Result<Name, Abort> {
    crate::pack::Reader::new(Abort::Malformed).array(request)
}

impl Keeper {
    /// A process with no pool.
    pub fn new(s: Signer) -> Self {
        Self {
            s,
            pools: Vec::new(),
            blocks: Vec::new(),
            free: Vec::new(),
            lists: Vec::new(),
            named: Vec::new(),
        }
    }
    /// The signer, which makes pools.
    pub fn signer(&self) -> &Signer {
        &self.s
    }
    /// The number of free attempts.
    pub fn free(&self) -> usize {
        self.free.len()
    }
    /// The names of the open lists, so that the host can close those that stall.
    pub fn lists(&self) -> Vec<Name> {
        let mut out = Vec::new();
        for at in 0..self.lists.len() {
            out.push(self.lists[at].name);
        }
        out
    }
    /// The place of a kept pool.
    pub(crate) fn pool(&self, name: &Name) -> Result<usize, Abort> {
        let mut at = 0;
        while at < self.pools.len() && self.pools[at].name() != *name {
            at += 1;
        }
        if at < self.pools.len() { Ok(at) } else { Err(Abort::Refused) }
    }
    /// Keeps a pool of this key and party, whose name no earlier pool of this process has borne.
    pub fn keep(&mut self, pool: Pool) -> Result<(), Abort> {
        let (name, mut fine) = (pool.name(), pool.gid == self.s.g.gid && pool.i == self.s.i);
        for at in 0..self.named.len() {
            fine &= self.named[at] != name;
        }
        if !fine || self.pools.len() >= STATES || self.named.len() >= NAMES {
            return Err(Abort::Refused);
        }
        self.named.push(name);
        self.pools.push(pool);
        Ok(())
    }
    /// Ends a pool, and spends its blocks, its free attempts and each list that names it or holds one of its attempts.
    pub fn forget(&mut self, name: &Name) {
        ct::wiped!(crate::wipe::SMALL, {
            let mut at = self.lists.len();
            while at > 0 {
                at -= 1;
                if self.lists[at].reads(name) {
                    self.lists.remove(at);
                }
            }
            at = self.blocks.len();
            while at > 0 {
                at -= 1;
                if self.blocks[at].pool == *name {
                    self.blocks.remove(at);
                }
            }
            at = self.free.len();
            while at > 0 {
                at -= 1;
                if self.free[at].pool == *name {
                    self.free.remove(at);
                }
            }
            if let Ok(at) = self.pool(name) {
                self.pools.remove(at);
            }
        })
    }
    /// Closes a list that has stalled, and spends all that it holds.
    pub fn close(&mut self, name: &Name) {
        ct::wiped!(crate::wipe::SMALL, {
            let _ = self.take_list(name);
        })
    }
    /// Drops all blocks in work, and spends their attempts.
    pub fn drop_blocks(&mut self) {
        self.blocks.clear();
    }
    /// Takes an open list out of the process. A step that passes puts it back.
    pub(crate) fn take_list(&mut self, name: &Name) -> Result<List, Abort> {
        let mut at = 0;
        while at < self.lists.len() && self.lists[at].name != *name {
            at += 1;
        }
        if at < self.lists.len() { Ok(self.lists.remove(at)) } else { Err(Abort::Refused) }
    }
    /// Whether a list of this name can open.
    pub(crate) fn room_for_list(&self, name: &Name) -> bool {
        let mut fine = self.lists.len() < STATES;
        for at in 0..self.lists.len() {
            fine &= self.lists[at].name != *name;
        }
        fine
    }
    /// Whether a block of count attempts fits.
    pub(crate) fn room_for_block(&self, count: usize) -> bool {
        let mut held = self.free.len() + count;
        for at in 0..self.blocks.len() {
            held += self.blocks[at].count;
        }
        for at in 0..self.lists.len() {
            held += self.lists[at].attempts.len();
        }
        self.blocks.len() < STATES && held <= ATTEMPTS
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Form, lab};

    #[test]
    fn a_keeper_keeps_65536_pools_in_its_life() {
        let (_, mut signers) = lab::deal(&lab::description(Form::Pairs, 13, 4, 4, 3), "life");
        let pools = ["one", "two"].map(|label| lab::ideal(&signers, 15, 16, 0, label).0.remove(0));
        let mut k = Keeper::new(signers.remove(0));
        k.named = vec![[0; 16]; 65_535];
        assert_eq!(pools.map(|pool| k.keep(pool)), [Ok(()), Err(Abort::Refused)]);
    }
}
