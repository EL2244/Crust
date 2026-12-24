//! The validator: headers, bytes and the five steps of Section 12.
use crate::archive::Archive;
use crate::bundle::*;
use crate::checks::Ck;
use crate::net::Net;
use crate::pool::*;
use crate::state::Undo;
use crate::tower::Claim;
use crate::wire;
use crate::word::*;

/// The words of a header that concern the ledger.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Header {
    pub anchor: W,
    pub shielded: W,
    pub transparent: W,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// The bytes are not this block. The header stays open.
    OtherBytes,
    Anchor,
    Size,
    Sorted,
    Rule(Ck),
    Header,
    Proof,
}

/// The back end's Check on one stamp.
pub type Check<'a> = &'a dyn Fn(&Claim, &[u8]) -> bool;

/// A validator that also keeps the public data, and what undoes its last blocks.
#[derive(Clone)]
pub struct Node {
    pub chain: Archive,
    pub pool: Pool,
}

pub struct Taken {
    pub block: Block,
    undo: Undo,
    pool: Pool,
}

impl Node {
    pub fn new(net: &Net, issuance: u64) -> Self {
        Node { chain: Archive::new(net), pool: Pool::new(issuance) }
    }

    pub fn accept(&mut self, net: &Net, header: &Header, shielded: &[u8], transparent: &[u8], check: Check) -> Result<Taken, Refusal> {
        let block = wire::parse_block(net, shielded).filter(|b| b.digest(net) == header.shielded).ok_or(Refusal::OtherBytes)?;
        if PoolBlock::digest(net, transparent) != header.transparent {
            return Err(Refusal::OtherBytes);
        }
        let state = &mut self.chain.state;
        let claims: Vec<Claim> = block.stamps.iter().map(|k| Claim::new(net, state, k)).collect::<Option<_>>().ok_or(Refusal::Anchor)?;
        if block.bodies().any(|y| state.anchor(y.1).is_none()) {
            return Err(Refusal::Anchor);
        }
        let evidence: usize = block.stamps.iter().map(|k| k.evidence.len()).sum();
        if evidence > net.p.evidence_limit || shielded.len() - evidence > net.p.body_limit || transparent.len() > MAX_POOL_BYTES {
            return Err(Refusal::Size);
        }
        if !block.sorted(net) {
            return Err(Refusal::Sorted);
        }
        let height = state.n;
        let done = state.apply(net, &block).map_err(Refusal::Rule)?;
        let rest = || {
            if state.tip().word != header.anchor {
                return Err(Refusal::Header);
            }
            if !claims.iter().zip(&block.stamps).all(|(c, k)| check(c, &k.evidence)) {
                return Err(Refusal::Proof);
            }
            let x = PoolBlock::parse(transparent).ok_or(Refusal::Rule(crate::checks::slot(2)))?;
            self.pool.apply(net, height, &x, &block).map_err(Refusal::Rule)
        };
        match rest() {
            Err(e) => {
                state.undo(net, done.undo);
                Err(e)
            }
            Ok(pool) => {
                let undo = self.chain.file(net, &block, done);
                Ok(Taken { block, undo, pool: std::mem::replace(&mut self.pool, pool) })
            }
        }
    }

    pub fn undo(&mut self, net: &Net, t: Taken) {
        self.chain.pop(net, &t.block, t.undo);
        self.pool = t.pool;
    }

    /// What a miner sends for these stamps and sections: header, shielded bytes and transparent bytes. Where the block
    /// breaks a rule, the header's anchor or the state digest is 0.
    pub fn assemble(&mut self, net: &Net, stamps: Vec<Stamp>, mut pool: PoolBlock) -> (Header, Vec<u8>, Vec<u8>) {
        let mut block = Block { stamps, mints: vec![] };
        block.mints = pool.mints(net, &block);
        pool.state_digest = self.pool.next(net, self.chain.len(), &pool, &block).map_or(ZERO, |p| p.digest(net));
        let state = &mut self.chain.state;
        let anchor = state.apply(net, &block).map_or(ZERO, |done| {
            let word = state.tip().word;
            state.undo(net, done.undo);
            word
        });
        let transparent = pool.to_bytes();
        let header = Header { anchor, shielded: block.digest(net), transparent: PoolBlock::digest(net, &transparent) };
        (header, wire::block(net, &block), transparent)
    }
}
