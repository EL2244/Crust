//! The constants of a chain and its branches.
use crate::check::{need, Checked};
use crate::coin::Scheme;
use crate::word::{distinct, Word};

/// Blocks in an epoch (W4).
pub const E: u32 = 4096;
/// The depth of reorganizations and of coinbase maturity (U0).
pub const DEEP: u32 = 100;
/// The hold at genesis (C3a).
pub const HOLD: u32 = 10;
/// Bytes in a block, after its header (C2).
pub const BLOCK_BYTES: usize = 2_000_000;
pub const BLOCK_STAMPS: usize = 254;
pub const BLOCK_TACHYGRAMS: usize = 131_071;

pub fn epoch(height: u32) -> u64 {
    (height / E) as u64
}

/// The rules in force from the height `from`.
#[derive(Clone, Debug)]
pub struct Branch {
    pub from: u32,
    pub id: u32,
    pub format: u32,
    pub hold: u32,
    /// The schemes admitted for coins.
    pub schemes: Vec<Scheme>,
    pub proof_key: Word,
}

#[derive(Clone, Debug)]
pub struct Params {
    pub network: u32,
    /// What the coinbase at a height issues.
    pub subsidy: fn(u32) -> u64,
    branches: Vec<Branch>,
}

impl Params {
    /// The branches are listed by height, the first from genesis. C3a and C9 limit what a later one may change.
    pub fn new(network: u32, subsidy: fn(u32) -> u64, branches: Vec<Branch>) -> Checked<Params> {
        assert!(branches[0].from == 0 && branches.windows(2).all(|b| b[0].from < b[1].from));
        need("C9.branch-ids", distinct(branches.iter().map(|b| b.id)))?;
        need("C3a.hold-range", branches.iter().all(|b| HOLD <= b.hold && b.hold < E))?;
        for b in branches.windows(2) {
            need("C9.hold-rises", b[0].hold <= b[1].hold)?;
            need("C3a.hold-boundary", b[0].hold == b[1].hold || b[1].from % E == 0)?;
            need("C9.schemes-stay", b[0].schemes.iter().all(|s| b[1].schemes.contains(s)))?;
        }
        Ok(Params { network, subsidy, branches })
    }

    pub fn branch(&self, height: u32) -> &Branch {
        self.branches.iter().rev().find(|b| b.from <= height).unwrap()
    }

    pub fn longest_hold(&self) -> u32 {
        self.branches.iter().map(|b| b.hold).max().unwrap()
    }
}
