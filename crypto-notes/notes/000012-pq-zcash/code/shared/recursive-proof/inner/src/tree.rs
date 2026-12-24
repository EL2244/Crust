//! Epoch trees and records (notes/sets/pruned-epoch-nonspend.md, sections 2 and 3), under the one-word rule.
use prover::hash::{compress, keccak_p};
use std::cmp::Ordering;

/// Four words, the size of a digest. As a number, word 3 is highest.
pub type Quad = [u64; 4];
/// The last lane of a call: seven bytes of position, then the domain byte with TurboSHAKE's last padding bit.
pub const POS_LEAF: u64 = 0xab04 << 48;
pub const POS_NODE: u64 = 0xab05 << 48;
pub const POS_RECORD: u64 = 0xac << 56;
/// Levels of digests that a line can climb, the leaves' included.
pub const MAX_DEPTH: usize = 14;

pub fn order(a: &Quad, b: &Quad) -> Ordering {
    a.iter().rev().cmp(b.iter().rev())
}
/// One call of TurboSHAKE128 on a key, sixteen words and the last lane.
pub fn tree_hash(key: &Quad, data: &[u64; 16], last: u64) -> Quad {
    let mut s = [0; 25];
    s[..4].copy_from_slice(key);
    s[4..20].copy_from_slice(data);
    s[20] = last;
    keccak_p(&mut s, 12);
    s[..4].try_into().unwrap()
}
fn flat(q: &[Quad; 4]) -> [u64; 16] {
    std::array::from_fn(|i| q[i / 4][i % 4])
}
/// The last block of the hash that gives a key's nullifier for an epoch.
pub fn nullifier(key: &Quad, epoch: u64) -> Quad {
    compress(key, &[epoch, 0, 0, 0, 0, 0, 0, 0], 0, 32 | 10 << 32)
}
/// One step of a service's trail.
pub fn trail_step(key: &Quad, g: &Quad, epoch: u64) -> Quad {
    compress(key, &[g[0], g[1], g[2], g[3], epoch, 0, 0, 0], 0, 40 | 27 << 32)
}

/// The sorted tree of a closed epoch, with its record.
#[derive(Clone)]
pub struct EpochTree {
    pub epoch: u64,
    pub prev: Quad,
    /// The values between the two sentinels.
    entries: Vec<Quad>,
    /// Digests by level, leaves first; the last level has at most four.
    levels: Vec<Vec<Quad>>,
    /// The hash of the record.
    pub record: Quad,
}

/// What a line needs to show that a value is absent from one epoch.
#[derive(Clone, Debug)]
pub struct Read {
    pub epoch: u64,
    pub prev: Quad,
    /// Number of the leaf, and place of the lower neighbor in it.
    pub leaf: u64,
    pub at: usize,
    /// The leaf's four entries, then the four digests around the path at each level; the last four are in the record.
    pub quads: Vec<[Quad; 4]>,
}
impl Read {
    /// The last lane of the record's call.
    pub fn position(&self) -> u64 {
        self.epoch | self.epoch << 24 | POS_RECORD
    }
    pub fn record(&self) -> Quad {
        tree_hash(&self.prev, &flat(self.quads.last().unwrap()), self.position())
    }
}

impl EpochTree {
    /// Closes an epoch over its values. `pk` keys the tree, and `prev` is the previous record's hash, or 0.
    pub fn new(pk: &Quad, epoch: u64, mut values: Vec<Quad>, prev: Quad) -> EpochTree {
        assert!(epoch < 1 << 24);
        values.sort_by(order);
        let leaves = values.len() / 3 + 1;
        let entries = [vec![[0; 4]], values, vec![[!0; 4]]].concat();
        let mut t = EpochTree { epoch, prev, entries, levels: vec![], record: [0; 4] };
        t.levels.push((0..leaves).map(|a| tree_hash(pk, &flat(&t.leaf(a)), POS_LEAF)).collect());
        while t.levels.last().unwrap().len() > 4 {
            let h = t.levels.len() - 1;
            t.levels.push((0..t.levels[h].len().div_ceil(4)).map(|a| tree_hash(pk, &flat(&t.four(h, a)), POS_NODE)).collect());
        }
        assert!(t.levels.len() <= MAX_DEPTH);
        t.record = tree_hash(&prev, &flat(&t.four(t.levels.len() - 1, 0)), epoch | epoch << 24 | POS_RECORD);
        t
    }
    fn leaf(&self, a: usize) -> [Quad; 4] {
        std::array::from_fn(|j| self.entries[(3 * a + j).min(self.entries.len() - 1)])
    }
    fn four(&self, h: usize, a: usize) -> [Quad; 4] {
        std::array::from_fn(|j| self.levels[h].get(4 * a + j).copied().unwrap_or([0; 4]))
    }
    /// The read around g, or None if g is in the tree.
    pub fn read(&self, g: &Quad) -> Option<Read> {
        let p = self.entries.binary_search_by(|x| order(x, g)).err()? - 1;
        Some(self.read_at(p))
    }
    /// The read whose lower neighbor is entry p, counting the sentinel 0 as entry 0.
    pub fn read_at(&self, p: usize) -> Read {
        let a = p / 3;
        let mut quads = vec![self.leaf(a)];
        quads.extend((0..self.levels.len()).map(|h| self.four(h, a >> (2 * h + 2))));
        Read { epoch: self.epoch, prev: self.prev, leaf: a as u64, at: p % 3, quads }
    }
}
