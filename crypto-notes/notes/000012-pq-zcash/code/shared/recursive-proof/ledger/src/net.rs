//! The network's parameters and its tagged hash (sections 0, 16 and 18 of the specification's Appendix A).

use crate::prim::{compress, IV};
use crate::{num, W, Z};

/// Domain tags, with Lean's names.
pub mod tag {
    pub const OW: u64 = 1;
    pub const NK: u64 = 2;
    pub const PK: u64 = 3;
    pub const K: u64 = 4;
    pub const CM: u64 = 5;
    pub const MK: u64 = 6;
    pub const NF: u64 = 7;
    pub const CK: u64 = 8;
    pub const PAD: u64 = 9;
    pub const SPEND: u64 = 10;
    pub const OUTPUT: u64 = 11;
    pub const FEE: u64 = 12;
    pub const RK: u64 = 13;
    pub const ACTS: u64 = 14;
    pub const LINK: u64 = 15;
    pub const CELL: u64 = 16;
    pub const ANCHOR: u64 = 17;
    pub const NODE: u64 = 18;
    pub const SPAN: u64 = 19;
    pub const MSG: u64 = 20;
    pub const TXID: u64 = 21;
    pub const CHUNK: u64 = 22;
    pub const LANE: u64 = 23;
    pub const DV: u64 = 25;
    pub const DS: u64 = 26;
    pub const ITEM: u64 = 27;
    pub const RANGE: u64 = 30;
    pub const KEY: u64 = 31;
    pub const COIN: u64 = 32;
    pub const RHO: u64 = 34;
    pub const RCM: u64 = 36;
    pub const CELLS: u64 = 37;
    pub const MEMO: u64 = 38;
    pub const MINT: u64 = 39;
    pub const STAMP: u64 = 57;
    pub const HEAD: u64 = 58;
    pub const PAIRS: u64 = 59;
    pub const PROVING: u64 = 60;
    pub const BLOCK: u64 = 61;
    pub const WTXID: u64 = 63;
    pub const POLICY: u64 = 192;
    pub const MEMBER: u64 = 193;
    pub const KEYLEAF: u64 = 194;
    pub const TOKEN: u64 = 201;
    pub const ACCT: u64 = 208;
    pub const VR: u64 = 209;
    pub const HV: u64 = 210;
    pub const INPUTS: u64 = 212;
    pub const CACHE: u64 = 1025;
    pub const PAGE: u64 = 1026;
    pub const UN: u64 = 1027;
    pub const SG: u64 = 1028;
    pub const OK: u64 = 1030;
    pub const SN: u64 = 1031;
    pub const TRAP: u64 = 1032;
    pub const ROW: u64 = 1033;
    pub const LS: u64 = 1034;
    pub const HIST_PORTS: u64 = 1040;
    pub const VAL_PORTS: u64 = 1041;
    pub const SERVICE_PORTS: u64 = 1042;
    pub const TRAIL: u64 = 1043;
    pub const LIST: u64 = 1045;
    pub const IMPLIES: u64 = 1046;
}

pub const MAX: u64 = 2_100_000_000_000_000;
/// Actions in a group, ports of a history proof, depth of an account's tree of keys.
pub const C: usize = 4;
pub const PORTS: usize = 8;
pub const SEAT_BITS: usize = 4;
/// The largest threshold and number of seats.
pub const T_MAX: u64 = 16;
/// Stamps in a block, groups in a stamp, and the bytes of evidence and of the rest of a block.
pub const MAX_STAMPS: usize = 32;
pub const MAX_GROUPS: usize = 4095;
pub const MAX_BYTES: usize = 1 << 21;
const PREFIX: u64 = 0x00687361682d7170;

/// The sizes of the relations, as in Lean's `Shp`.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    /// steps of mv, groups of rl, lifts of hs and hv, steps of a lane of bd
    pub mv: usize,
    pub rl: usize,
    pub hs: usize,
    pub hv: usize,
    pub bd: usize,
    /// children of wr and wc, and the picks of wc for each child, with their depth
    pub wr: usize,
    pub wc: usize,
    pub picks: usize,
    pub depth: usize,
}

/// Another signature scheme: the key word of a seed, and the signature of a message under that seed.
/// A check's variables are then the key word, the message and the signature.
#[derive(Clone, Copy)]
pub struct Other {
    pub key: fn(&W) -> W,
    pub sign: fn(&W, &W) -> Vec<u64>,
}

/// The parameters, as `testCfg` in Lean, the chain id, and the chaining value after each tag's block.
pub struct Net {
    pub net: u64,
    pub lg_e: usize,
    pub lag: u64,
    pub d_i: usize,
    pub d_h: usize,
    pub room: usize,
    pub max_n: u64,
    pub branch: u64,
    pub chid: W,
    /// A standard signer in place of the hash signer.
    pub stock: Option<Box<dyn crate::keys::Stock>>,
    pub sizes: Sizes,
    /// Or a signer whose key takes the hash signer's place in the seat.
    pub other: Option<Other>,
    /// Serve, Join and Derive in the places of hv, up and bd.
    pub join: bool,
    cv: Vec<W>,
}

fn chunk(t: u64, end: u32, mut first: u32, mut k: W, mut xs: &[W]) -> W {
    while xs.len() > 2 {
        k = compress(&k, &xs[0], &xs[1], t, 64, first);
        (first, xs) = (0, &xs[2..]);
    }
    compress(&k, xs.first().unwrap_or(&Z), xs.get(1).unwrap_or(&Z), t, 32 * xs.len() as u32, end + first)
}
fn subtree(t: u64, root: u32, xs: &[W]) -> W {
    if xs.len() <= 32 {
        return chunk(t, 2 + root, 1, IV, xs);
    }
    let chunks = (xs.len().div_ceil(32) - 1).ilog2();
    let (l, r) = xs.split_at(32 << chunks);
    compress(&IV, &subtree(t, 0, l), &subtree(t + (1 << chunks), 0, r), 0, 64, 4 + root)
}
/// BLAKE3 of a string of words.
pub fn blake3(xs: &[W]) -> W {
    subtree(0, 8, xs)
}

impl Net {
    /// The test network at the specified parameters, with the sizes of the 81 kB variant.
    pub fn test() -> Net {
        let (net, lg_e, d_i, d_h) = (1, 12, 25, 32);
        let chid = blake3(&[[PREFIX, 2, 0, net], Z, [0, lg_e as u64, d_i as u64, d_h as u64], num(MAX)]);
        let cv = (0..1100).map(|t| compress(&IV, &[PREFIX, 0, t, net], &chid, 0, 64, 1)).collect();
        let sizes = Sizes { mv: 896, rl: 16, hs: 65, hv: 98, bd: 116, wr: 64, wc: 8, picks: 128, depth: 17 };
        Net { sizes, net, lg_e, lag: 511, d_i, d_h, room: 65536, max_n: 4095, branch: 1, chid, stock: None, other: None, join: false, cv }
    }
    /// The chaining value after the block of tag t.
    pub fn cv(&self, t: u64) -> W {
        self.cv[t as usize]
    }
    /// H_t.
    pub fn h(&self, t: u64, xs: &[W]) -> W {
        if !xs.is_empty() && xs.len() <= 30 {
            chunk(0, 10, 0, self.cv[t as usize], xs)
        } else {
            blake3(&[&[[PREFIX, 0, t, self.net], self.chid], xs].concat())
        }
    }
    #[inline]
    pub fn h2(&self, t: u64, a: &W, b: &W) -> W {
        compress(&self.cv[t as usize], a, b, 0, 64, 10)
    }
    /// The key of a note's nullifiers: H_nf stopped after the block (mk, 0).
    pub fn ka(&self, mk: &W) -> W {
        compress(&self.cv(tag::NF), mk, &Z, 0, 64, 0)
    }
    /// The nullifier under ka for epoch e: the last block of H_nf.
    pub fn fin(&self, ka: &W, e: u64) -> W {
        inner::tree::nullifier(ka, e)
    }
    /// One step of a service's trail: the keyed hash of a word and an epoch.
    pub fn trail_step(&self, key: &W, g: &W, e: u64) -> W {
        inner::tree::trail_step(key, g, e)
    }
    pub fn trail_start(&self) -> W {
        self.h(tag::TRAIL, &[Z])
    }
    pub fn epoch_len(&self) -> u64 {
        1 << self.lg_e
    }
    /// The epoch of the anchor of a chain of n blocks.
    pub fn ep(&self, n: u64) -> u64 {
        n.saturating_sub(1 + self.lag) >> self.lg_e
    }
    /// Block n ends with the first anchor of an epoch.
    pub fn turn(&self, n: u64) -> bool {
        self.lag < n && (n - self.lag) % self.epoch_len() == 0
    }
    /// The last height at which a bundle of epoch e can be mined.
    pub fn expiry(&self, e: u64) -> u64 {
        ((e + 2) << self.lg_e) - 1
    }
    /// Steps in the path of a lift.
    pub fn span_depth(&self) -> usize {
        self.lg_e + 2
    }
    pub fn climb(&self, t: u64, x: W, path: &[(bool, W)]) -> W {
        path.iter().fold(x, |c, (b, s)| if *b { self.h2(t, s, &c) } else { self.h2(t, &c, s) })
    }
    /// The root of depth d on the first 2^d members; an empty subtree is 0.
    pub fn root(&self, t: u64, d: usize, xs: &[W]) -> W {
        if xs.is_empty() {
            return Z;
        }
        let mut level = xs[..xs.len().min(1usize.checked_shl(d as u32).unwrap_or(usize::MAX))].to_vec();
        for _ in 0..d {
            level = level.chunks(2).map(|p| self.h2(t, &p[0], p.get(1).unwrap_or(&Z))).collect();
        }
        level[0]
    }
    pub fn path(&self, t: u64, d: usize, xs: &[W], mut i: usize) -> Vec<(bool, W)> {
        let mut level = xs.to_vec();
        let mut path = vec![];
        for _ in 0..d {
            path.push((i & 1 == 1, *level.get(i ^ 1).unwrap_or(&Z)));
            level = level.chunks(2).map(|p| self.h2(t, &p[0], p.get(1).unwrap_or(&Z))).collect();
            i /= 2;
        }
        path
    }
    /// The root at the least depth.
    pub fn tree(&self, t: u64, xs: &[W]) -> W {
        self.root(t, xs.len().next_power_of_two().ilog2() as usize, xs)
    }
    pub fn item(&self, y: &W, anchor: &W) -> W {
        self.h2(tag::ITEM, y, anchor)
    }
}

/// An append-only list with its Merkle tree. Full subtrees are kept, so roots and paths are available for every prefix.
pub struct Log {
    tag: u64,
    levels: Vec<Vec<W>>,
}
impl Log {
    pub fn new(tag: u64) -> Log {
        Log { tag, levels: vec![vec![]] }
    }
    pub fn len(&self) -> usize {
        self.levels[0].len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn push(&mut self, net: &Net, mut x: W) {
        for l in 0.. {
            if l == self.levels.len() {
                self.levels.push(vec![]);
            }
            let v = &mut self.levels[l];
            v.push(x);
            if v.len() % 2 == 1 {
                return;
            }
            x = net.h2(self.tag, &v[v.len() - 2], &x);
        }
    }
    /// Node i of level l in the tree on the first n members.
    fn node(&self, net: &Net, n: usize, l: usize, i: usize) -> W {
        if i << l >= n {
            Z
        } else if (i + 1) << l <= n {
            self.levels[l][i]
        } else {
            net.h2(self.tag, &self.node(net, n, l - 1, 2 * i), &self.node(net, n, l - 1, 2 * i + 1))
        }
    }
    pub fn root(&self, net: &Net, n: usize, d: usize) -> W {
        self.node(net, n, d, 0)
    }
    pub fn path(&self, net: &Net, n: usize, d: usize, i: usize) -> Vec<(bool, W)> {
        (0..d).map(|l| (i >> l & 1 == 1, self.node(net, n, l, (i >> l) ^ 1))).collect()
    }
}
