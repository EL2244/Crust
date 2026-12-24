//! Parameters (Section 16), the chain identifier, tags (Section 18) and the tagged hash (Section 0).
use crate::blake3::{self, END, IV, ROOT, START};
use crate::checks::*;
use crate::word::*;

pub mod tag {
    macro_rules! tags { ($($id:ident = $n:literal),* $(,)?) => { $(pub const $id: u8 = $n;)* }; }
    tags! {
        AK = 1, NK = 2, PK = 3, OWN = 4, CM = 5, MK = 6, NF = 7, CK = 8, PAD = 9,
        SPEND = 10, OUTPUT = 11, FEE = 12, RK = 13, ACTS = 14, LINK = 15, CELL = 16, ANCHOR = 17, NODE = 18, SPAN = 19,
        MSG = 20, TXID = 21, CHUNK = 22, LANE = 23, VS = 24, V = 25, S = 26, ITEM = 27,
        RANGE = 30, KEY = 31, COIN = 32, VIEW = 33, RHO = 34, RCM = 36, CELLS = 37, MEMO = 38, MINT = 39,
        WITNESS = 54, STAMP = 57, HEAD = 58, PAIRS = 59, PROVING = 60, BLOCK = 61, STATE = 62, WTXID = 63,
        POLICY = 192, MEMBER = 193, KEYLEAF = 194, KW = 195, ACCT = 208, VR = 209, HV = 210,
    }
}

const GRADED: bool = cfg!(feature = "graded");
const PREFIX: u64 = u64::from_le_bytes(*b"pq-hash\0");

#[derive(Clone, Debug)]
pub struct Params {
    pub network: u64,
    pub pid: u64,
    pub lg_e: u32,
    pub d_i: usize,
    pub d_h: usize,
    pub max: u64,
    /// Margin of the two-word rule, and the lag of anchors.
    pub margin: u64,
    pub lag: u64,
    pub two_word: bool,
    pub branch: u64,
    /// Positions in a group.
    pub c: usize,
    pub max_n: u64,
    pub room: u64,
    /// The rule [one].
    pub one_anchor: bool,
    pub body_limit: usize,
    pub evidence_limit: usize,
    /// Signature checks in S, and depth of the key tree.
    pub r: usize,
    pub d: usize,
    /// S follows the spread rule.
    pub spread: bool,
    /// Ports, reads and depth of a read.
    pub m: usize,
    pub k: usize,
    pub depth: usize,
    /// Life of a LOCK in epochs; 0 if the slot for virtual actions is empty.
    pub lock_age: u64,
    /// Most groups in a stamp.
    pub cap: usize,
    /// Wallet: epochs between the tip's and e_max (0: no bound), folding of change.
    pub window: u64,
    pub fold: bool,
}

impl Params {
    /// The values of Section 16 (the configuration c4 of the Lean test).
    pub fn standard() -> Self {
        Params {
            network: 1, pid: 0, lg_e: 12, d_i: 25, d_h: 32, max: 2_100_000_000_000_000, margin: 512, lag: 512,
            two_word: false, branch: 1, c: 4, max_n: 4095, room: 1 << 16, one_anchor: true, body_limit: 1 << 21,
            evidence_limit: 1 << 21, r: 2, d: 4, spread: GRADED, m: 8, k: if GRADED { 16384 } else { 4096 }, depth: 13, lock_age: 0, cap: 49152, window: 2, fold: false,
        }
    }

    /// The bounds that an entry of the table of branches must meet.
    pub fn ok(&self) -> bool {
        let e = 1u128 << self.lg_e;
        let filed = if self.two_word { 3 * e - self.margin as u128 } else { e };
        (self.max_n as u128 + 2) * (self.max as u128) < 1 << 64
            && self.max_n < 1 << 16
            && self.max_n <= (self.c * self.cap) as u64
            && 0 < self.c
            && self.c <= self.m.min(60)
            && 2 * self.max_n < self.room
            && self.room as u128 <= 1 << self.d_i
            && 3u128 << (2 * (self.depth + 1)) > self.room as u128 * filed
            && 0 < self.lg_e
            && (self.margin as u128) < e
            && (self.lag as u128 + 1) < e
            && (!self.two_word || self.lag == 0)
            && self.lg_e as usize <= self.d_h
            && self.d_h <= self.lg_e as usize + 24
            && self.lg_e as usize + self.d_i <= 38
            && self.branch < 1 << 32
    }

    /// What no later branch may change.
    fn fixed(&self) -> [u64; 10] {
        [self.network, self.pid, self.lg_e as u64, self.margin, self.lag, self.d_i as u64, self.d_h as u64,
         self.two_word as u64, self.d as u64, self.max]
    }
}

/// The test of a table of branches: (first height, parameters), oldest first.
pub fn table_ok(rows: &[(u64, Params)]) -> bool {
    let follows = |x: &(u64, Params), y: &(u64, Params)| {
        x.1.fixed() == y.1.fixed() && x.0 < y.0 && x.1.branch != y.1.branch
            && x.1.k <= y.1.k && x.1.depth <= y.1.depth && x.1.m <= y.1.m && x.1.r <= y.1.r
    };
    rows.first().is_some_and(|r| r.0 == 0)
        && rows.iter().all(|r| r.1.ok())
        && rows.iter().enumerate().all(|(i, x)| rows[i + 1..].iter().all(|y| follows(x, y)))
}

/// Parameters with their hash functions and the switches for negative tests.
#[derive(Clone)]
pub struct Net {
    pub p: Params,
    pub chain_id: W,
    tag_cv: Vec<W>,
    off: [bool; 256],
}

impl Net {
    pub fn new(p: Params) -> Self {
        let chain_id = blake3::hash_words(&[
            [PREFIX, 2, 0, p.network], ZERO, [p.pid, p.lg_e as u64, p.d_i as u64, p.d_h as u64], num(p.max),
        ]);
        let tag_cv = (0..256).map(|t| blake3::compress(&IV, &[PREFIX, 0, t, p.network], &chain_id, 0, 64, START)).collect();
        Net { p, chain_id, tag_cv, off: [false; 256] }
    }

    pub fn standard() -> Self {
        Net::new(Params::standard())
    }

    /// The same ledger with these checks switched off.
    pub fn without(&self, off: &[Ck]) -> Self {
        let mut n = self.clone();
        for c in off {
            n.off[c.0 as usize] = true;
        }
        n
    }

    #[inline]
    pub fn off(&self, c: Ck) -> bool {
        self.off[c.0 as usize]
    }

    #[inline]
    pub fn need(&self, c: Ck, ok: bool) -> Verdict {
        if ok || self.off(c) { Ok(()) } else { Err(c) }
    }

    /// A hash input with the name c.
    #[inline]
    pub fn input(&self, c: Ck, x: W) -> W {
        if self.off(c) { ZERO } else { x }
    }

    #[inline]
    pub fn input_n(&self, c: Ck, x: u64) -> u64 {
        if self.off(c) { 0 } else { x }
    }

    /// Chaining value after the first block of H_t.
    pub fn tag_cv(&self, t: u8) -> W {
        self.tag_cv[t as usize]
    }

    /// H_t.
    #[inline]
    pub fn h(&self, t: u8, xs: &[W]) -> W {
        if xs.is_empty() || xs.len() > 30 {
            let head = [[PREFIX, 0, t as u64, self.p.network], self.chain_id];
            return blake3::hash_words(&[&head, xs].concat());
        }
        let (mut cv, mut rest) = (self.tag_cv[t as usize], xs);
        while rest.len() > 2 {
            cv = blake3::compress(&cv, &rest[0], &rest[1], 0, 64, 0);
            rest = &rest[2..];
        }
        blake3::compress(&cv, &rest[0], rest.get(1).unwrap_or(&ZERO), 0, 32 * rest.len() as u32, END | ROOT)
    }

    pub fn climb(&self, t: u8, x: W, path: &[(bool, W)]) -> W {
        path.iter().fold(x, |c, &(b, s)| self.h(t, &if b { [s, c] } else { [c, s] }))
    }

    pub fn epoch_len(&self) -> u64 {
        1 << self.p.lg_e
    }

    /// ep: the epoch of the anchor of a chain of n blocks.
    pub fn ep(&self, n: u64) -> u64 {
        n.saturating_sub(1 + self.p.lag) >> self.p.lg_e
    }

    /// Block n ends with the first anchor of an epoch.
    pub fn turn(&self, n: u64) -> bool {
        self.p.lag < n && (n - self.p.lag) % self.epoch_len() == 0
    }

    /// The last height at which a bundle of epoch e can be mined.
    pub fn exp(&self, e: u64) -> u64 {
        let end = ((e as u128 + 2) << self.p.lg_e) - 1 - if self.p.two_word { self.p.margin as u128 } else { 0 };
        end.min(u64::MAX as u128) as u64
    }

    /// x_0: the earliest birth epoch that needs no read under an anchor of epoch x.
    pub fn x0(&self, x: u64) -> u64 {
        if self.p.two_word { x.saturating_sub(1) } else { x }
    }

    /// lo_f.
    pub fn lo(&self, f: u64) -> u64 {
        if self.p.two_word { f - f % 2 } else { f }
    }

    pub fn groups(&self, n: u64) -> usize {
        (n as usize).div_ceil(self.p.c)
    }
}
