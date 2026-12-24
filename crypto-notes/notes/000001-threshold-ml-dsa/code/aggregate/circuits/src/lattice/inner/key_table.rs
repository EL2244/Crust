//! The key table (aggregate-inner-proof.md, section 3; two-layer-variants.md, section 1;
//! unregistered-keys.md, section 2): its parameters par, its columns, positions and rows, the indices and
//! steps of its tree and the tree's domains, and the grinding bits of the draws of the ring check and of R0.

use super::digest::shape;
use super::ring_check::HB;
use super::ring_check::HI;
use super::ring_check::KCOLS;
use super::ring_check::LO;
use super::ring_check::NP;
use crate::boolean::merkle::DIG;
use crate::lattice::fq::*;

pub use crate::outer::hash::dom::KEY_TABLE_NODE;
pub use crate::outer::hash::dom::KEY_TABLE_ROW;
/// log2 of the order of the subgroup whose cosets hold the positions.
pub const SUB_LOG: usize = 13;
/// The order of that subgroup.
pub const SUB: usize = 1 << SUB_LOG;
/// The bits that every round of the inner proof reaches (aggregate-inner-proof.md, section 11).
pub(crate) const BASE_TARGET: f64 = crate::outer::ledger::INNER_TARGET;

/// The draws that a nonce precedes (aggregate-inner-proof.md, sections 5 and 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Draw {
    /// wr, with tf.
    Wr,
    /// r.
    R,
    /// The challenge of a slot round.
    Slot,
    /// phi.
    Phi,
    /// The challenge of a round on the key table.
    Table,
    /// The draws of R0.
    R0,
    /// The draws of R0 at 2^12 keys, where a link row's integers pass 2^60 and the round needs one more bit.
    R0Wide,
}
impl Draw {
    /// R0's draw in the class of 2^n keys.
    pub const fn r0(n: usize) -> Self {
        if n > 10 { Self::R0Wide } else { Self::R0 }
    }
    /// The grinding bits before the draw.
    pub const fn bits(self) -> u32 {
        match self {
            Self::Wr => shape::WR_BITS,
            Self::R => 21,
            Self::Slot | Self::Table => 13,
            Self::Phi => 16,
            Self::R0 => 22,
            Self::R0Wide => 23,
        }
    }
}

/// par = (nu, NC, t, gk, cap, arity_log, level), in the order of the statement, and whether the table holds
/// keys.
#[derive(Clone, Debug, PartialEq)]
pub struct KeyTableParams {
    /// nu: the table has 2^nu offsets.
    pub log_keys: usize,
    /// NC, the cosets of positions.
    pub cosets: usize,
    /// t, the queries to the table.
    pub queries: usize,
    /// gk, the grinding bits before the queries.
    pub grind: u32,
    /// cap: the tree ends in 2^cap digests.
    pub cap_log: usize,
    /// log2 of the digests that a step of the tree hashes.
    pub(crate) arity_log: usize,
    /// The level, which the tree takes as its tag.
    pub level: u32,
    /// Whether this is the pair table of unregistered keys, with pair rows alone. It is no word of par: the
    /// tree's domains take KEYLESS_CODE instead.
    pub keyless: bool,
}
/// A key's rows in each half: the 37 of half 0, then its pair rows.
pub const ALL_ROWS: usize = NP + PAIR_ROWS;
pub use shape::PAIR_ROWS;
/// The coefficients of a key's pair rows.
pub const PAIR_VALUES: usize = 256 * PAIR_ROWS;
/// The columns (c, h) of a key's pair rows.
pub const PAIR_COLS: usize = PAIR_ROWS * HI;
/// The key columns of half 0.
pub(crate) const HALF_COLS: usize = KCOLS + PAIR_COLS;
/// The zero values that end half 0 of a row of the pair table. They fill the prover's last group of eight
/// columns and add no call to the row's hash.
pub(crate) const KEYLESS_PAD: usize = KCOLS % 8;
/// P = q q', the modulus of the digest's ring.
pub const BIG_P: u64 = Q as u64 * P2 as u64;
/// The residue below P that is xq modulo q and xp modulo q'.
pub const fn crt(xq: u32, xp: u32) -> u64 {
    const QINV: u32 = invm(Q % P2, P2);
    xq as u64 + Q as u64 * mulm(subm(xp, xq % P2, P2), QINV, P2) as u64
}
impl KeyTableParams {
    /// The same parameters for the pair table of unregistered keys, which holds no key.
    #[cfg(not(feature = "module"))]
    pub fn with_pairs_alone(self) -> Self {
        Self { keyless: true, ..self }
    }
    /// The values that the ring check reads after the slot rounds in half 0: A_0 to A_10, a_0 to a_5 and TR,
    /// or A_0 to A_10 alone in the pair table.
    pub fn vals(&self) -> usize {
        if self.keyless { super::ring_check::DIGITS } else { super::ring_check::VALUES }
    }
    /// The point of position (k, y) in half pi: gen^(k + brv13(y) (q_hf - 1) / 8192).
    pub fn point_in(&self, pi: usize, k: usize, y: usize) -> u32 {
        let m = PRIMES[pi];
        let step = (m as u64 - 1) >> SUB_LOG;
        powm(GENS[pi], k as u64 + step * ((y as u64).reverse_bits() >> (64 - SUB_LOG)), m)
    }
    /// The values of half pi in a row: all of half 0's columns, and those of half 1 before the columns that
    /// are zero there.
    pub fn half_cols(&self, pi: usize) -> usize {
        assert!(pi < 2);
        let first = if self.keyless { PAIR_COLS + KEYLESS_PAD } else { HALF_COLS };
        self.npow() + [first, PAIR_COLS][pi]
    }
    /// The words of a row that hold half pi.
    pub(crate) fn half_words(&self, pi: usize) -> core::ops::Range<usize> {
        let w = self.half_cols(0) / 2;
        if pi == 0 { 0..w } else { w..w + self.half_cols(1) / 2 }
    }
    /// log2 of NC.
    pub(crate) fn lnc(&self) -> usize {
        self.cosets.next_power_of_two().trailing_zeros() as usize
    }
    /// The height of the tree over its rows.
    pub fn depth(&self) -> usize {
        SUB_LOG + self.lnc()
    }
    /// The index of position (k, y)'s row: ((y >> rr) << (9 + rr)) | (k << rr) | (y mod 2^rr), with rr = 13 -
    /// cap.
    pub fn index(&self, k: usize, y: usize) -> usize {
        let rr = SUB_LOG - self.cap_log;
        ((y >> rr << self.lnc() | k) << rr) | (y & ((1 << rr) - 1))
    }
    /// The tree's steps from the rows up to the cap, as (height, log2 of the digests hashed): arity_log each,
    /// and fewer at the last.
    pub fn steps(&self) -> Vec<(usize, usize)> {
        let top = self.depth() - self.cap_log;
        (0..top).step_by(self.arity_log).map(|l| (l, self.arity_log.min(top - l))).collect()
    }
    /// The lowest height of the tree that the prover stores: HB rounded down to a step. An opening recomputes
    /// the 2^HB rows of the query's block and hashes them up to it.
    pub fn base(&self) -> usize {
        HB / self.arity_log * self.arity_log
    }
    /// Whether the code supports par: nu in {6, 8, 10, 12}, NC a power of two up to 512 with more positions
    /// than a column has coefficients, cap at most 13 - HB, t from 1 below 2^(cap + 1), a step of 2 to 16
    /// digests, a level below 2^16 and at most 30 grinding bits.
    pub fn valid(&self) -> bool {
        [6, 8, 10, 12].contains(&self.log_keys)
            && self.cosets.is_power_of_two()
            && self.cosets <= 512
            && self.cosets * SUB > LO << self.log_keys
            && self.cap_log <= SUB_LOG - HB
            && self.queries >= 1
            && self.queries < 2 << self.cap_log
            && (1..=4).contains(&self.arity_log)
            && self.level < 1 << 16
            && self.grind <= 30
    }
    /// par as the statement holds it.
    pub fn words(&self) -> [u64; 7] {
        [
            self.log_keys,
            self.cosets,
            self.queries,
            self.grind as usize,
            self.cap_log,
            self.arity_log,
            self.level as usize,
        ]
        .map(|x| x as u64)
    }
    /// The groups (o, count) of power columns x^(j 2^o), j = 1 to count.
    pub(crate) fn pow_groups(&self) -> [(usize, usize); 4] {
        let h = self.log_keys / 2;
        [(0, 7), (3, 7), (HB, (1 << h) - 1), (HB + h, (1 << (self.log_keys - h)) - 1)]
    }
    /// np, the count of power columns.
    pub fn npow(&self) -> usize {
        self.pow_groups().iter().map(|g| g.1).sum()
    }
    /// The exponent of power column pc, counted from the first power column.
    pub fn pow_exp(&self, pc: usize) -> u64 {
        let mut pc = pc;
        for (s, k) in self.pow_groups() {
            if pc < k {
                return ((pc + 1) as u64) << s;
            }
            pc -= k;
        }
        unreachable!()
    }
    /// The values of a row over both halves.
    pub fn cols(&self) -> usize {
        self.half_cols(0) + self.half_cols(1)
    }
    /// The groups of eight columns that the prover computes together.
    pub fn strips(&self) -> usize {
        self.cols().div_ceil(8)
    }
    /// The words of a row, two values a word.
    pub fn row_words(&self) -> usize {
        self.cols() / 2
    }
    /// The words of one opening: the row, then each step's siblings.
    pub fn open_words(&self) -> usize {
        self.row_words() + self.steps().iter().map(|s| ((1 << s.1) - 1) * DIG).sum::<usize>()
    }
}
/// The code in the domains of the pair table's tree.
pub(crate) const KEYLESS_CODE: u64 = 2;
/// The salt of the pair table's tree, cleared(salt0). It is a constant, since the table serves all lists
/// (unregistered-keys.md, section 2).
pub fn table_salt() -> crate::outer::hash::Salt {
    crate::outer::hash::cleared(aggregate_hash::any_salt(&aggregate_hash::One))
}
/// The tree's tag word: the domain of rows or of nodes in the high half, the level in the low half.
fn tag(p: &KeyTableParams, base: u64) -> u64 {
    crate::outer::hash::dom::registry(
        base,
        p.log_keys as u64,
        HB as u64,
        if p.keyless { KEYLESS_CODE } else { shape::TABLE_CODE },
    ) << 32
        | p.level as u64
}
/// The tag of the tree's rows.
pub fn row_tag(p: &KeyTableParams) -> u64 {
    tag(p, KEY_TABLE_ROW)
}
/// The tag of the tree's nodes.
pub fn node_tag(p: &KeyTableParams) -> u64 {
    tag(p, KEY_TABLE_NODE)
}
/// The value of column c in a row's words.
pub fn value_in_row(w: &[u64], c: usize) -> u32 {
    (w[c / 2] >> (32 * (c % 2))) as u32
}
