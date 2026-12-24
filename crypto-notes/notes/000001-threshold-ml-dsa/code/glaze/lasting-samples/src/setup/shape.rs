//! What T, N and the form fix of a set-up: the layout on the engine, the roles, and the form of each round.
use super::transfers;
use crate::pairs::TAG;
use crate::params::{BASE, COLUMNS, DIFFERENCE_BITS, Form, OWN_LANES, TIE_BITS, TIE_LANES, TOSSED};
use crate::zq::{self, Zq};
use crate::{samples, trees, wide};
use moulin_core::field::P;
use moulin_mpc::engine::{Engine, Step};
use moulin_mpc::labels::Echo;
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::mac::Stacks;
use moulin_mpc::parties::Side;
use moulin_mpc::rounds::{around, check_commit, check_open, commitments, final_check, nonces, toss};
use moulin_mpc::wire::{Field, Route, Vector};

/// The round of hand over and lift.
pub const LIFT: usize = 10;
/// The deal, with the first turn of transfers.
pub const DEAL: usize = 11;
/// The round that lists the samples.
pub const LISTS: usize = 12;
/// The rounds in which holder and grower commit as provers.
pub const PROVES: [usize; 2] = [15, 18];
/// Toss A.
pub const TOSS: usize = 19;
/// The claims.
pub const CLAIMS: usize = 20;
/// Toss B.
pub const TOSS_B: usize = 21;
/// The tie.
pub const TIED: usize = 22;
/// The last round.
pub const LAST: usize = 23;
/// Coordinates of D, and slots of a pair.
pub const WIDE: usize = 5;
const PER_PAIR: usize = BASE / 4;
/// The first ciphertext after the three keys and the masks of the MAC row.
const SQUARED: usize = 4;
/// Seven widths of Chain(18), rounded up.
pub const SEVEN_WIDTHS: i128 = 13_254_327_155_855_343;
/// Bytes of a hash of sums with its tag.
pub const TAGGED: usize = 64 + TAG;

/// Bytes of the listed values of step 8: four residues modulo Q2, and two modulo Q.
pub const OPENED: usize = OWN_LANES * wide::BYTES + zq::bytes(TOSSED);

/// T, N and the form.
#[derive(Clone)]
pub struct Shape {
    /// The form.
    pub form: Form,
    /// T.
    pub threshold: usize,
    /// N.
    pub parties: usize,
}

impl Shape {
    /// Coefficients of tr.
    pub fn triangle(&self) -> usize {
        self.form.dealt() - self.form.keyed()
    }

    /// Masks of the MAC row: one for each coefficient of sk, and then the bare ones.
    pub fn masks(&self) -> usize {
        self.form.keyed() + TIE_LANES
    }

    fn first_group(&self) -> usize {
        SQUARED + (2 * self.form.keyed() + self.triangle()).div_ceil(SLOTS)
    }

    /// The layout: the stack of the MAC row, the squared ciphertexts, and groups of nine.
    pub fn layout(&self) -> Layout {
        let (first, mut pairs) = (self.first_group(), Stacks::new(&[1]).pairs());
        let groups = (self.parties * (self.parties - 1) / 2 * PER_PAIR).div_ceil(SLOTS);
        for c in SQUARED..first {
            pairs.push([c, c]);
        }
        for x in 0..20 * groups {
            let at = first + 9 * (x / 20);
            pairs.push([at + x % 20 / WIDE, at + 4 + x % WIDE]);
        }
        // The last number gives the program room for its values, at 16,000 or more for each unit.
        Layout::new(first + 9 * groups, &pairs, &[(3, 0..2 * self.form.keyed())], 3, self.triangle() / 16_000)
    }

    /// The place of source i. The square masks follow the sources.
    pub fn source(&self, i: usize) -> usize {
        SQUARED * SLOTS + i
    }

    /// The place, on ciphertext c of its group, of slot s of the pair of j and h.
    pub fn grouped(&self, j: usize, h: usize, s: usize, c: usize) -> usize {
        let (low, high) = if j < h { (j, h) } else { (h, j) };
        let at = (low * (2 * self.parties - low - 1) / 2 + high - low - 1) * PER_PAIR + s;
        SLOTS * (self.first_group() + 9 * (at / SLOTS) + c) + at % SLOTS
    }

    /// Whether a is the grower toward b.
    pub fn grows(&self, a: usize, b: usize) -> bool {
        transfers::grows(a, b)
    }

    /// Values that step 1 hands to h for its pair with j: D at a grower, a and then z at a holder.
    pub fn handed_for(&self, h: usize, j: usize) -> usize {
        if self.grows(h, j) { WIDE * PER_PAIR } else { (1 + WIDE) * BASE }
    }

    /// Values that step 1 hands to h.
    pub fn handed(&self, h: usize) -> usize {
        let mut count = 0;
        for j in 0..self.parties {
            if j != h {
                count += self.handed_for(h, j);
            }
        }
        count
    }

    /// Whether party j is d or one of the T - 1 parties after d. So j deals value d, and dealer d has a point at j.
    pub fn near(&self, d: usize, j: usize) -> bool {
        (j + self.parties - d % self.parties) % self.parties < self.threshold
    }

    /// The numbers of the values that d deals, rising.
    pub fn dealt_by(&self, d: usize) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.form.dealt() / self.parties * self.threshold + self.threshold);
        for x in 0..self.form.dealt() {
            if self.near(x, d) {
                out.push(x as u32);
            }
        }
        out
    }

    /// Sums of step 3 for each receiver.
    pub fn sums(&self) -> usize {
        if self.parties > self.threshold { self.form.dealt() } else { 0 }
    }

    /// Transfers for trees in each direction.
    pub fn transfers(&self) -> usize {
        COLUMNS * self.form.digit()
    }

    /// Places with a sample: the share of sk, Y, M and two masks.
    pub fn places(&self) -> usize {
        self.form.keyed() + TIE_LANES + 1 + TOSSED
    }

    /// Bytes of the messages of the deep trees and of the others toward one verifier.
    pub fn trees(&self) -> [usize; 2] {
        let depths = self.form.depths();
        [COLUMNS * trees::message_bytes(depths[0]), COLUMNS * trees::message_bytes(depths[1])]
    }

    /// Bytes of the differences of one tree on the own secret.
    pub fn differences(&self) -> usize {
        self.form.long() * DIFFERENCE_BITS as usize / 8
    }

    /// Bytes of step 6 before the counters: trees, and the differences of each on the own secret and the mask values.
    pub fn keys(&self) -> usize {
        self.trees()[0] + self.trees()[1] + 2 * COLUMNS * (self.differences() + OWN_LANES * wide::BYTES)
    }

    /// Whether a proves to b in this round. The message then follows the length of its counters.
    pub fn proves(&self, round: usize, a: usize, b: usize) -> bool {
        round == PROVES[self.grows(a, b) as usize]
    }

    /// Bytes of the turn of transfers in a round.
    pub fn turn(&self, round: usize, grower: bool) -> usize {
        if DEAL <= round && round < PROVES[1] {
            transfers::bytes(round - DEAL, grower, self.transfers())
        } else {
            0
        }
    }

    /// Bytes on the link from a to b in a round, with the tag and without counters. An empty message is not sent.
    pub fn linked(&self, round: usize, a: usize, b: usize) -> usize {
        let inner =
            self.turn(round, self.grows(a, b)) + if self.proves(round, a, b) { self.keys() } else { 0 };
        if inner > 0 { inner + TAG } else { 0 }
    }

    /// Where the message from a to b that begins at this byte has its sealed part, if the bytes hold it.
    pub fn span(&self, round: usize, a: usize, b: usize, bytes: &[u8], at: usize) -> Option<(usize, usize)> {
        let (mut from, mut size) = (at, self.linked(round, a, b));
        if self.proves(round, a, b) {
            if bytes.len() < at + 2 {
                return None;
            }
            (from, size) = (at + 2, size + u16::from_le_bytes([bytes[at], bytes[at + 1]]) as usize);
        }
        if from + size <= bytes.len() { Some((from, from + size)) } else { None }
    }

    /// Whether the round has a part on the channel.
    pub fn common(&self, round: usize) -> bool {
        round < DEAL || round == LISTS || TOSS <= round
    }

    /// b_W.
    pub fn bound(&self) -> i128 {
        let (n, root) = (self.parties as i128, ((self.parties as u64) << 32).isqrt() as i128 + 1);
        let length = (self.form.keyed() as u64 - 1).isqrt() as i128 + 1;
        ((SEVEN_WIDTHS * root) >> 16) + n * (P as i128 + 1) / 2 + ((14 * length) << (TIE_BITS - 1))
    }

    /// The fields of a round on the channel. Rounds 11 and 13 to 18 have none, and leave the digest as it is.
    pub fn fields<E: Engine>(&self, round: usize, layout: &Layout) -> Vec<Field> {
        let n = self.parties;
        let hashes = Field::new(Route::Handed, &[Vector::bytes(TAGGED)]);
        match round {
            0 => nonces(Side::Signers),
            1 => around::<E>(vec![commitments(3)], Step::Upload, layout, n, Vec::new()),
            2 => around::<E>(vec![toss(1)], Step::JointKey, layout, n, Vec::new()),
            3 => E::fields(Step::Multiply, layout, n),
            4 => vec![Field::values(self.form.dealt() + 3 * (self.masks() - 1))],
            5..LIFT => final_check::<E>(round - 5, layout, n),
            LIFT => vec![Field::values(self.form.dealt()), commitments(2)],
            LISTS => vec![listed(samples::bytes::<Zq>(self.places()))],
            DEAL..TOSS => Vec::new(),
            TOSS => vec![toss(4)],
            CLAIMS => {
                vec![
                    listed(OPENED),
                    Field::new(Route::Summed, &[Vector::integers(3 * TIE_LANES, 44)]),
                    hashes,
                ]
            }
            TOSS_B => vec![toss(5)],
            TIED => vec![check_commit(Echo::KeyCommit), listed(zq::bytes(1)), hashes],
            _ => vec![check_open(Echo::KeyOpen)],
        }
    }
}

fn listed(bytes: usize) -> Field {
    Field::new(Route::Listed, &[Vector::bytes(bytes)])
}
