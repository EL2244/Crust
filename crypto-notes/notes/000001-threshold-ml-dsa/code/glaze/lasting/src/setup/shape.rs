//! What T, N and the form fix of a set-up: the layout on the engine, the roles, and the form of each round.
use super::transfers;
use crate::pairs::TAG;
use crate::params::{BASE, COLUMNS, Form, OPENED, TIE_BITS, TIE_LANES, WIDTH};
use crate::{trees, zq};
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
/// The rounds in which holder and grower commit as provers.
pub const PROVES: [usize; 2] = [15, 18];
/// Toss A. Claims, toss B, the tie and the last echo follow.
pub const TOSS: usize = 19;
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
pub const HASHED: usize = 64 + TAG;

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
        // The last number sizes the room for the values of the program.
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

    /// Places of the leaves' streams: the lasting rows, the row of Y, M_0 and M.
    pub fn places(&self) -> usize {
        self.form.rows() + 3
    }

    /// Bytes of the messages of all trees toward one verifier.
    pub fn trees(&self) -> usize {
        COLUMNS * trees::message_bytes(self.form.digit())
    }

    /// Bytes of the turn of transfers in a round.
    pub fn turn(&self, round: usize, grower: bool) -> usize {
        if DEAL <= round && round < PROVES[1] {
            transfers::bytes(round - DEAL, grower, self.transfers())
        } else {
            0
        }
    }

    /// Bytes on the link from a to b in a round, with the tag. An empty message is not sent.
    pub fn linked(&self, round: usize, a: usize, b: usize) -> usize {
        let grower = self.grows(a, b);
        let mut inner = self.turn(round, grower);
        if round == PROVES[grower as usize] {
            inner += self.trees() + zq::bytes(COLUMNS * self.places());
        }
        if inner > 0 { inner + TAG } else { 0 }
    }

    /// b_W.
    pub fn bound(&self) -> i128 {
        let (n, root) = (self.parties as i128, ((self.parties as u64) << 32).isqrt() as i128 + 1);
        let length = (self.form.keyed() as u64 - 1).isqrt() as i128 + 1;
        ((SEVEN_WIDTHS * root) >> 16) + n * (P as i128 + 1) / 2 + ((14 * length) << (TIE_BITS - 1))
    }

    /// The fields of a round on the channel. Rounds 11 to 18 have none, and leave the digest as it is.
    pub fn fields<E: Engine>(&self, round: usize, layout: &Layout) -> Vec<Field> {
        let n = self.parties;
        let hashes = Field::new(Route::Handed, &[Vector::bytes(HASHED)]);
        match round {
            0 => nonces(Side::Signers),
            1 => around::<E>(vec![commitments(3)], Step::Upload, layout, n, Vec::new()),
            2 => around::<E>(vec![toss(1)], Step::JointKey, layout, n, Vec::new()),
            3 => E::fields(Step::Multiply, layout, n),
            4 => vec![Field::values(self.form.dealt() + 3 * (self.masks() - 1))],
            5..LIFT => final_check::<E>(round - 5, layout, n),
            LIFT => vec![Field::values(self.form.dealt()), commitments(2)],
            DEAL..TOSS => Vec::new(),
            TOSS => vec![toss(4)],
            20 => {
                vec![listed(WIDTH), Field::new(Route::Summed, &[Vector::integers(3 * TIE_LANES, 44)]), hashes]
            }
            21 => vec![toss(5)],
            22 => vec![check_commit(Echo::KeyCommit), listed(OPENED), hashes],
            _ => vec![check_open(Echo::KeyOpen)],
        }
    }
}

fn listed(residues: usize) -> Field {
    Field::new(Route::Listed, &[Vector::bytes(zq::bytes(residues))])
}
