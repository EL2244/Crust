//! The classes of the whole forms at category 1. Their coins come from E_2, and each round errs with at most 2^-142.
//! This follows moraine-flat.md, section 7, with its nonces and its table of levels.
use super::Form;
use super::Pin;
use super::Rounding;
use super::Schedule;
use super::level;
use super::one;
use super::two;
use aggregate_verify::outer::shared as outer;
use alloc::vec::Vec;

/// The digest of a class and the aim of its levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A digest, with the levels chosen for proving time.
    WithDigest,
    /// No digest, with the levels chosen for proving time.
    NoDigest,
    /// A digest, with the levels chosen for size.
    WithDigestSmall,
    /// No digest, with the levels chosen for size.
    NoDigestSmall,
}
/// The nonce in each round of step 3 that has an F part (moraine-flat.md, section 7, step 4).
pub const GRIND_ROUNDS: u32 = 6;
/// The nonce before the first draw after read words in steps 7 to 10, where no other nonce is written.
pub const GRIND_EACH: u32 = 16;
/// The nonce before the point of link 1 on the words of mu (section 7, step 10).
pub const GRIND_MU: u32 = 18;
/// The nonce before `ro`, the point of the Boolean half's zerocheck.
pub const GRIND_ZEROCHECK: u32 = 19;
/// The nonce before `z`, the point of the Boolean half's univariate skip.
pub const GRIND_SKIP: u32 = 21;

impl Pin {
    /// The kind of this class, read from its digest and from the parity of its system byte.
    pub const fn kind(&self) -> Kind {
        match (self.digested(), self.byte % 2 == 1) {
            (true, false) => Kind::WithDigest,
            (true, true) => Kind::WithDigestSmall,
            (false, false) => Kind::NoDigest,
            (false, true) => Kind::NoDigestSmall,
        }
    }
    /// Tests the limits that the outer opening sets on this class, and the bounds on its rows and digits.
    const fn keeps_opening_limits(&self) -> bool {
        let s = &self.opening;
        let (mut size, mut l) = (self.log_rows(), 0);
        let mut ok = s.row_slot_bits < self.n
            && self.n - s.row_slot_bits <= 6
            && size + s.log_inv_rate <= 26
            && self.row_bits >= 4
            && self.row_bits + 4 >= self.n
            && self.row_bits < 1 << (self.grind_roots - 14)
            && self.digits().keeps_limits()
            && s.levels.len >= 1
            && s.levels.len <= 3
            && s.grinding.len == s.levels.len + 1;
        while ok && l < s.levels.len {
            let v = s.levels.items[l];
            ok = v.fold >= 1 && v.fold <= 8 && v.fold + 3 <= size && size - v.fold + v.log_inv_rate <= 27;
            size -= v.fold;
            l += 1
        }
        ok
    }
    /// The levels of the opening as `(k, rate, gq, t)`. Level 0 folds the slot bits that lie above the rows.
    pub fn shapes(&self) -> Vec<outer::Shape> {
        let s = &self.opening;
        let mut all = Vec::new();
        all.push([self.n - s.row_slot_bits, s.log_inv_rate, s.grinding.items[0] as usize, s.queries]);
        for l in 0..s.levels.len {
            let v = s.levels.items[l];
            all.push([v.fold, v.log_inv_rate, s.grinding.items[l + 1] as usize, v.queries])
        }
        all
    }
    /// The count of columns that hold the first `slots` slots; later columns are zero and not sent.
    pub const fn columns(&self, slots: usize) -> usize {
        slots.div_ceil(1 << self.opening.row_slot_bits)
    }
    /// A bound on the words of the opening: the rows and paths of all queries, and an allowance for rounds and lists.
    pub fn most_opening_words(&self) -> usize {
        let (mut size, mut words) = (self.n + self.form.log_words(), 1 << 12);
        let shapes = self.shapes();
        for l in 0..shapes.len() {
            let [fold, log_inv_rate, _, queries] = shapes[l];
            size -= fold;
            words += queries * ((2 << fold) + 4 * (size + log_inv_rate))
        }
        words + (2 << size)
    }
    /// The bits `NB` of the nonce block: the sum of the widths of all nonces of a proof.
    pub fn nonce_bits(&self) -> usize {
        let (n, r) = (self.n, self.row_bits);
        // This is w = hb + 6 of moraine-flat.md, section 5.
        let w = n + 10 - r;
        // Each term below counts rounds that take Nonce(16). In step 7, a layer of Dense(w + 4) on k coordinates has
        // k + 1 rounds. An odd w brings a first layer on r coordinates, and each later layer adds two.
        let (odd, layers) = (w % 2, (w + 4) / 2);
        let mut rounds = odd * (r + 1) + layers * (r + odd + layers);
        // Step 8: Bottom(w).
        rounds += w + 8 + 2 * (r + w + 4) + 2;
        // Step 9, with the second pass of EqR_2 when a digest is present.
        rounds += w + 5 + if self.digested() { w + 6 } else { 0 };
        // Step 10: the Boolean half.
        rounds += n + 8 + 5 + 1 + 19 + 20 + 1;
        // Step 3 takes Nonce(8) twice, with or without a digest.
        2 * outer::width(self.grind_first)
            + outer::width(self.grind_roots)
            + outer::width(GRIND_MU)
            + outer::width(GRIND_ZEROCHECK)
            + outer::width(GRIND_SKIP)
            + (n + 8) * outer::width(GRIND_ROUNDS)
            + rounds * outer::width(GRIND_EACH)
            + outer::opening_nonce_bits(&self.shapes(), n + self.form.log_words())
    }
}
/// The class of section 7's table for a digest, a count `n` of slot bits, and small or fast levels.
const fn class(digest: Rounding, n: usize, small: bool) -> Pin {
    let (log_inv_rate, queries, (levels, grinding)) = match (n, small) {
        (6, false) => (7, 35, one(level(4, 11, 22), [20, 85])),
        (6, true) => (10, 24, one(level(4, 12, 20), [470, 86])),
        (8, false) => (7, 35, two(level(4, 10, 25), level(3, 12, 21), [148, 145, 272])),
        (8, true) => (8, 30, two(level(4, 12, 20), level(4, 15, 16), [470, 86, 214])),
        (_, false) => (7, 34, two(level(5, 11, 22), level(4, 15, 16), [88, 85, 150])),
        (_, true) => (8, 30, two(level(4, 12, 20), level(5, 16, 15), [279, 86, 150])),
    };
    // Byte 235 takes r = 6 in place of 7. Half the link rows save bytes and double the verifier's work on bases,
    // which a digest doubles already.
    let fewer = small && n == 10 && matches!(digest, Rounding::Absent);
    Pin {
        // Bytes 198 to 234 of section 1; a small class takes the next, odd byte.
        byte: 192 + 16 * digest as u8 + n as u8 + small as u8,
        form: Form::Whole,
        digest,
        n,
        row_bits: n / 2 + 2 - fewer as usize,
        grind_first: 8,
        grind_roots: 18,
        opening: Schedule {
            // Level 0 folds 6 variables, so a column holds 2^(n - 6) slots.
            row_slot_bits: n - 6,
            column_word_bits: 0,
            word_blocks: 1,
            log_inv_rate,
            queries,
            levels,
            grinding,
        },
    }
}
/// The seven classes of one choice of levels: three rounded, one unrounded and three with no digest.
const fn classes(small: bool) -> [Pin; 7] {
    [
        class(Rounding::Rounded, 6, small),
        class(Rounding::Rounded, 8, small),
        class(Rounding::Rounded, 10, small),
        class(Rounding::Unrounded, 10, small),
        class(Rounding::Absent, 6, small),
        class(Rounding::Absent, 8, small),
        class(Rounding::Absent, 10, small),
    ]
}
/// The fourteen classes of the whole forms at category 1: the fast ones, then the small ones.
pub const PINS: [Pin; 14] = {
    let ([a, b, c, d, e, f, g], [h, i, j, k, l, m, n]) = (classes(false), classes(true));
    [a, b, c, d, e, f, g, h, i, j, k, l, m, n]
};
// Each class keeps the opening's limits and has at most 10 slot bits.
const _: () = {
    let mut i = 0;
    while i < PINS.len() {
        assert!(PINS[i].keeps_opening_limits() && PINS[i].n <= 10);
        i += 1
    }
};
