//! The classes of the registered form: their parameters, the sizes derived from them and the choice of class.
//! The parameter sets follow moraine-flat-registered.md, section 4, and the choice of `n` and of rounding
//! follows moraine-flat.md, section 1. Feature gf192 builds category 1, and gf256 category 3.
use super::Form;
use super::Layout;
use super::Pin;
use super::Rounding;
use super::limits::Limits;
use crate::e::E;
use crate::fp;
use crate::registered::DEPTH;
use crate::registered::LEAF_WORDS;
use crate::registered::LISTED_ENTRY_WORDS;
use crate::registered::LOG_ENTRY_WORDS;
use crate::registered::LOG_PLACES;
use crate::transcript::DIGEST;
use crate::tree::most_siblings;

// The table of classes at category 1 with gf192, else at category 3.
#[cfg(feature = "gf192")]
mod level1;
#[cfg(feature = "gf192")]
pub use level1::*;
#[cfg(not(feature = "gf192"))]
mod level3;
#[cfg(not(feature = "gf192"))]
use level3::*;

/// The limits that each class of the registered form keeps.
/// No bound on the link's entries applies, and the bound on `e` in `keeps_limits` takes its place.
const REGISTERED_LIMITS: Limits = Limits { log_coded_rows: 26, log_positions: 29, link_entries: false };

/// A class of the registered form.
#[derive(Clone, Copy, Debug)]
pub struct RegisteredPin {
    /// The system byte, C1 with the whole form's slots, and the steps that the forms share. Its levels and grinding
    /// serve the opening of C1 and C2 together, so `base.most_opening_words` and the flat opening do not apply.
    pub base: Pin,
    /// The queries to tree 0 in step 7, `tq`.
    pub queries: usize,
    /// The bits that step 7 grinds before the queries to tree 0, `gr`.
    pub grind_queries: u32,
    /// The shape of C2 in the opening.
    pub folds: Folds,
    /// The bits of a row of step 9 over F', `top`. The bits from 64 on travel in one integer.
    pub top: usize,
}
/// The shape of C2: columns of `2^log_rows` words.
#[derive(Clone, Copy, Debug)]
pub struct Folds {
    /// The row variables of C2, `m1`.
    pub log_rows: usize,
    /// The base-2 logarithm of the inverse rate of C2's code.
    pub log_inv_rate: usize,
    /// The queries to tree 2.
    pub queries: usize,
}
impl RegisteredPin {
    /// The base-2 logarithm of C2's count of entries, `n + 6`.
    pub const fn log_entries(&self) -> usize {
        self.base.n + LOG_PLACES
    }
    /// The bits of an entry's number that the link's leaves take, `e`. The rows of step 9 take the others.
    pub const fn entry_low_bits(&self) -> usize {
        self.log_entries() - self.base.row_bits
    }
    /// The layout of C2, in which entries take the place of slots and all columns are listed.
    pub const fn fold_layout(&self) -> Layout {
        Layout {
            slot_bits: self.log_entries(),
            word_bits: LOG_ENTRY_WORDS,
            row_slot_bits: self.folds.log_rows,
            column_word_bits: LOG_ENTRY_WORDS,
            word_blocks: LISTED_ENTRY_WORDS,
        }
    }
    /// The words of a row of tree 2.
    pub const fn fold_row_words(&self) -> usize {
        LISTED_ENTRY_WORDS << (self.log_entries() - self.folds.log_rows)
    }
    /// The variables at the first boundary: C1's row variables `m0`, and the one that parts C1 from C2.
    pub const fn log_joined(&self) -> usize {
        self.base.log_rows() + 1
    }
    /// The elements that a row of level 0 lists. The others are zero.
    pub const fn first_level_elements(&self) -> usize {
        let fold = self.base.opening.levels.items[0].fold;
        (1 << (fold - 1)) + (1 << (self.folds.log_rows + fold - self.log_joined()))
    }
    /// Whether this class keeps its limits, so that the loops and indices of a check stay in range.
    const fn keeps_limits(&self) -> bool {
        let (base, s, f) = (&self.base, &self.base.opening, &self.folds);
        let shaped = matches!(base.form, Form::Whole)
            && s.column_word_bits == 0
            && s.levels.len >= 1
            && base.keeps_limits_with(1, REGISTERED_LIMITS)
            && self.entry_low_bits() >= 5
            && self.entry_low_bits() <= 13
            && self.top >= least_top(self.entry_low_bits())
            && ((fp::DEGREE << base.row_bits) * (self.top - 64)).is_multiple_of(64)
            && base.grind_roots as usize == self.top - ROOTS_BELOW_TOP
            // The next limit and C1's width of at most 128 words imply this one. It stays as an explicit limit.
            && f.log_rows <= base.log_rows()
            && f.log_rows <= self.log_entries()
            && f.log_rows + s.levels.items[0].fold >= self.log_joined();
        // The limits above give a first fold of at least 1, and C2 has at least the rows of level 0.
        shaped
            && f.log_inv_rate >= 1
            && f.log_rows + f.log_inv_rate <= 32
            && f.queries >= 1
            && f.queries <= 1 << (f.log_rows + f.log_inv_rate - 1)
            && self.queries >= 1
            && self.queries <= 1 << 10
            && self.grind_queries < 64
            && self.most_rounds() <= 1 << 10
            && base.positions(1) + (2 << DEPTH) + (2 << (f.log_rows + f.log_inv_rate))
                <= 1 << REGISTERED_LIMITS.log_positions
    }
    /// An allowance for the rounds of a check: the whole form's, one more word bit in the link, steps 4 to 8, and C2's
    /// part of the opening. It counts the link as the flat forms' link and leaves out the tree of powers, whose
    /// rounds the slack of the other terms covers.
    const fn most_rounds(&self) -> usize {
        let n = self.base.n;
        let link = 2 * (n + 16) + 16;
        self.base.most_rounds() + link + n + 18 + 2 * (n + 9) + 12
    }
    /// The most words that the queries to tree 0, the rounds on C2 and the opening of trees 1 and 2 and the levels
    /// can take, for the bound on an object's length.
    pub const fn most_opening_words(&self) -> usize {
        let (f, entries) = (&self.folds, self.log_entries());
        let registered = self.queries * LEAF_WORDS + DIGEST * most_siblings(DEPTH, self.queries);
        let rounds = E::WORDS * (65 + 2 * (2 * (entries + LOG_ENTRY_WORDS) + 6));
        let rows = f.queries * self.fold_row_words();
        let paths = DIGEST * (1 + most_siblings(f.log_rows + f.log_inv_rate, f.queries));
        registered + rounds + rows + paths + self.base.most_opening_words_with(1)
    }
}
/// The class of the registered form for a list of `keys` keys and `s` signers. The count of keys fixes `n`, and
/// the digest is rounded if its error slots fit. None if a count is zero, `keys` is above the largest class, or
/// `s` is above `keys`.
pub fn registered(keys: usize, s: usize) -> Option<RegisteredPin> {
    if s == 0 || s > keys {
        return None;
    }
    // The classes stand in pairs by rising n, and the second of a pair has room for each s up to 2^n.
    for i in 0..REGISTERED.len() {
        let p = REGISTERED[i];
        if keys <= 1 << p.base.n && p.base.slots(s) <= 1 << p.base.n {
            return Some(p);
        }
    }
    None
}
/// The least bits that a row of step 9 may have over F' when it sums `2^e` places.
const fn least_top(e: usize) -> usize {
    if e + 60 > 68 { e + 60 } else { 68 }
}
/// The least `top` from `least_top(e)` on at which the high parts of the `2^r` rows of step 9, five coordinates
/// over F' each, fill whole words.
const fn row_bits_over_fp(e: usize, r: usize) -> usize {
    let step = if r < 6 { 64 >> r } else { 1 };
    64 + (least_top(e) - 64).div_ceil(step) * step
}
/// Step 9 grinds `top` less this many bits before its draws: 49 at category 1 and 52 at category 3.
const ROOTS_BELOW_TOP: usize = if cfg!(feature = "gf192") { 49 } else { 52 };
/// The classes of the registered form, in the order in which `registered` tries them.
pub const REGISTERED: [RegisteredPin; 10] = [
    registered_class(Rounding::Rounded, 6),
    registered_class(Rounding::Unrounded, 6),
    registered_class(Rounding::Rounded, 8),
    registered_class(Rounding::Unrounded, 8),
    registered_class(Rounding::Rounded, 10),
    registered_class(Rounding::Unrounded, 10),
    registered_class(Rounding::Rounded, 12),
    registered_class(Rounding::Unrounded, 12),
    registered_class(Rounding::Rounded, 14),
    registered_class(Rounding::Unrounded, 14),
];
// Each class keeps its limits, and the build fails otherwise.
const _: () = {
    let mut i = 0;
    while i < REGISTERED.len() {
        assert!(REGISTERED[i].keeps_limits());
        i += 1
    }
};
