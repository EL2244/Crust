//! The classes of the whole and the half form at category 3: their system bytes, grinding and opening parameters.
//! The bytes follow moraine-flat.md, section 1, and the parameters follow section 9.
use super::Form;
use super::Pin;
use super::Rounding;
use super::Schedule;
use super::level;
use super::limits::Limits;
use super::none;
use super::one;
use super::two;

/// What a caller names to choose a class: here the form.
pub use super::Form as Kind;
/// Grinding bits before the draws of each round of step 3 that has an F part: none at this category.
pub const GRIND_ROUNDS: u32 = 0;
/// The list parameter at which the analysis of round errors reads a group's code.
pub const LIST_PARAMETER: u64 = 64;
/// The bounds that every class of the flat forms keeps, so that a check's loops and indices stay in range.
const FLAT_LIMITS: Limits = Limits { log_coded_rows: 24, log_positions: 26, link_entries: true };
impl Pin {
    /// The form of this class.
    pub const fn kind(&self) -> Kind {
        self.form
    }
    /// Whether this class keeps the flat forms' bounds, so that the loops and indices of a check stay in range.
    /// The build checks every class.
    const fn keeps_limits(&self) -> bool {
        self.keeps_limits_with(0, FLAT_LIMITS)
    }
    /// The most words that the opening can take, which bounds the length of an object.
    pub const fn most_opening_words(&self) -> usize {
        self.most_opening_words_with(0)
    }
}
/// The opening's parameters of a form at `n` slot bits, as in moraine-flat.md, section 9.
/// A tuple holds `lo`, the rate, the queries, the levels (fold, rate, queries) and `pow_l`.
const fn schedule(form: Form, n: usize) -> Schedule {
    let (row_slot_bits, log_inv_rate, queries, (levels, grinding)) = match (form, n) {
        (Form::Whole, 6) => (0, 8, 46, one(level(4, 10, 37), [20, 19])),
        (Form::Whole, 8) => (2, 7, 52, two(level(4, 9, 41), level(3, 12, 31), [22, 19, 18])),
        (Form::Whole, _) => (3, 7, 52, two(level(4, 11, 33), level(4, 14, 26), [22, 22, 22])),
        (Form::Half, 6) => (2, 12, 31, none(18)),
        (Form::Half, 8) => (5, 10, 37, one(level(4, 12, 31), [19, 18])),
        (Form::Half, _) => (6, 9, 41, one(level(4, 13, 28), [19, 22])),
    };
    // These are `kw` and `nc`. A slot of the half form uses its first 880 words, which lie in seven of the
    // eight columns of 128 words, so tree 1 lists seven.
    let (column_word_bits, word_blocks) = match form {
        Form::Whole => (0, 1),
        Form::Half => (3, 7),
    };
    Schedule { row_slot_bits, column_word_bits, word_blocks, log_inv_rate, queries, levels, grinding }
}
/// The class of a form, a digest and `n` slot bits at category 3.
/// Its byte is the system byte of moraine-flat.md, section 1, `r` is `2 + n/2`, and it grinds `g2 = 11`, `g6 = 12`.
const fn class(form: Form, digest: Rounding, n: usize) -> Pin {
    Pin {
        byte: 128 + n as u8 + 16 * form as u8 + 32 * digest as u8,
        form,
        digest,
        n,
        row_bits: n / 2 + 2,
        grind_first: 11,
        grind_roots: 12,
        opening: schedule(form, n),
    }
}
/// The classes of each form, in the order in which the choice of a class tries them.
pub const PINS: [Pin; 8] = [
    class(Form::Whole, Rounding::Rounded, 6),
    class(Form::Whole, Rounding::Rounded, 8),
    class(Form::Whole, Rounding::Rounded, 10),
    class(Form::Whole, Rounding::Unrounded, 10),
    class(Form::Half, Rounding::Rounded, 6),
    class(Form::Half, Rounding::Rounded, 8),
    class(Form::Half, Rounding::Rounded, 10),
    class(Form::Half, Rounding::Unrounded, 10),
];
// The build refuses a class that breaks the flat forms' bounds or has more than 10 slot bits.
const _: () = {
    let mut i = 0;
    while i < PINS.len() {
        assert!(PINS[i].keeps_limits() && PINS[i].n <= 10);
        i += 1
    }
};

#[cfg(test)]
mod tests;
