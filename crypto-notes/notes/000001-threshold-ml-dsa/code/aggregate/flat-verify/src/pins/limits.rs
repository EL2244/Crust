//! The limits on size that each class with an opening of its own keeps, and a bound on the words of that opening.
//! The opening follows moraine-flat.md, section 6, and its parameter sets are those of section 9.
use super::Form;
use super::Pin;
use crate::e::E;
use crate::transcript::DIGEST;
use crate::tree::most_siblings;

/// The limits on size that a form sets for its opening and its link.
#[derive(Clone, Copy, Debug)]
pub(super) struct Limits {
    /// Log2 of the most rows of the slot oracle's (C1's) codeword.
    pub log_coded_rows: usize,
    /// Log2 of the most positions over the trees of the opening.
    pub log_positions: usize,
    /// Whether the link must have at most 4,096 entries.
    pub link_entries: bool,
}
impl Pin {
    /// Whether the opening keeps its shape and the given limits when it gains `joined` variables at boundary 0.
    pub(super) const fn keeps_limits_with(&self, joined: usize, limits: Limits) -> bool {
        let s = &self.opening;
        let shaped = s.levels.len <= 3
            && s.grinding.len == s.levels.len + 1
            && s.row_slot_bits <= self.n
            && s.column_word_bits <= self.form.log_words()
            && s.word_blocks >= 1
            && s.word_blocks <= 1 << s.column_word_bits
            && self.row_bits >= 4
            && self.row_bits <= self.n + 4
            && self.digits().keeps_limits();
        if !shaped || self.n > 16 {
            return false;
        }
        let (mut size, mut rate, mut queries) = (self.log_rows(), s.log_inv_rate, s.queries);
        // C1 has at most 2^log_coded_rows rows of at most 128 words each.
        // Where the limit applies, the link has at most 2^12 = 4,096 entries.
        let mut ok = size + rate <= limits.log_coded_rows
            && s.word_blocks << (self.n - s.row_slot_bits) <= 128
            && (!limits.link_entries || self.n + 8 - self.row_bits <= 12)
            && self.most_rounds() <= 1 << 10
            && self.grind_first < 64
            && self.grind_roots < 64;
        let mut l = 0;
        loop {
            if !(ok && size >= 3 && rate >= 1 && size + rate <= 32) {
                return false;
            }
            ok &= queries >= 1 && queries <= 1 << (size + rate - 1) && s.grinding.items[l] < 64;
            if l == s.levels.len {
                return ok && self.positions(joined) <= 1 << limits.log_positions;
            }
            let v = s.levels.items[l];
            size += if l == 0 { joined } else { 0 };
            (size, rate, queries) = (size.saturating_sub(v.fold), v.log_inv_rate, v.queries);
            l += 1
        }
    }
    /// A bound on the positions in C1's tree and in the trees of the levels.
    pub(super) const fn positions(&self, joined: usize) -> u64 {
        let s = &self.opening;
        let (mut size, mut l) = (self.log_rows() + joined, 0);
        let mut positions = 2 << (self.log_rows() + s.log_inv_rate);
        while l < s.levels.len {
            size -= s.levels.items[l].fold;
            positions += 2 << (size + s.levels.items[l].log_inv_rate);
            l += 1
        }
        positions
    }
    /// A bound on the rounds of a check: steps 1 to 6, the product tree's layers, Bottom, the table claim,
    /// the Boolean half and the opening.
    pub(super) const fn most_rounds(&self) -> usize {
        let (n, r) = (self.n, self.row_bits);
        let (w, variables) = (n + 10 - r, n + self.form.log_words());
        let link = ((w + 4) / 2 + 1) * (r + w + 5) + 3 * (r + w + 8) + 2 * w + 11;
        let primes = n + 11 + self.digits().log_count();
        primes + link + n + 56 + 2 * variables + 12 + 3 * self.opening.levels.len
    }
    /// A bound on the words of the opening when it gains `joined` variables at boundary 0.
    pub(super) const fn most_opening_words_with(&self, joined: usize) -> usize {
        let s = &self.opening;
        let (mut size, mut rate, mut queries) = (self.log_rows(), s.log_inv_rate, s.queries);
        let mut width = s.word_blocks << (self.n - s.row_slot_bits);
        // The half form's group takes two claims, so it also runs rounds on the slot, word and bit variables.
        let aligning = match self.form {
            Form::Whole => 0,
            Form::Half => self.n + self.form.log_words() + 6,
        };
        // The list of 64 elements, then two elements for each round.
        // The rounds bind every row and column variable once.
        let mut words = E::WORDS * (64 + 2 * (aligning + size + joined + self.log_columns()));
        let mut l = 0;
        while l < s.levels.len {
            let v = s.levels.items[l];
            // A boundary that is not the last reads a root and one element.
            words += boundary_words(size + rate, queries, width) + DIGEST + E::WORDS;
            size += if l == 0 { joined } else { 0 };
            (size, rate, queries) = (size - v.fold, v.log_inv_rate, v.queries);
            width = E::WORDS << v.fold;
            l += 1
        }
        words + boundary_words(size + rate, queries, width) + (E::WORDS << size)
    }
}
/// A bound on a boundary's nonce word, its rows and their siblings.
const fn boundary_words(depth: usize, queries: usize, width: usize) -> usize {
    1 + queries * width + DIGEST * most_siblings(depth, queries)
}
