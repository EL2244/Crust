//! The words of a statement, and the kinds of proof.
use super::super::opening;
use super::super::params::Params;
use super::*;

/// The words of a statement: 1, the level, two digests (key, top), the salt, the accumulator, the payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Format {
    /// Coordinates of the accumulator's point; 0 if there is none.
    pub acc_vars: usize,
    /// Words after the accumulator.
    pub payload: usize,
}
impl Format {
    /// The word of the level.
    pub const LEVEL: usize = 1;
    /// The first word of the first digest.
    pub const KEY: usize = 2;
    /// The first word of the second digest.
    pub const ROOT: usize = 2 + HW;
    /// The first word of the salt sg_0 to sg_6.
    pub const MSG: usize = 2 + 2 * HW;
    /// The end of the salt.
    pub const ACC: usize = 2 + 3 * HW;
    /// Elements in one call of 16 words.
    pub const PER: usize = 16 / ED;
    /// The first word of element `i` of the accumulator: its coordinates from the highest down, then its
    /// value, from a multiple of 16 on.
    pub const fn acc_word(i: usize) -> usize {
        Self::ACC.next_multiple_of(16) + 16 * (i / Self::PER) + ED * (i % Self::PER)
    }
    /// The first word of the payload.
    pub fn payload_at(&self) -> usize {
        if self.acc_vars == 0 { Self::ACC } else { Self::acc_word(self.acc_vars) + ED }
    }
    /// Whether word `i` is padding, which is zero in every statement.
    pub fn is_pad(&self, i: usize) -> bool {
        (Self::ACC..self.payload_at()).contains(&i) && (i < Self::acc_word(0) || i % 16 >= ED * Self::PER)
    }
    /// Words of a statement.
    #[expect(
        clippy::len_without_is_empty,
        reason = "a format always holds its ACC = 2 + 3 HW leading words, so it is never empty"
    )]
    pub fn len(&self) -> usize {
        self.payload_at() + self.payload
    }
}

/// What a verifier knows of a family of proofs besides the stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kind {
    /// The parameters.
    pub params: Params,
    /// The statement's format.
    pub fmt: Format,
    /// The index among the system's kinds.
    pub ix: u32,
}
impl Kind {
    /// Whether the parameters are valid and the statement fits its region.
    pub fn valid(&self) -> bool {
        let p = &self.params;
        p.valid()
            && self.fmt.payload <= 1 << 16
            && self.fmt.len() <= 1 << p.lay.sl
            && p.lay.front_valid()
            && 1 << p.n_after(0) >= opening::BLOCK
    }
    /// The words that enter the system's key.
    pub fn words(&self) -> Vec<u64> {
        let mut w = self.params.words();
        w.extend([self.fmt.acc_vars as u64, self.fmt.payload as u64, self.ix as u64]);
        w
    }
}
