//! The tail of a witness that one proof uses. Slots from `tail` up agree with the last slot in every used
//! word, and slots from `zero` up are all zero. A prover computes its `Tail` once, at its start, and
//! `Witness::tail_of` writes nothing into the witness. Each kernel that skips work on the tail takes this
//! value, so a second proof on the same witness cannot change it.
use crate::boolean::circuit::Witness;

/// A tail of a witness of `2^n` slots.
/// `tail` is `2^n` (no tail) or a multiple of 64, and `zero` is at most `2^n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tail {
    /// The base-2 logarithm of the count of slots.
    n: usize,
    /// The first slot of the tail, or `2^n` if there is none.
    tail: usize,
    /// The first slot from which every slot is zero.
    zero: usize,
}
impl Tail {
    /// No tail: every slot is computed.
    /// Panics unless `n` lies in `6..usize::BITS`.
    pub fn none(n: usize) -> Tail {
        assert!((6..usize::BITS as usize).contains(&n), "a tail of 2^{n} instances");
        Tail { n, tail: 1 << n, zero: 1 << n }
    }
    /// The tail of `w` over the given word ranges, found without writing into `w`.
    pub fn of(w: &Witness, ranges: &[(usize, usize)]) -> Tail {
        let (tail, zero) = w.tail_of(ranges);
        Tail::found(w.n, tail, zero)
    }
    /// Checks a found tail, and gives no tail for the tail (0, 0) of an all-zero witness.
    /// There the kernels' block plans would have nothing to compute and divide by zero.
    /// No tail is true of every witness, so the proof is unchanged.
    fn found(n: usize, tail: usize, zero: usize) -> Tail {
        let t = Tail::checked(n, tail, zero);
        if (tail, zero) == (0, 0) { Tail::none(n) } else { t }
    }
    /// Makes a `Tail` after checking its bounds, and panics if one fails.
    fn checked(n: usize, tail: usize, zero: usize) -> Tail {
        // `n` is tested first, so that the shifts after it cannot overflow.
        assert!(
            (6..usize::BITS as usize).contains(&n)
                && tail <= 1 << n
                && (tail == 1 << n || tail.is_multiple_of(64))
                && zero <= 1 << n,
            "a tail {tail} or zero {zero} outside 2^{n} instances"
        );
        Tail { n, tail, zero }
    }
    /// Panics unless `w` has `2^n` slots, as this tail does.
    #[track_caller]
    pub fn assert_of(&self, w: &Witness) {
        assert_eq!(self.n, w.n, "a tail of 2^{} instances for a witness of 2^{}", self.n, w.n);
    }
    /// The first slot of the tail, or `2^n` if there is none.
    pub fn tail(&self) -> usize {
        self.tail
    }
    /// The first slot from which every slot is zero.
    pub fn zero_from(&self) -> usize {
        self.zero
    }
    /// Whether there is a tail and all of it is zero.
    pub fn zero_tail(&self) -> bool {
        self.tail < 1 << self.n && self.zero <= self.tail
    }
    /// The first and the last batch of 64 slots in the tail, or `None` if there is no tail.
    pub fn pad(&self) -> Option<(usize, usize)> {
        (self.tail < 1 << self.n).then(|| (self.tail >> 6, (1usize << (self.n - 6)) - 1))
    }
    /// The pair `(n, tail)` for the encoding of the slot oracle `O1`.
    /// It is `None` if there is no tail or the tail is all zero.
    pub fn code_tail(&self) -> Option<(usize, usize)> {
        self.pad().filter(|_| !self.zero_tail()).map(|_| (self.n, self.tail))
    }
}
