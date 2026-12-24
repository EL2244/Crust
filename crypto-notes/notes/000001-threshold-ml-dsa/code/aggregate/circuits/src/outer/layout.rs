//! Where calls, AND slots, free words, rows and the statement sit in a witness (aggregate-proof-system.md,
//! section 5), and the dimensions of a stack of tables (section 6).
/// The layout of one witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The witness has `2^mu` words.
    pub mu: usize,
    /// A bank has `2^lu` instances.
    pub lu: usize,
    /// Banks `0..nb` hold calls.
    pub nb: usize,
    /// Banks `nb..nb + na` hold ANDs.
    pub na: usize,
    /// A matrix has `2^(mi + 5)` rows.
    pub mi: usize,
    /// The statement has room for `2^sl` words.
    pub sl: usize,
    /// The last `cut` words are zero and not committed.
    pub cut: usize,
}
/// The dimensions of a stack of tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stack {
    /// Coordinates of a logical column.
    pub mu: usize,
    /// Coordinates of a row.
    pub m: usize,
    /// Coordinates of a table number.
    pub lty: usize,
}
impl Stack {
    /// Coordinates of a point: column, row, two for the matrix, then the table, lowest first.
    pub fn vars(&self) -> usize {
        self.mu + self.m + 2 + self.lty
    }
}
/// Rounds of p12 between two committed states.
pub const STRIDE: usize = 6;
/// Columns of an instance.
pub const COLS: usize = 64;
/// The first column of the state after six rounds.
pub const COL_MID: usize = 24;
/// The first column of output lanes 0 to 6.
pub const COL_OUT: usize = 49;
/// The first column of output lanes 17 to 24.
pub const COL_CAP_OUT: usize = 56;
/// Output lanes below the capacity that a call commits.
pub const OUTS: usize = 7;
/// AND slots of an instance.
pub const ANDS: usize = 8;
/// What an instance holds, by its bank.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// One call of p12.
    A,
    /// Eight AND slots, and free words beside them.
    And,
    /// Free words.
    Wire,
}
impl Layout {
    /// Instances of a bank.
    pub fn u(&self) -> usize {
        1 << self.lu
    }
    /// Coordinates of a row address.
    pub fn m(&self) -> usize {
        self.mi + 5
    }
    /// Bits of a bank number.
    pub fn lb(&self) -> usize {
        self.mu - 6 - self.lu
    }
    /// Bits of the number of a bank of calls or ANDs: `lf` of section 7.
    pub fn lb_front(&self) -> usize {
        (self.nb + self.na).next_power_of_two().trailing_zeros() as usize
    }
    /// Committed words.
    pub fn top(&self) -> usize {
        (1 << self.mu) - self.cut
    }
    /// Committed instances.
    pub fn instances(&self) -> usize {
        self.top() / COLS
    }
    /// Instances that hold calls.
    pub fn calls(&self) -> usize {
        self.nb << self.lu
    }
    /// The class of instance `n`.
    pub fn class(&self, n: usize) -> Class {
        let b = n >> self.lu;
        if b < self.nb {
            Class::A
        } else if b < self.nb + self.na {
            Class::And
        } else {
            Class::Wire
        }
    }
    /// The columns of instance `n` that hold free words, as a mask.
    pub fn free(&self, n: usize) -> u64 {
        if n >= self.stmt_at() {
            return 0;
        }
        match self.class(n) {
            Class::A => 0,
            Class::And => !0 << 24,
            Class::Wire => !0,
        }
    }
    /// The physical address of column `c` of instance `n`.
    #[inline(always)]
    pub fn at(&self, n: usize, c: usize) -> usize {
        (n & (self.u() - 1)) + ((c + COLS * (n >> self.lu)) << self.lu)
    }
    /// The physical address of a logical address.
    #[inline(always)]
    pub fn phys(&self, y: usize) -> usize {
        self.at(y / COLS, y % COLS)
    }
    /// The logical point of a physical point.
    pub fn logical<T: Clone>(&self, p: &[T]) -> Vec<T> {
        [&p[self.lu..self.lu + 6], &p[..self.lu], &p[self.lu + 6..]].concat()
    }
    /// The column of input lane `l`. Lane 16 has none.
    pub fn col_in(l: usize) -> usize {
        assert!(l != 16 && l < 25);
        if l < 16 { l } else { l - 1 }
    }
    /// The column of output lane `l`, for lanes 0 to 6 and 17 to 24.
    pub fn col_out(l: usize) -> usize {
        assert!(l < OUTS || (17..25).contains(&l));
        if l < OUTS { COL_OUT + l } else { COL_CAP_OUT + l - 17 }
    }
    /// The first instance of the statement.
    pub fn stmt_at(&self) -> usize {
        self.instances() - (1 << (self.sl - 6))
    }
    /// The logical address of word `i` of the statement.
    pub fn stmt(&self, i: usize) -> usize {
        COLS * self.stmt_at() + i
    }
    /// The logical address of statement word 0, the constant 1.
    pub fn one(&self) -> usize {
        self.stmt(0)
    }
    /// The eight words that enter a system's key. The third is always zero.
    pub fn words(&self) -> [u64; 8] {
        [self.mu, self.lu, 0, self.nb, self.na, self.mi, self.sl, self.cut].map(|x| x as u64)
    }
    /// Panics unless the layout is valid.
    pub fn check(&self) {
        assert!(self.valid(), "layout {self:?}")
    }
    /// Whether the Keccak layers can run on this layout.
    pub fn front_valid(&self) -> bool {
        self.valid() && self.lu >= 4 && self.nb + self.na >= 1
    }
    /// Whether the parts fit the witness and each other.
    pub fn valid(&self) -> bool {
        if !(self.mu < 40
            && self.lu >= 3
            && self.mu >= 6
            && self.lu <= self.mu - 6
            && self.sl >= 6
            && self.sl < self.mu
            && self.mi < 32)
        {
            return false;
        }
        if !(self.cut < 1 << self.mu
            && self.cut.is_multiple_of(COLS << self.lu)
            && self.top().is_multiple_of(1 << self.sl))
        {
            return false;
        }
        self.nb <= 1 << self.lb()
            && self.na <= 1 << self.lb()
            && ((self.nb + self.na) << self.lu) <= self.stmt_at()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses_and_points_change_order_alike() {
        let l = Layout { mu: 14, lu: 4, nb: 2, na: 1, mi: 3, sl: 6, cut: 1 << 12 };
        assert!(l.valid() && !Layout { nb: 12, ..l }.valid());
        for y in [0, 1, 63, 64, 1000, l.top() - 1] {
            let bits: Vec<usize> = (0..l.mu).map(|k| l.phys(y) >> k & 1).collect();
            assert_eq!(l.logical(&bits).iter().rev().fold(0, |a, b| 2 * a + b), y);
        }
        assert_eq!((l.class(31), l.class(32), l.class(48)), (Class::A, Class::And, Class::Wire));
        assert_eq!(l.one(), l.top() - 64);
    }
    #[test]
    fn a_layout_out_of_range_is_not_valid() {
        let l = Layout { mu: 14, lu: 4, nb: 2, na: 1, mi: 3, sl: 6, cut: 1 << 12 };
        assert!(l.valid() && !Layout { lu: usize::MAX - 2, ..l }.valid() && !Layout { lu: 9, ..l }.valid())
    }
}
