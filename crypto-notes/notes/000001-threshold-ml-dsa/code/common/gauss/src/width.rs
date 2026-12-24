//! The public tables of one variance, laid out as the sampler reads them.
use crate::weights::weights;

/// The most levels that a ladder has.
const LEVELS: usize = 12;
/// The bits of an entry of the table: 96 of the threshold, then 8 of the alias.
pub(crate) const ENTRY_BITS: usize = 104;
/// THETA[m - 4] is the least variance, divided by 4^l + 2, at which level l takes m bits. The steps were set so that a
/// level's sum of fair bits stays close enough to Gaussian for the weights' series to correct it.
const THETA: [u128; 11] = [26_000_000, 750_000, 75_000, 15_500, 5_200, 1_950, 920, 600, 360, 260, 0];
/// The weight that fills one cell of the table.
const CELL: u128 = 1 << 96;

/// The tables of one variance num / den.
pub(crate) struct Width {
    /// The number j of levels of the ladder.
    pub levels: usize,
    /// The bits that each level takes, level 0 first, and zeros from level j on.
    pub ladder: [u8; LEVELS],
    /// The sum of the ladder.
    pub bits: usize,
    /// 2^23 less half the largest sum of the ladder's bits. The sampler adds it so that each value lies in 0..2^24.
    pub offset: u32,
    /// Bit c of pattern[b][k] is bit b of entry 4 k + c.
    pub pattern: [[u8; 64]; ENTRY_BITS],
}

/// The least j with num <= 496 4^j den.
fn count_levels(num: u128, den: u128) -> usize {
    let mut j = 0;
    let mut top = 496 * den;
    while num > top {
        top *= 4;
        j += 1;
    }
    j
}

/// The least m with num >= THETA[m - 4] step den, where step is 4^l + 2.
fn level_bits(num: u128, den: u128, step: u128) -> u8 {
    let mut k = 0;
    while num < THETA[k] * step * den {
        k += 1;
    }
    4 + k as u8
}

/// The count of fair bits on each of the j levels. Level 0 takes an even count, so that the sum has an integer mean.
fn make_ladder(num: u128, den: u128, j: usize) -> [u8; LEVELS] {
    let mut m = [0u8; LEVELS];
    let mut power = 1;
    for l in 0..j {
        m[l] = level_bits(num, den, power + 2);
        power *= 4;
    }
    m[0] += m[0] % 2;
    m
}

/// The sum of the m[l], and the sum of the m[l] 2^l.
fn sums(m: &[u8; LEVELS]) -> (usize, u32) {
    let mut bits = 0;
    let mut most = 0;
    for l in 0..LEVELS {
        bits += usize::from(m[l]);
        most += u32::from(m[l]) << l;
    }
    (bits, most)
}

/// Cells in the order in which they were pushed, and their number.
struct Stack {
    cells: [u8; 256],
    len: usize,
}

impl Stack {
    fn push(&mut self, cell: u8) {
        self.cells[self.len] = cell;
        self.len += 1;
    }
    fn pop(&mut self) -> u8 {
        self.len -= 1;
        self.cells[self.len]
    }
}

/// Whether each cell of the stack has the weight that fills it.
fn full(n: &[u128; 256], large: &Stack) -> bool {
    let mut all = true;
    for m in 0..large.len {
        all &= n[usize::from(large.cells[m])] == CELL;
    }
    all
}

/// The alias table of the weights n, by Vose's method: entry c is thr[c] + 2^96 alias[c]. Panics unless the weights sum to 2^104.
fn table(mut n: [u128; 256]) -> [u128; 256] {
    let mut entry = [0u128; 256];
    let mut small = Stack { cells: [0; 256], len: 0 };
    let mut large = Stack { cells: [0; 256], len: 0 };
    for i in 0..256 {
        entry[i] = (i as u128) << 96;
        if n[i] < CELL {
            small.push(i as u8);
        } else {
            large.push(i as u8);
        }
    }
    while small.len > 0 {
        let s = usize::from(small.pop());
        let k = large.pop();
        let rest = n[usize::from(k)] - (CELL - n[s]);
        entry[s] = n[s] + (u128::from(k) << 96);
        n[usize::from(k)] = rest;
        if rest < CELL {
            small.push(k);
        } else {
            large.push(k);
        }
    }
    assert!(full(&n, &large));
    entry
}

/// The entries of the table of a variance (num, den).
pub(crate) fn alias_table(num: u64, den: u64) -> [u128; 256] {
    let (n, d) = (u128::from(num), u128::from(den));
    assert!(0 < d && d <= 4 * n && n <= (496 << 24) * d);
    let ladder = make_ladder(n, d, count_levels(n, d));
    table(weights(num, den, &ladder[..count_levels(n, d)]))
}

fn bit(x: u128, b: usize) -> u8 {
    ((x >> b) & 1) as u8
}

/// Bit b of each entry, four entries a byte.
fn row(entry: &[u128; 256], b: usize) -> [u8; 64] {
    let mut r = [0u8; 64];
    for k in 0..64 {
        r[k] = bit(entry[4 * k], b)
            + 2 * bit(entry[4 * k + 1], b)
            + 4 * bit(entry[4 * k + 2], b)
            + 8 * bit(entry[4 * k + 3], b);
    }
    r
}

impl Width {
    /// The tables of the variance num / den. Panics unless 1/4 <= num / den <= 496 4^12.
    pub(crate) fn new(num: u64, den: u64) -> Self {
        let (n, d) = (u128::from(num), u128::from(den));
        assert!(0 < d && d <= 4 * n && n <= (496 << 24) * d);
        let levels = count_levels(n, d);
        let ladder = make_ladder(n, d, levels);
        let (bits, most) = sums(&ladder);
        let entry = table(weights(num, den, &ladder[..levels]));
        let mut pattern = [[0u8; 64]; ENTRY_BITS];
        for b in 0..ENTRY_BITS {
            pattern[b] = row(&entry, b);
        }
        Self { levels, ladder, bits, offset: (1 << 23) - most / 2, pattern }
    }
}
