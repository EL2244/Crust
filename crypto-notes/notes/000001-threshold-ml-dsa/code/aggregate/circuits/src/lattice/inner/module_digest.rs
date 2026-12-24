//! The shape of the module form of the extractable digest (extractable-digest.md, sections 2 to 4): a key has
//! a matrix of RANK + WIDTH rows and WIDTH columns over Z_P[X]/(X^256 + 1), and each group of at most WIDTH
//! digits of a signature is multiplied by it.

use super::digest::DIGITS;

/// The rank of the module: the rows of the upper block G.
pub const RANK: usize = 16;
/// The columns of a key's matrix, and the digits in a group.
pub const WIDTH: usize = 2;
/// The groups of a signature's digits.
pub const GROUPS: usize = DIGITS.div_ceil(WIDTH);
/// The rows of a key's matrix.
pub const TALL: usize = RANK + WIDTH;
/// The entries of a key's matrix. Entry (t, c) is the key's pair row WIDTH t + c.
pub const ENTRIES: usize = TALL * WIDTH;
/// The elements of the digest: RANK for each group, then one for each digit.
pub const ELEMENTS: usize = GROUPS * RANK + DIGITS;
/// The spare slots. Each holds two elements, and link 1 names them by whole coordinates.
pub const SPARE: usize = ELEMENTS.div_ceil(2).next_power_of_two();
// Each column holds a digit of group 0, so no sum over a column's digits is empty.
const _: () = assert!(GROUPS * (WIDTH - 1) < DIGITS);

/// The group of digit i, and its column there.
pub const fn place(i: usize) -> (usize, usize) {
    (i % GROUPS, i / GROUPS)
}
/// The digit at column c of group g, if the group is that wide.
pub const fn digit(g: usize, c: usize) -> Option<usize> {
    let i = GROUPS * c + g;
    if g < GROUPS && i < DIGITS { Some(i) } else { None }
}
/// The element that row t of the matrix gives on group g. A row below the first RANK has one only where the
/// group has a digit in the row's own column.
pub const fn element(g: usize, t: usize) -> Option<usize> {
    if t < RANK {
        return Some(RANK * g + t);
    }
    match digit(g, t - RANK) {
        Some(i) => Some(GROUPS * RANK + i),
        None => None,
    }
}

/// The elements of step h. Element e weighs wr^(7 + e), which the equations make as (wr^RANK)^h wr^(7 + l)
/// with e = RANK h + l: step h holds group h's first RANK rows, and the last step the others.
pub const fn step(h: usize) -> core::ops::Range<usize> {
    RANK * h..if h < GROUPS { RANK * (h + 1) } else { ELEMENTS }
}
/// The count of values l.
pub(crate) const LOWS: usize = if RANK > DIGITS { RANK } else { DIGITS };
/// The value l of element e. Below the last step it reads the row alone, so one list serves all groups.
pub const fn low(e: usize) -> usize {
    if e < GROUPS * RANK { e % RANK } else { e - GROUPS * RANK }
}

/// The version byte of the two-layer form that uses this digest.
pub const VERSION: u64 = 0x7d;
/// The spare slot that holds element e, and its sum there.
pub const fn home(e: usize) -> (usize, usize) {
    (e / 2, e % 2)
}
/// The element at this place. It is a real one if it is below ELEMENTS.
pub(crate) const fn element_at(slot: usize, sum: usize) -> usize {
    2 * slot + sum
}
/// The counts of spare slots whose first sum and whose second sum hold an element.
pub(crate) const HOLDERS: [usize; 2] = [ELEMENTS.div_ceil(2), ELEMENTS / 2];
/// The blocks of a spare slot's plane block that its digest words show. Both sums show bits 16 to 19 of the
/// middle piece and all of the top piece, since either may hold an element that a key multiplies.
pub const BLOCKS_1: core::ops::Range<usize> = 9..15;
/// The blocks that show the second sum.
pub const BLOCKS_2: core::ops::Range<usize> = 19..25;
/// The first of the runs of digest words that show sum "sum" of spare slot k.
pub(crate) const fn first_run(k: usize, sum: usize) -> usize {
    let n = [BLOCKS_1.end - BLOCKS_1.start, BLOCKS_2.end - BLOCKS_2.start];
    k * (n[0] + n[1]) + sum * n[0]
}
/// A key's matrix rows in the key table: one for each entry.
pub const PAIR_ROWS: usize = ENTRIES;
/// The code in the domains of the key table's tree.
pub(crate) const TABLE_CODE: u64 = 3;
/// The grinding bits before wr. The weights reach a higher power of wr than in the ring form.
pub(crate) const WR_BITS: u32 = 18;
