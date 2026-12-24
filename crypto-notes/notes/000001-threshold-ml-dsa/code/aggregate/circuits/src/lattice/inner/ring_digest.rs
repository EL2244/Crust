//! The shape of the ring form of the extractable digest (two-layer-variants.md, section 1): a key's pair (a,
//! b) in 16 parts each, over Z_P[Y]/(Y^256 + 1).

use super::digest::DIGITS;

/// The version byte of the two-layer form that uses this digest.
pub const VERSION: u64 = 0x77;
/// The parts of a or b.
pub const PARTS: usize = 16;
/// The coefficients of a or b.
pub const RING: usize = 256 * PARTS;
/// The spare slots: one for each part of c1.
pub const SPARE: usize = PARTS;
/// The elements of the digest: the 16 parts of c1, then the first DIGITS parts of c2.
pub const ELEMENTS: usize = SPARE + DIGITS;
/// The spare slot that holds element e, and its sum there.
pub const fn home(e: usize) -> (usize, usize) {
    (e % SPARE, e / SPARE)
}
/// The element at this place. It is a real one if it is below ELEMENTS.
pub(crate) const fn element_at(slot: usize, sum: usize) -> usize {
    SPARE * sum + slot
}
/// The counts of spare slots whose first sum and whose second sum hold an element.
pub(crate) const HOLDERS: [usize; 2] = [SPARE, DIGITS];
/// The blocks of a spare slot's plane block that its digest words show: bits 8 to 19 of Z(1) and all of Z(2)
/// for c1, and all of Z(4) for c2. What stays hidden is small enough that the sums over many inner proofs do
/// not wrap.
pub const BLOCKS_1: core::ops::Range<usize> = 7..15;
/// The blocks that show the second sum.
pub const BLOCKS_2: core::ops::Range<usize> = 20..25;
/// The first of the runs of digest words that show sum "sum" of spare slot k.
#[cfg(feature = "wide")]
pub(crate) const fn first_run(k: usize, sum: usize) -> usize {
    let n = [BLOCKS_1.end - BLOCKS_1.start, BLOCKS_2.end - BLOCKS_2.start];
    sum * SPARE * n[0] + k * n[sum]
}
/// A key's pair rows in the key table: 16 parts of a, then 16 of b.
pub const PAIR_ROWS: usize = 2 * PARTS;
/// The code in the domains of the key table's tree.
#[cfg(feature = "wide")]
pub(crate) const TABLE_CODE: u64 = 1;
/// The grinding bits before wr.
#[cfg(feature = "wide")]
pub(crate) const WR_BITS: u32 = 17;
