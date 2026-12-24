//! The extractable digest as the inner proof holds it (aggregate-inner-proof.md, section 2;
//! two-layer-variants.md, section 1): the spare slots, the elements that each holds, the blocks of the plane
//! block that its digest words show, and link 1, which ties those words to O1. Builds with the feature module
//! take the shape of the module form, the others that of the ring form.

#[cfg(feature = "module")]
pub use super::module_digest as shape;
#[cfg(not(feature = "module"))]
pub use super::ring_digest as shape;
/// The bit that the statement's first word adds to MODE (aggregate-inner-proof.md, section 4).
#[cfg(feature = "wide")]
pub(crate) const DIGEST_FLAG: u64 = 1 << 17;
pub(crate) use shape::HOLDERS;
#[cfg(feature = "wide")]
pub(crate) use shape::first_run;
pub use shape::{BLOCKS_1, BLOCKS_2, ELEMENTS, SPARE, home};
/// The digits of a signature, dg_0 to dg_10.
pub const DIGITS: usize = 11;
/// log2 of the number of spare slots.
pub const SPARE_LOG: usize = SPARE.ilog2() as usize;
const _: () = assert!(SPARE == 1 << SPARE_LOG);
/// The element that spare slot "slot" holds as its first (sum 0) or second (sum 1) sum, if it holds one.
pub const fn held(slot: usize, sum: usize) -> Option<usize> {
    let e = shape::element_at(slot, sum);
    if slot < SPARE && sum < 2 && e < ELEMENTS { Some(e) } else { None }
}
/// Omega, the radix of the rounding: 64 times the count of values of Z = z + 524,091.
pub const RX: u64 = 64 * (crate::lattice::set::B_Z as u64 + 1);
/// The digest words of an inner proof: 16 words for each block that a holding spare slot shows.
pub const WORDS: usize =
    16 * (HOLDERS[0] * (BLOCKS_1.end - BLOCKS_1.start) + HOLDERS[1] * (BLOCKS_2.end - BLOCKS_2.start));
/// The first word of the plane block, where link 1 starts.
pub const BASE: usize = 7 << 10;
/// log2 of the words that link 1 covers from BASE on.
pub const LOG_LEN: usize = 9;
/// The spare slot and the block of each run of 16 digest words, element after element.
pub fn blocks() -> impl Iterator<Item = (usize, usize)> {
    let sums = (0..ELEMENTS).map(home);
    sums.flat_map(|(k, sum)| if sum == 0 { BLOCKS_1 } else { BLOCKS_2 }.map(move |b| (k, b)))
}
