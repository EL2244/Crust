//! Sizes of a packed batch: the packed values of a unit and of all blocks, the groups of attempts that share
//! the slots of the noise and mask bits, the packed values of the rounding candidates' masks, and the counts
//! of sources, masks and products.
use crate::audit::candidates;
use crate::task::Kind;

/// Returns how many groups of `width` items hold `count` items.
fn per(count: usize, width: usize) -> usize {
    count.div_ceil(width)
}

/// The sizes of a packed batch of `attempts` attempts, with `k` secrets in each packed value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedSizes {
    /// The number of packed values that hold one unit of 256 coefficients, 256 divided by k and rounded up.
    pub c: usize,
    /// The groups of attempts for the noise and mask bits: slot h of group g serves attempt k g + h.
    pub groups: usize,
    /// 11 c K for K attempts, the packed values of the units of all blocks.
    pub polynomials: usize,
    /// 11 c times the number of rounding candidates, audited ones included: the packed values of the masks of
    /// all candidates.
    pub cx: usize,
    /// The working values whose squares are revealed to make signs and bits.
    pub signs: usize,
    /// The working masks.
    pub masks: usize,
    /// The length M of the packed check. It is the number of products of its first part, or the number of
    /// products of u' in its second part when that is larger. The second part has 2,816 products for each
    /// attempt, from 256 inner products of 11 terms.
    pub products: usize,
}

impl PackedSizes {
    pub fn new(attempts: usize, k: usize) -> Self {
        let (c, groups) = (per(256, k), per(attempts, k));
        let polynomials = 11 * c * attempts;
        let cx = 11 * c * candidates(Kind::Packed, attempts);
        let signs = 22 * polynomials + 764 * groups;
        let masks = 3 * polynomials + 1_929 * groups;
        let first = 82 * polynomials + 3_457 * groups + c + 1;
        let products = if first > 2_816 * attempts { first } else { 2_816 * attempts };
        Self { c, groups, polynomials, cx, signs, masks, products }
    }
}
