//! The values that key generation's program draws from the engine, and where they lie (specs/graupel-keygen.md
//! section 4, Rows).
use crate::placement::{Needs, Placement, Region, Set, Square};

/// The masks of the long row: 222,786 carry the secrets and the two bits, and 34,188 are bare.
pub const LONG_MASKS: usize = 256_974;
/// The small rows, with three bare masks each; rows 4k to 4k + 3 (counting from 0) hold the coin omega_(k + 1).
pub const SMALL_ROWS: usize = 16;
/// Twins whose two masks' product the engine gives: those of the products g_j ok and of a.
pub const PRODUCT_TWINS: usize = 153_728;
/// Twins of trits: a source and the mask of its square.
pub const TRIT_TWINS: usize = 5_632;
/// Twins of the signs that BySign multiplies by: a source, whose square opens, and a mask whose product with it the
/// engine gives.
pub const BY_SIGN_TWINS: usize = 184_320;
/// Free values: the sources of the other signs, whose squares open.
pub const SIGN_SOURCES: usize = 163_464;
/// Free values: the masks of squares, whose squares stay hidden.
pub const SQUARE_MASKS: usize = 183_945;

/// The region of twins of products.
pub const PRODUCTS: usize = 0;
/// The region of twins of trits.
pub const TRITS: usize = 1;
/// The region of twins of BySign.
pub const BY_SIGNS: usize = 2;
/// The region of free sources of signs.
pub const SOURCES: usize = 0;
/// The region of free masks of squares.
pub const SQUARES: usize = 1;

/// The set of the long row.
pub const LONG: usize = 0;
/// The set of the small rows.
pub const SMALL: usize = 1;

/// What key generation needs of the engine.
pub fn placement() -> Placement {
    Placement::new(Needs {
        masks: 3,
        sets: vec![Set { rows: 1, masks: LONG_MASKS }, Set { rows: SMALL_ROWS, masks: 3 }],
        twins: vec![
            Region { count: PRODUCT_TWINS, square: Square::Unasked },
            Region { count: TRIT_TWINS, square: Square::Held },
            Region { count: BY_SIGN_TWINS, square: Square::Opened },
        ],
        free: vec![
            Region { count: SIGN_SOURCES, square: Square::Opened },
            Region { count: SQUARE_MASKS, square: Square::Held },
        ],
        tosses: 3,
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_layout_has_the_specifications_size() {
        let placement = super::placement();
        let layout = placement.layout();
        assert_eq!((layout.ciphertexts(), layout.pairs()), (95, 108));
        // The largest row sum of the square of the matrix of pairs, which rule L1 caps at 24.
        let (n, mut b) = (95, vec![0; 95 * 95]);
        for p in 0..layout.pairs() {
            let [j, k] = layout.pair(p);
            b[n * j + k] += 1;
            b[n * k + j] += 1;
        }
        let degree = |j: usize| b[n * j..n * (j + 1)].iter().sum::<usize>();
        let row_sum = |i: usize| (0..n).map(|j| b[n * i + j] * degree(j)).sum::<usize>();
        assert_eq!((0..n).map(row_sum).max(), Some(9));
    }
}
