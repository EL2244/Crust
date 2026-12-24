//! The shapes of the ring proofs. shapes.py computes the bits of their rounds.
use prover::region::Region;
use prover::shape::Shape;

/// The numbers of the two tables.
pub const LINK_TABLE: usize = 0;
pub const ROW_TABLE: usize = 1;
fn shape(r: &Region, copies: usize, table: usize, w: &[u64]) -> Shape {
    Shape { ring: Some(r.ring(copies.ilog2() as usize, table)), ..Shape::from_words(w) }
}
/// For one or two links.
pub fn link(r: &Region, keys: usize) -> Shape {
    let w: &[u64] = match keys {
        1 => &[8, 52, 1, 2, 0, 1, 8 << 32 | 100, 2, 6, 11, 36, 16, 3, 10, 17, 18, 21, 167, 2],
        2 => &[9, 52, 1, 2, 0, 1, 9 << 32 | 200, 2, 6, 11, 41, 16, 3, 11, 17, 18, 38, 334, 3],
        _ => panic!("no shape"),
    };
    shape(r, keys, LINK_TABLE, w)
}
/// For 1, 2, 4 or 32 rows.
pub fn rows(r: &Region, n: usize) -> Shape {
    let w: &[u64] = match n {
        1 => &[8, 52, 1, 2, 0, 1, 10 << 32 | 120, 2, 6, 11, 37, 18, 3, 10, 18, 14, 24, 196, 3],
        2 => &[9, 52, 1, 2, 0, 1, 11 << 32 | 120, 2, 6, 11, 42, 18, 4, 11, 16, 16, 27, 216, 3],
        4 => &[10, 52, 1, 2, 0, 1, 12 << 32 | 240, 2, 6, 12, 42, 18, 4, 11, 18, 16, 43, 423, 4],
        32 => &[13, 52, 1, 2, 0, 1, 13 << 32 | 944, 2, 6, 13, 58, 18, 5, 11, 23, 18, 123, 1517, 4],
        _ => panic!("no shape"),
    };
    shape(r, n, ROW_TABLE, w)
}
