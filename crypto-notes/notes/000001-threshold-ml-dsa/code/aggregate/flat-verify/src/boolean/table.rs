//! The tables `T` and `Kc` of the slot circuit, for the test that closes the Boolean half (moraine-flat.md,
//! section 5; aggregate-inner-proof.md, section 8). Each table is a reduced ordered decision diagram.
//! Equal parts of a table share one node, so an extension costs one product a node.
//! A diagram's file holds 32-bit little-endian integers: the count of levels, each level's coordinate and count
//! of nodes, the root, then each node's two children. Value 0 is zero, 1 is one, and node i is value i + 2.
//! A node's children lie on earlier levels.
use super::kernels::extension;
use crate::e::E;
use crate::e::eq_at;
use crate::ext::slot_constants;
use crate::ext::slot_terms;
use crate::joined;

/// Returns (1 + lambda) T~(row, column) + lambda eq(column, 0) Kc~(row), the right side of the test on `T` and `Kc`.
/// The row point (b', c, idx) has 20 coordinates, and the column point (pj, ps) has 19.
pub fn at(row: &[E], column: &[E], lambda: E) -> E {
    lambda.plus_one() * extension(slot_terms(&()), &joined(row, column))
        + lambda * eq_at(column, 0) * extension(slot_constants(&()), row)
}
