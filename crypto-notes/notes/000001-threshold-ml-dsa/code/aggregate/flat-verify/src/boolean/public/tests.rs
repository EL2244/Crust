//! Tests of the Boolean half's table `T` in the whole form's circuit and in the registered form's.
use super::*;
use alloc::vec::Vec;
use core::array::from_fn;

/// The two circuits' `T` differ only at unit 2's inputs 0 to 7, on words 6,496 to 6,503 and 8,176 to 8,183.
#[test]
fn the_registered_table_moves_eight_inputs() {
    let element = |i: u64| {
        E(from_fn(|k| (4 * i + k as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(i as u32)))
    };
    let point: Vec<E> = (0..40).map(element).collect();
    let (row, column, lambda) = (&point[..20], &point[20..39], point[39]);
    let term = |word: usize, l: usize, b: usize| {
        eq_at(row, b | (129 + 2 * l) << 6) * eq_at(column, (word + l) | b << 13)
    };
    let moved = |l: usize| (0..64).map(|b| term(8176, l, b) + term(6496, l, b)).sum::<E>();
    let want = table::at(row, column, lambda) + lambda.plus_one() * (0..8).map(moved).sum();
    assert_eq!(registered_at(row, column, lambda), want)
}
