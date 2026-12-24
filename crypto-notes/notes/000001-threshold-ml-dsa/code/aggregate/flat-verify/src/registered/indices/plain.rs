//! The sums over set indices from the two tables of eq.
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;

/// The sum over slots j of eq(slot, j) eq(index, i_j) over F: the weights of the slots, moved to their indices.
/// `indices` lists i_j for each slot j. It has at most 2^n entries, each below 2^n, for points of n coordinates.
pub fn ring(slot: &[F], index: &[F], indices: &[usize]) -> F {
    let (of_slots, of_indices) = (fq::eq_table(slot), fq::eq_table(index));
    let mut sum = F::ZERO;
    for j in 0..indices.len() {
        sum = sum + of_slots[j] * of_indices[indices[j]]
    }
    sum
}
/// The same sum over F'.
pub fn digest(slot: &[Fp], index: &[Fp], indices: &[usize]) -> Fp {
    let (of_slots, of_indices) = (fp::eq_table(slot), fp::eq_table(index));
    let mut sum = Fp::ZERO;
    for j in 0..indices.len() {
        sum = sum + of_slots[j] * of_indices[indices[j]]
    }
    sum
}
