//! Tests of the sums over slots that weigh each slot's index by eq, over `F` and `F'`.

use super::*;
use crate::fp;
use crate::fq;
use alloc::vec::Vec;
use core::array::from_fn;
use core::fmt::Debug;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Sub;

/// What these tests use of either field.
trait Field: Copy + Debug + PartialEq + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> {
    const MODULUS: u64;
    fn of(coordinate: impl Fn(usize) -> u64) -> Self;
    fn table(point: &[Self]) -> Vec<Self>;
}
impl Field for F {
    const MODULUS: u64 = fq::Q as u64;
    fn of(coordinate: impl Fn(usize) -> u64) -> Self {
        F(from_fn(|t| (coordinate(t) % Self::MODULUS) as u32))
    }
    fn table(point: &[Self]) -> Vec<Self> {
        fq::eq_table(point)
    }
}
impl Field for Fp {
    const MODULUS: u64 = fp::P;
    fn of(coordinate: impl Fn(usize) -> u64) -> Self {
        Fp(from_fn(|t| coordinate(t) % Self::MODULUS))
    }
    fn table(point: &[Self]) -> Vec<Self> {
        fp::eq_table(point)
    }
}
/// A sum over indices.
type Moved<T> = fn(&[T], &[T], &[usize]) -> T;
/// The forms of the sum over F that this build holds.
fn rings() -> Vec<Moved<F>> {
    #[cfg(feature = "vector")]
    return alloc::vec![plain::ring, quick::ring::<crate::words::Plain>, ring];
    #[cfg(not(feature = "vector"))]
    alloc::vec![ring]
}
/// The same over F'.
fn digests() -> Vec<Moved<Fp>> {
    #[cfg(feature = "vector")]
    return alloc::vec![plain::digest, quick::digest::<crate::words::Plain>, digest];
    #[cfg(not(feature = "vector"))]
    alloc::vec![digest]
}
/// Mixes a counter into 56 pseudorandom bits.
fn mix(x: u64) -> u64 {
    let z = (x + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (z ^ z >> 29).wrapping_mul(0xbf58_476d_1ce4_e5b9) >> 8
}
/// A pseudorandom point of `n` coordinates, drawn from a seed.
fn point<T: Field>(seed: u64, n: usize) -> Vec<T> {
    (0..n).map(|k| T::of(|t| mix(seed << 16 | (16 * k + t) as u64))).collect()
}
/// The product of the factors of eq, bit by bit.
fn eq<T: Field>(point: &[T], j: usize) -> T {
    let one = T::of(|t| (t == 0).into());
    let factor = |(k, x): (usize, &T)| if j >> k & 1 == 1 { *x } else { one - *x };
    point.iter().enumerate().map(factor).fold(one, T::mul)
}
/// Compares a sum over indices with the sum from a table of the slots and products for the indices.
fn sums_meet_the_tables<T: Field>(n: usize, forms: &[Moved<T>]) {
    let (slot, index) = (point::<T>(1, n), point::<T>(2, n));
    let (of_slots, all) = (T::table(&slot), 1usize << n);
    let of_indices: Vec<T> = (0..all).map(|i| eq(&index, i)).collect();
    let direct = |indices: &[usize]| {
        let terms = indices.iter().zip(&of_slots).map(|(i, w)| of_indices[*i] * *w);
        terms.fold(T::of(|_| 0), T::add)
    };
    let some = |of: u64, keep: u64| (0..all).filter(move |i| mix(*i as u64) % of < keep);
    let lists: [Vec<usize>; 9] = [
        (0..all).collect(),
        (1..all).collect(),
        (0..all - 1).collect(),
        (all - 1..all).collect(),
        (0..1).collect(),
        (all / 2 - 1..all / 2 + 35.min(all / 2)).collect(),
        some(3, 2).collect(),
        some(16, 1).collect(),
        some(64, 63).collect(),
    ];
    for (indices, moved) in lists.iter().flat_map(|l| forms.iter().map(move |f| (l, f))) {
        assert_eq!(moved(&slot, &index, indices), direct(indices));
        assert_ne!(moved(&slot, &index, &indices[1..]), direct(indices))
    }
}
#[test]
fn sums_over_slots_meet_the_tables() {
    for n in [5, 6, 8, 10, 12, 14, 15] {
        let (ring, digest, all) = (point::<F>(1, n), point::<Fp>(2, n), 1usize << n);
        let (of_ring, of_digest) = (fq::eq_table(&ring), fp::eq_table(&digest));
        for s in [0, 1, 2, 7, all / 2 - 1, all / 2, all / 2 + 5, all - 1, all] {
            assert_eq!(below(&ring, s), of_ring[..s].iter().fold(F::ZERO, |a, b| a + *b));
            assert_eq!(eq_at(&digest, s), of_digest.get(s).copied().unwrap_or(Fp::ZERO))
        }
    }
}
/// The point whose `n` coordinates are the bits of `x`, lowest first.
fn corner<T: Field>(x: usize, n: usize) -> Vec<T> {
    (0..n).map(|b| T::of(|t| (t == 0 && x >> b & 1 == 1).into())).collect()
}
#[test]
fn sums_at_corners_pick_one_slot() {
    let indices: Vec<usize> = (0..1 << 10).filter(|i| mix(*i as u64) % 3 < 2).collect();
    for (j, i) in [(0, indices[0]), (7, indices[7]), (indices.len() - 1, indices[indices.len() - 1])] {
        let on_f = |index: usize| ring(&corner(j, 10), &corner(index, 10), &indices);
        let on_fp = |index: usize| digest(&corner(j, 10), &corner(index, 10), &indices);
        assert_eq!((on_f(i), on_fp(i)), (F::ONE, Fp::ONE));
        assert_eq!((on_f(i ^ 1), on_fp(i ^ 1)), (F::ZERO, Fp::ZERO))
    }
}
/// Checks a sum over indices at coordinates near the modulus, where the products are largest.
fn largest_entries<T: Field>(moved: Moved<T>) {
    let (m, scalar) = (T::MODULUS, |x: u64| T::of(|t| if t == 0 { x } else { 0 }));
    let (half, top) = (scalar(m.div_ceil(2)), T::of(|_| m - 1));
    for n in [5usize, 6, 8, 10, 12, 14, 15] {
        let b = n.div_ceil(3);
        let (mut slot, mut index) = (alloc::vec![half; n], alloc::vec![half; n]);
        index[0] = top * scalar(1 << (2 * b - 1));
        index[n - 1] = top * scalar(1 << (n - b - 1));
        slot[n - 1] = scalar(1) - index[n - 1];
        let indices: Vec<usize> = (1 << (n - 1)..1 << n).filter(|i| i % 2 == 1).collect();
        let want = |count: usize| scalar(count as u64) * top * top * top;
        assert_eq!(moved(&slot, &index, &indices), want(indices.len()), "{n}");
        assert_ne!(want(indices.len()), want(indices.len() - 1))
    }
}
#[test]
fn sums_over_indices_hold_at_the_largest_entries() {
    rings().into_iter().for_each(largest_entries);
    digests().into_iter().for_each(largest_entries)
}
/// Checks the count of runs and their largest word for products over up to `2^15` indices.
#[cfg(feature = "vector")]
#[test]
fn runs_keep_their_bounds() {
    use crate::words::Plain;
    use crate::words::Words;
    let ones = |p: &[u8]| alloc::vec![[Plain::splat(1)]; 1 << (p.len() - 3)];
    let bounds = |first: usize| {
        let indices: Vec<usize> = (first..1 << 15).collect();
        let runs = quick::products(&[0; 15], &[0; 15], &indices, ones);
        let longest = runs.iter().flat_map(|x| x[0][0].words()).max();
        (runs.len(), longest.unwrap())
    };
    assert_eq!([bounds(0), bounds(1)], [(1 << 7, 1 << 5), (1 << 8, 31)])
}
#[test]
fn sums_over_indices_meet_plain_sums() {
    for n in [5, 6, 8, 10, 12, 14, 15] {
        sums_meet_the_tables(n, &rings());
        sums_meet_the_tables(n, &digests())
    }
}
