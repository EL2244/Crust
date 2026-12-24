//! Tests of the modular butterflies and folds that encode tree 0's columns modulo q and p.

use super::*;
use crate::words::Plain;

fn products_stay_below_three_moduli<const M: u64>() {
    let mut most = 0;
    for i in 0..1 << 16 {
        let w = if i < 8 { [i, M - 1 - i][i as usize % 2] } else { pow::<M>(base(M), i) };
        let f = Factor::new::<M>(w);
        let exact = ((w as u128) << 52) / M as u128;
        assert!((exact - f.1 as u128) < 2);
        let b: [u64; 8] = from_fn(|k| LOW - (k as u64 * i) % M);
        let (t, _) = butterfly::<Plain, M>(Plain::splat(0), Plain::load(&b), f.splat());
        for (t, b) in t.words().into_iter().zip(b) {
            assert_eq!((t & LOW) % M, (b as u128 * w as u128 % M as u128) as u64);
            most = most.max(t & LOW)
        }
    }
    assert!((2 * M..3 * M).contains(&most))
}
fn the_longest_fold_fits<W: Words, const M: u64>() {
    let mut w = vec![[Factor::new::<M>(M - 1)]; 1024];
    w[0] = [Factor::new::<M>(1)];
    let offset = 3 * M * LOG_COSET as u64;
    for terms in [32, 33, 64, 1023, 1024] {
        let [[sum, _]] = fold::<W, M, 1>(|_| [W::splat(M - 1); 2], &w[..terms]);
        let sum = (sum.words()[7] & LOW) - offset;
        assert_eq!(sum % M, terms as u64 - 2);
        assert!(sum < (1 << 51) + (1 << 43))
    }
}
/// A fold of zeros leaves exactly its offset, 39 times the modulus.
#[test]
fn the_offset_is_exact() {
    fn offset<const M: u64>() -> u64 {
        let w = [[Factor::new::<M>(1)]];
        fold::<Best, M, 1>(|_| [Best::splat(0); 2], &w)[0][1].words()[7] & LOW
    }
    assert_eq!((offset::<Q>(), offset::<P>()), (39 * Q, 39 * P))
}
#[test]
fn folds_keep_their_bounds() {
    the_longest_fold_fits::<Plain, Q>();
    the_longest_fold_fits::<Plain, P>();
    the_longest_fold_fits::<Best, Q>();
    the_longest_fold_fits::<Best, P>();
}
#[test]
fn products_keep_their_bounds() {
    products_stay_below_three_moduli::<Q>();
    products_stay_below_three_moduli::<P>();
    assert!((1 << 51) + (1 << 43) + 6 * P * LOG_COSET as u64 <= LOW);
}
/// Both forms give one list of digests on cosets with values and on the coset of zeros.
#[test]
fn the_plain_form_gives_the_same_digests() {
    use crate::registered::columns::plain;
    let start = crate::transcript::list_start(&[5; 8]);
    for n in [6, 8] {
        let value = |c: usize, index: usize, l: usize| {
            let x = ((c << 16 | index << 6 | l) as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            (x ^ x >> 29) % if c < RING_COLUMNS { Q } else { P }
        };
        let packed = Columns::from_values(n, value, &crate::Serial);
        let listed = plain::Columns::from_values(n, value, &crate::Serial);
        for k in [0, 511, COSETS - 1, COSETS] {
            let digests = super::super::plain::coset_digests(&start, &listed, k);
            assert!(digests == block_digests::<Best, Wide, 1>(&start, &packed, k..k + 1), "{n} {k}")
        }
    }
}
