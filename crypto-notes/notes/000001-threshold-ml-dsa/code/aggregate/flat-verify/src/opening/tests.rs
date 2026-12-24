//! The two forms of the opening's sums give equal values.
use super::*;

fn words(seed: u64, n: usize) -> Vec<u64> {
    let mix = |i: u64| (seed << 32 | i).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (0..n as u64).map(|i| (mix(i) ^ mix(i) >> 29).wrapping_mul(0xbf58_476d_1ce4_e5b9)).collect()
}
fn list(seed: u64, n: usize) -> Vec<E> {
    elements(&words(seed, E::WORDS * n), 0, n)
}

#[test]
fn the_sums_agree() {
    for n in [1, 7, 8, 9, 23] {
        let seed = 10 * n as u64;
        let switch = [list(seed, 1)[0], list(seed + 1, 1)[0]];
        let (slices, rho, p) = (list(seed + 2, 64), list(seed + 3, n), list(seed + 4, n));
        assert_eq!(plain::switch_claim(&switch, &slices), quick::switch_claim(&switch, &slices));
        assert_eq!(plain::switch_weight(&switch, &rho, &p), quick::switch_weight(&switch, &rho, &p));
        let rows = words(seed + 5, 5 * n);
        assert_eq!(plain::fold_words(&rows, 5, &p), quick::fold_words(&rows, 5, &p));
        let at: Vec<u32> = rows.iter().map(|x| *x as u32).collect();
        assert_eq!(plain::row_weights(&at, &p), quick::row_weights(&at, &p))
    }
}
