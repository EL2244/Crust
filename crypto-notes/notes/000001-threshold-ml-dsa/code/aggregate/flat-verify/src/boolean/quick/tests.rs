//! The sums on eight lanes equal the plain ones.
use super::super::plain;
use super::*;

fn elements(seed: u64, n: u64) -> Vec<E> {
    let word = |i: u64| (seed << 32 | i).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(i as u32);
    (0..n).map(|i| E(from_fn(|k| word(4 * i + k as u64 + 1)))).collect()
}

#[test]
fn the_twins_agree() {
    let (p, s) = (elements(1, 6), elements(2, 64));
    assert_eq!(correlate(&p, &s), plain::correlate(&p, &s));
    let point = elements(3, 39);
    for file in [crate::ext::slot_terms(&()), crate::ext::slot_constants(&())] {
        assert_eq!(extension(file, &point), plain::extension(file, &point))
    }
    #[cfg(not(feature = "gf192"))]
    for s in [1, 43, 64] {
        let mu: Vec<[u8; 64]> = (0..s).map(|j| from_fn(|i| (31 * i + 7 * j * j + j) as u8)).collect();
        assert_eq!(mu_value(&mu, &p, &point[..4]), plain::mu_value(&mu, &p, &point[..4]))
    }
}
/// A cut or changed file gives a value and no panic.
#[test]
fn the_plain_extension_returns_on_each_file() {
    let (file, point) = (crate::ext::slot_constants(&()), elements(4, 20));
    for cut in [0, 3, 4, 100, 171, file.len() - 1] {
        plain::extension(&file[..cut], &point);
    }
    for at in (4..file.len()).step_by(37) {
        let mut other = file.to_vec();
        other[at] ^= 0xff;
        plain::extension(&other, &point);
    }
}
