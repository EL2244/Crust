use moulin_core::hash::g;

use super::*;

fn random(name: &str, count: usize) -> Vec<Fp> {
    g("lines/test/transform", &[name.as_bytes()]).values(count).to_vec()
}

#[test]
fn products_of_slots_are_cyclic_convolutions() {
    for n in [2, 4, 8, 64, 256] {
        let (transform, x, y) = (Transform::new(n), random("x", n), random("y", n));
        let due =
            Vec::from_iter((0..n).map(|i| {
                (0..n).fold(Fp::ZERO, |sum, j| sum + x[j] * y[(n + i - j) % n]) * Fp::reduce(n as u64)
            }));
        let (mut a, mut b) = (x.clone(), y.clone());
        transform.forward(&mut a);
        transform.forward(&mut b);
        let mut product = Vec::from_iter(a.iter().zip(&b).map(|(&a, &b)| a * b));
        // Control: the slots are not yet the convolution.
        assert!(product != due);
        transform.backward(&mut product);
        assert!(product == due);
    }
}

#[test]
fn the_longest_transform_comes_back() {
    let (transform, x) = (Transform::new(LONGEST), random("long", LONGEST));
    let mut y = x.clone();
    transform.forward(&mut y);
    transform.backward(&mut y);
    assert!(x.iter().zip(&y).all(|(&x, &y)| x * Fp::reduce(LONGEST as u64) == y));
    assert!(Fp::reduce(7).is_non_residue());
}

#[test]
#[should_panic(expected = "P - 1 holds the length")]
fn a_longer_transform_is_refused() {
    Transform::new(2 * LONGEST);
}
