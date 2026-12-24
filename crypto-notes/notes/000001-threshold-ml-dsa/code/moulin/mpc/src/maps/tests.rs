use super::*;
use crate::testing::tape;

fn dot(a: &[Fp], b: &[Fp]) -> Fp {
    a.iter().zip(b).fold(Fp::ZERO, |sum, (&a, &b)| sum + a * b)
}

#[test]
fn each_transpose_is_the_adjoint() {
    let mut stream = tape("maps");
    for (map, len) in [(Map::Ntt, 512), (Map::InverseNtt, 512), (Map::Hadamard, ORDER), (Map::OneHot, SETS)] {
        let [x, y]: [Vec<Fp>; 2] = [0, 1].map(|_| (0..len).map(|_| stream.value()).collect());
        let (mut ax, mut ty, mut ay) = (x.clone(), y.clone(), y.clone());
        map.apply(&mut ax);
        map.transpose(&mut ty);
        map.apply(&mut ay);
        assert!(dot(&ax, &y) == dot(&x, &ty), "{map:?}");
        assert!(dot(&ax, &y) != dot(&x, &ay), "{map:?} is not symmetric");
    }
}

#[test]
fn the_mixing_is_the_shared_one() {
    let mut stream = tape("mix");
    let mut x: Vec<Fp> = (0..ORDER).map(|_| stream.value()).collect();
    let mut y = x.clone();
    Map::Hadamard.apply(&mut x);
    moulin_core::hadamard::on_blocks(&mut y);
    assert!(x == y);
}

#[test]
fn one_hot_marks_the_number_that_the_bits_read() {
    for j in 0..SETS {
        let mut x: Vec<Fp> = (0..SETS).map(|set| Fp::from_i64((set & !j == 0) as i64)).collect();
        Map::OneHot.apply(&mut x);
        assert!((0..SETS).all(|i| x[i] == Fp::from_i64((i == j) as i64)));
    }
}
