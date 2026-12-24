use super::*;
use crate::field::Scalar;
use crate::ntt::tests::noise;

fn entry(row: usize, column: usize) -> i64 {
    let (i, j) = (row % SYLVESTER, column % SYLVESTER);
    pal(row / SYLVESTER, column / SYLVESTER) * if (i & j).count_ones() % 2 == 0 { 1 } else { -1 }
}

#[test]
fn pal_is_a_hadamard_matrix_of_order_44() {
    for a in 0..PALEY {
        for b in 0..PALEY {
            let dot: i64 = (0..PALEY).map(|k| pal(a, k) * pal(b, k)).sum();
            assert_eq!(dot, if a == b { PALEY as i64 } else { 0 }, "rows {a} and {b}");
        }
    }
    // The squares mod 43 are 21 of the 42 nonzero values, and -1 is none of them, since 43 is 3 mod 4.
    assert_eq!((1..FIELD).filter(|&x| square(x)).count(), 21);
    assert!(!square(FIELD - 1));
    // Control: the table with one sign turned is no longer Hadamard.
    let turned = |a: usize, b: usize| if (a, b) == (3, 7) { -pal(a, b) } else { pal(a, b) };
    assert!((0..PALEY).map(|k| turned(3, k) * turned(0, k)).sum::<i64>() != 0);
}

#[test]
fn mix_is_the_specified_matrix_on_plain_integers() {
    for column in [0, 1, 255, 256, 300, 5_000, ORDER - 1] {
        let mut x = vec![0i64; ORDER];
        x[column] = 1;
        mix(&mut x);
        assert!((0..ORDER).all(|row| x[row] == entry(row, column)), "column {column}");
    }
    // A dense vector of integers at the edges of the range meets some rows.
    let mut x: Vec<i64> =
        (0..ORDER as i64).map(|i| (i * 7_919 % 1_000) * if i % 3 == 0 { -1 } else { 1 }).collect();
    x[0] = (1 << 43) - 1;
    let mut y = x.clone();
    mix(&mut y);
    let by = |row: usize, turned: bool| -> i64 {
        x.iter().enumerate().map(|(k, x)| x * if turned { entry(k, row) } else { entry(row, k) }).sum()
    };
    assert!([0, 1, 255, 256, 300, 5_000, ORDER - 1].into_iter().all(|row| y[row] == by(row, false)));
    // Control: the transpose gives other values, since Pal is not symmetric.
    assert_ne!(y[300], by(300, true));
}

#[test]
fn the_mix_reduces_mod_p_at_the_edges() {
    let mut x = noise(31, 2 * ORDER);
    // Values that centre to the largest sizes of both signs.
    x[0] = Fp::reduce(Fp::MODULUS / 2);
    x[1] = Fp::reduce(Fp::MODULUS / 2 + 1);
    x[ORDER] = -Fp::ONE;
    let mut mx = x.clone();
    on_blocks(&mut mx);
    let row = |block: usize, g: usize| {
        (0..ORDER).fold(Fp::ZERO, |sum, k| sum + Fp::small(entry(g, k)) * x[ORDER * block + k])
    };
    for g in [0, 1, 255, 256, 300, 5_000, ORDER - 1] {
        // Control: each block is mixed apart.
        assert!([mx[g], mx[ORDER + g]] == [row(0, g), row(1, g)] && mx[g] != mx[ORDER + g], "row {g}");
    }
}

#[test]
fn the_mix_meets_the_check_figure_of_another_program() {
    let mut v: Vec<i64> = (0..ORDER as i64).map(|k| k * k + 1).collect();
    mix(&mut v);
    assert_eq!([v[0], v[1], v[256], v[11_263]], [476_320_030_208, -63_433_216, -33_149_026_304, 0]);
    // Control: the transpose gives other values.
    let turned = |g| (0..ORDER).map(|k| entry(k, g) * ((k * k) as i64 + 1)).sum::<i64>();
    assert_ne!([0, 1, 256, 11_263].map(turned), [476_320_030_208, -63_433_216, -33_149_026_304, 0]);
}
