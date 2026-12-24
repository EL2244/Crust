use super::*;

fn matrix() -> Projection {
    Projection::new(&[3; 64], &[Fp::ONE; 12])
}

#[test]
fn the_matrix_has_its_law_and_its_transpose() {
    let pi = matrix();
    let row = pi.row(77, MAIN);
    let count = |x: i16| row.iter().filter(|&&e| e == x).count() as f64 / MAIN as f64;
    assert!(
        (count(0) - 0.5).abs() < 0.01 && (count(1) - 0.25).abs() < 0.01 && (count(-1) - 0.25).abs() < 0.01
    );
    // <beta, Pi x> = <Pi^T beta, x>, in each form of the product. The control moves one value.
    let mut x = Vec::from_iter((0..MAIN as i64).map(|i| i * i % 4_001 - 2_000));
    let beta = Vec::from_iter((0..PROJECTION as u64).map(|k| k * k * 977 + 5));
    let back = pi.transposed(&beta, MAIN);
    let direct = |x: &[i64]| back.iter().zip(x).map(|(&a, &b)| a as i128 * b as i128).sum::<i128>();
    let weigh = |y: Vec<i128>| y.iter().zip(&beta).map(|(&a, &b)| a * b as i128).sum::<i128>();
    assert_eq!(weigh(pi.of_errors(&Vec::from_iter(x.iter().map(|&v| v as i16)))), direct(&x));
    assert_eq!(weigh(pi.of_integers(&Vec::from_iter(x.iter().map(|&v| v as i128)))), direct(&x));
    let values = pi.of_values(&Vec::from_iter(x.iter().map(|&v| Fp::from_i64(v))));
    let projected = weigh(Vec::from_iter(values.iter().map(|v| v.centred() as i128)));
    assert_eq!(projected, direct(&x));
    x[9] += 1;
    assert_ne!(projected, direct(&x));
}

#[test]
fn each_cap_holds_at_its_edge() {
    // With one value alone, the cap is the root of 88 T bd^2 / 128.
    let edge = |squared: u128, t: u128| (88 * t * squared / 128).isqrt() as i128;
    for t in [2, 128] {
        for (group, bd) in [(0, 42_193u128), (50, 42_193), (51, 2_665_511), (53, 2_665_511)] {
            let mut projected = vec![0; ALL_GROUPS * PROJECTION];
            projected[group * PROJECTION + 7] = -edge(bd * bd, t);
            assert!(groups_short(&projected, t as usize));
            projected[group * PROJECTION + 7] -= 1;
            assert!(!groups_short(&projected, t as usize));
        }
        let mut projected = vec![0; ALL_GROUPS * PROJECTION];
        projected[GROUPS * PROJECTION] = edge(1 << 75, t);
        assert!(groups_short(&projected, t as usize));
        projected[GROUPS * PROJECTION] += 1;
        assert!(!groups_short(&projected, t as usize));
        let one = |x: i128| [Fp::from_i64(-x as i64)];
        assert!(
            masks_short(&one(edge(1 << 63, t)), t as usize)
                && !masks_short(&one(edge(1 << 63, t) + 1), t as usize)
        );
        assert!(
            gamma_near(&one(edge(1 << 69, t)), t as usize)
                && !gamma_near(&one(edge(1 << 69, t) + 1), t as usize)
        );
    }
}

#[test]
fn an_uploader_sends_no_value_past_its_width() {
    let (mut sums, mut masks) = (vec![0; ALL_GROUPS * PROJECTION], vec![0; (ALL_GROUPS + 1) * PROJECTION]);
    for (group, bits) in [(0, 16), (51, 22), (54, 38)] {
        for (inside, step) in [((1 << (bits - 1)) - 1, 1), (-(1 << (bits - 1)), -1)] {
            sums[group * PROJECTION] = inside;
            assert_eq!(
                masked(&sums, &masks).unwrap()[group * PROJECTION] as i128,
                inside + (1 << (bits - 1))
            );
            masks[group * PROJECTION] = step;
            assert!(masked(&sums, &masks).is_none());
            (sums[group * PROJECTION], masks[group * PROJECTION]) = (0, 0);
        }
    }
    // Two values past their width do not cancel.
    sums[..2].fill(1 << 15);
    assert!(masked(&sums, &masks).is_none());
    sums[..2].fill(0);
    masks[ALL_GROUPS * PROJECTION + 1] = 3;
    assert_eq!(masked(&sums, &masks).unwrap()[GROUPS * PROJECTION + 1], (1 << 37) + (3 << 16));
}
