use super::*;
use crate::testing::Rng;

/// Column i of the mixer's matrix.
fn column(i: usize) -> Vec<i64> {
    mix(&from_fn(|w| (0..COSET).map(|j| i64::from(w * COSET + j == i)).collect())).concat()
}

#[test]
fn the_mixer_has_entries_of_size_one_and_orthogonal_columns() {
    let columns = [0, 1, 300, COSET + 9, 2 * COSET + 2_777, 4 * COSET - 1].map(column);
    for (i, a) in columns.iter().enumerate() {
        assert!(a.iter().all(|x| x.abs() == 1));
        for b in &columns[..i] {
            assert_eq!(a.iter().zip(b).map(|(a, b)| a * b).sum::<i64>(), 0);
        }
    }
    let half = mix_two([&vec![1; COSET], &vec![0; COSET]]);
    assert!(half[0].iter().any(|x| x.abs() != 1), "control: a sum of columns has other entries");
}

/// One value of Mix after this many of its butterflies, as section 5 of the specification writes it.
fn written(t: [&[i64]; 2], stages: usize, wire: usize, m: usize, a: usize) -> i64 {
    const G: [[i64; 10]; 2] = [[1, 1, -1, 1, -1, 1, -1, -1, 1, 1], [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]];
    let first = |i: usize| {
        let ([t0, t1], back) = (t.map(|t| t[(10 * (m / 10) + (m + i) % 10) * 256 + a]), (10 - i) % 10);
        if wire == 0 { G[0][i] * t0 + G[1][i] * t1 } else { G[0][back] * t1 - G[1][back] * t0 }
    };
    let (m1, a1) = match stages {
        0 => return (0..10).map(first).sum(),
        1..8 => (m, 128 * (a / 128) + (a + (1 << (stages - 1))) % 128),
        8 => (m, a ^ 128),
        _ => ((m + 10) % 20, a),
    };
    written(t, stages - 1, 0, m, a) + [1, -1][wire] * written(t, stages - 1, 1, m1, a1)
}

#[test]
fn the_mixer_has_the_signs_of_the_specification() {
    let mut r = Rng(5);
    let wires: [Vec<i64>; 4] = from_fn(|_| (0..COSET).map(|_| r.below(1 << 30) as i64).collect());
    let mixed = mix(&wires);
    for at in (0..COSET).step_by(61) {
        let n = |first: usize, wire: usize| {
            written([&wires[first], &wires[first + 1]], 9, wire, at / 256, at % 256)
        };
        let want = [n(0, 0) + n(2, 0), n(0, 1) + n(2, 1), n(0, 0) - n(2, 0), n(0, 1) - n(2, 1)];
        assert_eq!(mixed.each_ref().map(|wire| wire[at]), want);
        assert_ne!(n(0, 0), written([&wires[1], &wires[0]], 9, 0, at / 256, at % 256), "control");
    }
}

#[test]
fn the_roots_have_their_orders_and_delta_is_a_root_of_minus_seven() {
    for (order, primes) in [(512, &[2][..]), (5, &[5]), (7, &[7]), (11, &[11])] {
        assert_eq!(power(root(order), order), [1, 0]);
        assert!(primes.iter().all(|p| power(root(order), order / p) != [1, 0]));
    }
    assert_eq!(times([0, 707], [0, 707]), [P - 7, 0]);
    // At each slot row, the sum of (-1)^k zeta_7^(3^k) is 707 theta.
    let delta =
        Vec::from_iter((0..DEGREE).map(|j| if j % ROW == 0 { 1 - 2 * (j / ROW / 10 % 2) as i64 } else { 0 }));
    assert!(Points::new().slots(&basis(), &delta).iter().all(|row| *row == [[0; ROW], [707; ROW]]));
}

/// Output i at a slot is linear in the seed, and reads each place of the slot's cycle in each seed row once.
#[test]
fn an_output_is_an_inner_product_over_its_cycle() {
    let points = Points::new();
    let mut vectors = vec![0; STREAMS * STREAM_LEN];
    vectors.iter_mut().step_by(STREAM_LEN).for_each(|h| *h = 1);
    // With all public values 1, an output is twice the sum of the first coordinates on the cycle.
    let value = |b: usize, row: usize, a: usize| ((b * 7 + row * 31 + a * a) % 769) as u32;
    let seed =
        (0..SEED_ROWS * SLOT_ROWS).map(|at| [from_fn(|a| value(at / 60, at % 60, a)), [5; ROW]]).collect();
    let residues = Model { points, seed }.residues(&vectors);
    for (row, a) in [(0, 0), (17, 127), (59, 128), (33, 255)] {
        let sum: u32 =
            (0..SEED_ROWS).flat_map(|b| (0..HALF).map(move |i| value(b, row, on_cycle(a, i)))).sum();
        assert!(residues.iter().all(|output| output[row * ROW + a] == 2 * sum % P));
        assert_ne!(residues[0][row * ROW + (a ^ HALF)], 2 * sum % P, "control: the other cycle");
    }
}
