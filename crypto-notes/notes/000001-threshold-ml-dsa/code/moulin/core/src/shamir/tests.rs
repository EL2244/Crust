use super::*;
use crate::clear::{fp, through};
use crate::field::{Fp, Fq, P};
use crate::hash::g;

#[test]
fn lagrange_has_the_figures_of_another_program() {
    let weights = |x| Vec::from_iter(lagrange(&[2, 5, 11].map(fp), fp(x)).iter().map(|w| w.value()));
    assert_eq!(weights(7), [1_220_486_685_582, 3_661_460_056_748, 11_594_623_513_032]);
    assert_eq!(weights(0), [12_204_866_855_825, 9_153_650_141_866, 11_594_623_513_032]);
    assert_eq!(weights(5), [0, 1, 0]);
}

#[test]
fn lagrange_gives_each_polynomial_of_lower_degree_than_the_count_of_points() {
    let polynomial = |degree: u64, x: Fp| (0..=degree).fold(Fp::ZERO, |y, c| y * x + fp(P - 1 - c * c));
    for count in [1, 2, 9, 64] {
        let points = Vec::from_iter((0..count).map(|i| fp(128 - 2 * i)));
        let at = |degree, x| {
            let values = Vec::from_iter(points.iter().map(|&point| polynomial(degree, point)));
            Fp::dot(&lagrange(&points, x), &values) == polynomial(degree, x)
        };
        assert!([0, 1, 127, P - 1].into_iter().all(|x| at(count - 1, fp(x))), "{count}");
        // Control: one degree more is missed.
        assert!(!at(count, Fp::ZERO), "{count}");
    }
}

/// Products of P - 1 by P - 1 are the largest, and a length may end inside a block of columns.
#[test]
fn mix_gives_each_weighted_sum_of_each_column_in_turn() {
    for (count, length) in [(1, 1), (2, 63), (3, 64), (17, 65), (127, 129)] {
        for largest in [false, true] {
            let value = |i: usize| if largest { -Fp::ONE } else { fp(i as u64 * 1_000_003 + 1).pow(5) };
            let rows = Vec::from_iter((0..count * length).map(value));
            let weights =
                Vec::from_iter((1..=3).map(|r| Vec::from_iter((0..count).map(|i| value(r * 777 + i)))));
            let plain = |g: usize, r: usize| {
                (0..count).fold(Fp::ZERO, |y, i| y + weights[r][i] * rows[length * i + g])
            };
            let mut given = vec![Fp::ZERO; 3 * length];
            mix(&rows, length, &weights, &mut given, [3, 1]);
            let due = (0..length).flat_map(|g| (0..3).map(move |r| plain(g, r)));
            assert!(given.iter().copied().eq(due), "{count} rows of {length}");
            // Control: another column has another sum.
            assert!(largest || length == 1 || given[0] != plain(1, 0));
        }
    }
}

/// Products of q - 1 by q - 1 are the largest in the other field.
#[test]
fn mix_serves_values_mod_q() {
    let (rows, weights) = (vec![-Fq::ONE; 127 * 70], vec![vec![-Fq::ONE; 127], vec![Fq::ONE; 3]]);
    let mut given = vec![Fq::ZERO; 140];
    mix(&rows, 70, &weights, &mut given, [2, 1]);
    // Control: a shorter list of weights reads the first rows alone.
    assert_eq!(given, [Fq::small(127), Fq::small(-3)].repeat(70));
}

/// The strides lay the sums by column or by list, and a place past the end of the buffer takes none.
#[test]
fn mix_lays_its_sums_by_the_strides_it_is_given() {
    let (rows, weights) =
        (Vec::from_iter((1..=12).map(fp)), vec![vec![Fp::ONE; 3], vec![Fp::ONE, Fp::ZERO, fp(2)]]);
    let (mut by_column, mut by_list) = (vec![Fp::ZERO; 8], vec![Fp::ZERO; 8]);
    mix(&rows, 4, &weights, &mut by_column, [2, 1]);
    mix(&rows, 4, &weights, &mut by_list, [1, 4]);
    let sums = [[15, 19], [18, 22], [21, 25], [24, 28]].map(|pair| pair.map(fp));
    assert!(
        (0..4)
            .all(|g| (0..2).all(|r| by_column[2 * g + r] == sums[g][r] && by_list[4 * r + g] == sums[g][r]))
    );
    // Control: a shorter buffer keeps the first places alone, and past them writes nothing.
    let mut short = vec![-Fp::ONE; 5];
    mix(&rows, 4, &weights, &mut short, [2, 1]);
    assert_eq!(short[..], by_column[..5]);
}

fn sets() -> Vec<(Vec<u8>, usize)> {
    let scattered = Vec::from_iter((1..=19).map(|i| 6 * i + 7));
    let all = Vec::from_iter(1..=128);
    vec![(vec![1, 2, 3], 1), (vec![4, 128], 1), (vec![2, 3, 5, 7, 8, 11], 2), (scattered, 8), (all, 63)]
}

/// The coefficients of this many polynomials of a degree, polynomial by polynomial, and their rows of values at the
/// parties.
fn drawn<F: Scalar>(parties: &[u8], degree: usize, count: usize) -> (Vec<F>, Vec<F>) {
    let coefficients = g("test", &[parties, &[degree as u8]]).values::<F>(count * (degree + 1)).to_vec();
    let at =
        |x: F| coefficients.chunks(degree + 1).map(move |c| c.iter().rev().fold(F::ZERO, |y, &c| y * x + c));
    let rows = numbers(parties).into_iter().flat_map(at).collect();
    (coefficients, rows)
}

fn opens_what_fits<F: Scalar + core::fmt::Debug>() {
    for (parties, f) in sets() {
        let (zero, all) = (Fit::<F>::at_zero(&parties, f), Fit::<F>::coefficients(&parties, f));
        for count in [0, 1, 64, 65] {
            let (coefficients, rows) = drawn::<F>(&parties, f, count);
            let constants = Vec::from_iter(coefficients.iter().copied().step_by(f + 1));
            assert_eq!([zero.open(&rows), all.open(&rows)], [Some(constants), Some(coefficients)], "f = {f}");
        }
        let higher = drawn::<F>(&parties, f + 1, 3).1;
        assert_eq!([zero.read(&higher).1, all.read(&higher).1], [(parties.len() > f + 1).then_some(0); 2]);
    }
}

#[test]
fn fit_opens_the_value_at_0_or_the_coefficients_of_points_that_fit() {
    opens_what_fits::<Fp>();
    opens_what_fits::<Fq>();
}

fn finds_each_false_point<F: Scalar>() {
    for (parties, f) in sets().into_iter().filter(|(parties, f)| parties.len() > f + 1) {
        let (fits, rows) =
            ([Fit::<F>::at_zero(&parties, f), Fit::coefficients(&parties, f)], drawn::<F>(&parties, f, 70).1);
        for (party, column) in (0..parties.len()).flat_map(|party| [(party, 0), (party, 63), (party, 69)]) {
            let mut told = rows.clone();
            told[70 * party + column] = told[70 * party + column] + F::ONE;
            // A later misfit does not hide the first.
            told[69] = told[69] + F::small((column < 69).into());
            assert!(fits.iter().all(|fit| fit.read(&told).1 == Some(column) && fit.open(&told).is_none()));
        }
        assert!(fits.iter().all(|fit| fit.read(&rows).1.is_none()));
    }
}

#[test]
fn fit_names_the_first_column_with_a_false_point_at_any_party() {
    finds_each_false_point::<Fp>();
    finds_each_false_point::<Fq>();
}

fn refuses_points_that_cancel<F: Scalar>() {
    let parties = [1, 2, 3, 4, 5, 6];
    let (fit, rows) = (Fit::<F>::at_zero(&parties, 2), drawn::<F>(&parties, 2, 1).1);
    let moved = |moves: &[(usize, F)]| {
        let mut told = rows.clone();
        moves.iter().for_each(|&(party, by)| told[party] = told[party] + by);
        fit.open(&told)
    };
    let (range, over_all) = (|| (-4..=4).map(F::small), lagrange(&numbers::<F>(&parties), F::ZERO));
    for [a, b, c] in (0..216).map(|n| [n / 36, n / 6 % 6, n % 6]).filter(|[a, b, c]| a < b && b < c) {
        for (x, y, z) in range().flat_map(|x| range().flat_map(move |y| range().map(move |z| (x, y, z)))) {
            assert!(moved(&[(a, x), (b, y), (c, z)]).is_some() == ([x, y, z] == [F::ZERO; 3]), "{a} {b} {c}");
        }
        assert!(moved(&[(a, over_all[b]), (b, -over_all[a])]).is_none(), "{a} {b}");
    }
    // Control: four points can move onto another polynomial, here by (X - 1)(X - 2).
    let onto = [(2, 2), (3, 6), (4, 12), (5, 20)].map(|(party, by)| (party, F::small(by)));
    assert!(moved(&onto) == moved(&[]).map(|value| vec![value[0] + F::small(2)]));
}

#[test]
fn fit_refuses_false_points_that_cancel() {
    refuses_points_that_cancel::<Fp>();
    refuses_points_that_cancel::<Fq>();
}

#[test]
fn symbols_have_the_figures_of_another_program() {
    let values = Vec::from_iter((0..12).map(|i| fp(i * i + 7)));
    let apart = [67, 190, 439, 814, 130, 373, 850, 1_561, 181_255, 527_248, 1_170_475, 2_110_936].map(fp);
    assert_eq!(symbols(&values, &[2, 3, 128], 2)[..], apart);
    // Zeros fill the last group. Control: a value other than 0 there moves its symbols.
    let (short, mut filled) = (symbols(&values[..10], &[2, 3, 128], 2), values.clone());
    filled[10..].fill(Fp::ZERO);
    assert!(
        short[..] == symbols(&filled, &[2, 3, 128], 2)[..]
            && short[3] != apart[3]
            && short[..3] == apart[..3]
    );
    assert_eq!([0, 1, 3, 4].map(|count| groups(count, 2)), [0, 1, 1, 2]);
}

fn gives_back<F: Scalar>() {
    for (parties, f) in sets() {
        let (count, m) = (100, parties.len());
        let (coefficients, points) = drawn::<F>(&parties, f, count);
        let sent = Vec::from_iter(points.chunks(count).map(|own| symbols(own, &parties, f)));
        let width = groups(count, f);
        let got =
            |j: usize| Vec::from_iter(sent.iter().flat_map(|rows| rows[width * j..width * (j + 1)].to_vec()));
        let listed = Vec::from_iter(
            (0..m).flat_map(|j| Fit::at_zero(&parties, f).open(&got(j)).expect("the points fit")),
        );
        let opened = Fit::coefficients(&parties, f).open(&listed).expect("the symbols fit");
        assert!(opened[..count].iter().eq(coefficients.iter().step_by(f + 1)), "f = {f}");
        assert!(opened[count..].iter().all(|&x| x == F::ZERO), "the fill opens as zeros");
        // Control: the symbols of one party alone are not the values.
        let nodes =
            Vec::from_iter(numbers::<F>(&parties).into_iter().zip(listed.iter().copied().step_by(width)));
        assert!(through(&nodes[..=f], F::ZERO) == opened[0] && listed[0] != opened[0]);
    }
}

#[test]
fn symbols_and_their_list_give_back_a_long_vector() {
    gives_back::<Fp>();
    gives_back::<Fq>();
}

/// No party stands at 0, where the values lie.
#[test]
fn each_party_stands_at_the_point_of_its_number() {
    let parties = Vec::from_iter(1..=128);
    assert!(numbers::<Fp>(&parties).iter().map(|x| x.value()).eq(1..=128));
    assert!(numbers::<Fq>(&parties).iter().map(|x| x.value()).eq(1..=128));
}

#[test]
#[should_panic(expected = "each party has one row")]
fn fit_takes_no_rows_of_unequal_lengths() {
    Fit::at_zero(&[1, 2, 3], 1).read(&[Fp::ONE; 4]);
}

/// A vector that grows frees a block with its values.
#[test]
fn symbols_fill_the_room_that_they_take() {
    let rows = symbols(&[Fp::ONE; 7], &[1, 2, 3, 4, 5], 2);
    assert_eq!((rows.len(), rows.capacity()), (15, 15));
}
