use super::*;
use crate::upload::tests::table_of;

#[test]
fn the_claims_and_groups_have_the_specifications_counts() {
    let all = claims();
    let sum = |keep: &dyn Fn(&Claim) -> bool| {
        let kept = Vec::from_iter(all.iter().filter(|c| keep(c)));
        (kept.len(), kept.iter().map(|c| c.digits).sum::<usize>())
    };
    assert_eq!(sum(&|c| !c.on_shares && c.prime != Q), (182, 3_194));
    assert_eq!(sum(&|c| c.prime == Q), (6, 90));
    assert_eq!(sum(&|c| c.on_shares), (60, 1_080));
    assert_eq!(sum(&|_| true).1, DIGITS);
    let mut filled = vec![0; GROUPS];
    groups().iter().zip(rows_in_order()).for_each(|(group, row)| filled[group[0]] += row.count);
    assert!(filled.iter().all(|&count| count == MAIN));
}

#[test]
fn digit_sums_join_to_the_weighted_sum() {
    // Weights at the ends of the range and between them, on short values. The control moves one value.
    for claim in [claims()[0], claims()[45], claims()[140], claims()[185]] {
        let p = claim.prime;
        let mut weights = vec![0, 1, p - 1, p / 2, p / 2 + 1];
        weights.extend((1..2_000).map(|i| i * i * 7_919 % p));
        let mut values = Vec::from_iter((0..weights.len() as i64).map(|i| i * 37 % 1_001 - 500));
        let fields = Vec::from_iter(values.iter().map(|&v| Fp::from_i64(v)));
        let sums = digit_sums(claim, &weights, &fields);
        let direct = |values: &[i64]| dot(&weights, &reduced(values, p), p);
        assert_eq!(joined(claim, &sums), direct(&values));
        values[3] += 1;
        assert_ne!(joined(claim, &sums), direct(&values));
        // The factors of a MAC check weigh the same digits.
        let forms =
            Vec::from_iter((0..claim.digits as i64).map(|k| F3([5 + k, 7 * k, -k].map(Fp::from_i64))));
        let mut factors = vec![F3::ZERO; weights.len()];
        add_factors(claim, &weights, &forms, &mut factors);
        let by_mask = factors.iter().zip(&fields).fold(F3::ZERO, |x, (f, &v)| x + f.scale(v));
        assert!(by_mask == forms.iter().zip(&sums).fold(F3::ZERO, |x, (f, &j)| x + f.scale(j)));
    }
}

#[test]
fn digit_sums_must_be_short_and_meet_their_totals() {
    let (all, mut sums) = (claims(), vec![Fp::ZERO; DIGITS]);
    let mut totals = vec![0; all.len()];
    assert!(digit_sums_hold(&sums, &totals, 2));
    // The cap, on a claim with no total.
    let edge = (366u128 << 70).isqrt() as i64;
    sums[DIGITS - 1] = Fp::from_i64(-edge);
    assert!(digit_sums_hold(&sums, &totals, 2));
    sums[DIGITS - 1] = Fp::from_i64(-edge - 1);
    assert!(!digit_sums_hold(&sums, &totals, 2) && digit_sums_hold(&sums, &totals, 3));
    // The total, on the last claim that has one.
    sums[DIGITS - 1] = Fp::ZERO;
    sums[3_194 + 75 + 2] = -Fp::ONE;
    assert!(!digit_sums_hold(&sums, &totals, 2));
    totals[187] = Q - 9;
    assert!(digit_sums_hold(&sums, &totals, 2));
    // Both tests at earlier places.
    totals[0] = 1;
    assert!(!digit_sums_hold(&sums, &totals, 2));
    totals[0] = 0;
    sums[DIGITS - 19] = Fp::from_i64(edge + 1);
    assert!(!digit_sums_hold(&sums, &totals, 2));
}

#[test]
fn listed_values_must_lie_on_one_polynomial_with_the_digit_sums() {
    // With o = 0, the last claim's sums join to 5, and party x lists 5 + 7 x + x^2 for it.
    let (sid, coin, opened, mut sums) = ([1; 64], [Fp::ONE; 12], vec![0; OPENING], vec![Fp::ZERO; DIGITS]);
    sums[DIGITS - 18] = Fp::from_i64(5);
    let mut lists = vec![0; 5 * ON_SHARES];
    (1..=5).for_each(|x| lists[x * ON_SHARES - 1] = (5 + 7 * x + x * x) as u64);
    assert!(shares_fit(&sid, &coin, &sums, &opened, &lists, 3));
    assert!(!shares_fit(&sid, &coin, &sums, &opened, &lists, 2), "the degree");
    for x in 1..=5 {
        lists[x * ON_SHARES - 1] += 1;
        assert!(!shares_fit(&sid, &coin, &sums, &opened, &lists, 3), "the value of party {x}");
        lists[x * ON_SHARES - 1] -= 1;
        lists[(x - 1) * ON_SHARES] += 1;
        assert!(!shares_fit(&sid, &coin, &sums, &opened, &lists, 3), "the first claim at party {x}");
        lists[(x - 1) * ON_SHARES] -= 1;
    }
    sums[DIGITS - 18] = Fp::from_i64(6);
    assert!(!shares_fit(&sid, &coin, &sums, &opened, &lists[..3 * ON_SHARES], 3), "the value at 0");
}

/// A longer empty entry would take old bytes of the stack to the heap, shares of digit sums among them.
#[test]
fn an_empty_entry_of_halves_is_one_word() {
    assert_eq!(size_of::<Halves>(), size_of::<usize>());
}

#[test]
fn claims_on_rows_read_words_at_the_ends_of_their_range() {
    let (omega, tables) = (vec![-Fp::ONE; 3 * COIN], Tables::new(&[1; 32]));
    let (pi, values) = (Projection::new(&[2; 64], &omega[..COIN]), vec![Fp::ZERO; LONG_MASKS]);
    let totals = |value| {
        let (table, projected) = (table_of(value), vec![-1; (GROUPS + 1) * PROJECTION]);
        let public =
            Public { sid: [2; 64], omega: omega.clone(), rho: [1; 32], table, t: vec![0; LEN_K], projected };
        Vec::from_iter((0..34).step_by(11).map(|j| tables.sums(&public, &pi, &values, j)))
    };
    for (j, (low, high)) in totals(|_| 0).iter().zip(totals(|p| p - 1)).enumerate() {
        let p = tables.all[tables.starts[11 * j]].prime;
        assert!(low.0.iter().chain(high.0.iter()).all(|&sum| sum == Fp::ZERO));
        assert!(low.1.iter().zip(&high.1).all(|(&a, &b)| a < p && b < p && a != b));
    }
}

#[test]
#[cfg(all(feature = "parallel", not(lean), target_os = "linux"))]
fn digit_sums_keep_within_the_stack_that_their_job_overwrites() {
    use crate::parallel::{STACK, tests};
    let (omega, tables) = (vec![Fp::ONE; 3 * COIN], Tables::new(&[1; 32]));
    let (pi, values) = (Projection::new(&[2; 64], &omega[..COIN]), vec![-Fp::ONE; LONG_MASKS]);
    let (table, projected) = (table_of(|_| 1), vec![1; (GROUPS + 1) * PROJECTION]);
    let public = Public { sid: [2; 64], omega, rho: [1; 32], table, t: vec![0; LEN_K], projected };
    // A stretch of claims on rows, that on t, and one on shares.
    for j in [0, 34, 35] {
        let depth = tests::depth(|| drop(tables.sums(&public, &pi, &values, j)));
        assert!(depth < STACK, "{depth}");
    }
    tests::again_on_the_portable_kernel("claims::tests::digit_sums_keep_within_the_stack_that_their_job_overwrites");
}
