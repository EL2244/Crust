use num_bigint::BigUint;

use super::*;

#[test]
fn the_rows_make_integers_and_alpha_is_the_variance_of_a_block() {
    // <M, e> and <V, e> are even for all signs, since M and V have even sums.
    assert_eq!((M.iter().sum::<i64>() % 2, V.iter().sum::<i64>() % 2), (0, 0));
    // 4 var(entry) = E|M + C V|^2 for C binomial of 7 trials, so 512 var(entry) sums binomial(7, C) |M + C V|^2.
    let binomial = [1, 7, 21, 35, 35, 21, 7, 1];
    let sum: i128 = (0..=BITS)
        .map(|c| {
            binomial[c] * M.iter().zip(V).map(|(&m, v)| ((m + c as i64 * v) as i128).pow(2)).sum::<i128>()
        })
        .sum();
    assert_eq!(sum, 128 * 167_767_695);
    assert_eq!(ALPHA as i128 * 512, BLOCK as i128 * sum);
    assert_eq!(
        (NOISE_SCALE, BLOCK, ATTEMPTS, MOST_ATTEMPTS, TOP_BITS),
        (2_834_602_974_720, 11_264, 4, 32, 7)
    );
    // Control: one weight moved by one changes the variance.
    let mut moved = M;
    moved[0] += 1;
    let sum_moved: i128 = (0..=BITS)
        .map(|c| {
            binomial[c] * moved.iter().zip(V).map(|(&m, v)| ((m + c as i64 * v) as i128).pow(2)).sum::<i128>()
        })
        .sum();
    assert_ne!(sum_moved, sum);
}

#[test]
fn an_entry_takes_34_819_values_of_size_at_most_33_843() {
    let (mut seen, mut most) = (std::collections::HashSet::new(), 0);
    for pattern in 0u32..1 << (SIGNS + BITS) {
        let signs = core::array::from_fn(|i| (pattern >> i & 1) as u8);
        let bits = core::array::from_fn(|i| (pattern >> (SIGNS + i) & 1) as u8);
        let y = entry(&signs, &bits);
        most = most.max(y.abs());
        seen.insert(y);
    }
    assert_eq!((seen.len(), most), (34_819, 33_843));
}

/// exp(a/b) times 2^SCALE, by its series in integers, for a/b below 4.
fn exp_fixed(a: u64, b: u64) -> BigUint {
    let one = BigUint::from(1u8) << SCALE;
    let (mut sum, mut term) = (one.clone(), one);
    for k in 1..90u64 {
        term = term * a / (BigUint::from(b) * k);
        sum += &term;
    }
    sum
}
const SCALE: usize = 400;

/// round(num/den).
fn round(num: BigUint, den: &BigUint) -> u64 {
    u64::try_from((num * 2u8 + den) / (den * 2u8)).expect("a threshold of 64 bits")
}

#[test]
fn the_thresholds_follow_their_formula() {
    let one = BigUint::from(1u8) << SCALE;
    let mut want: Vec<(usize, u64, u32)> = (0..=10u32)
        .map(|i| {
            (
                i as usize,
                round(BigUint::from(1u8) << (46 + SCALE), &(&one + exp_fixed(1 << (31 + i), NOISE_SCALE))),
                31 + i,
            )
        })
        .collect();
    let (e1, e2) = (exp_fixed(1 << 42, NOISE_SCALE), exp_fixed(1 << 43, NOISE_SCALE));
    let den = &e1 * &e2 + (&e1 << SCALE) + (&e2 << SCALE);
    want.push((11, round(((&e1 + &e2) << SCALE) << 46, &den), 42));
    want.push((11, round((&e1 << SCALE) << 46, &den), 42));
    assert_eq!(THRESHOLDS.to_vec(), want);
    // Control: a threshold moved by one fails.
    let mut moved = THRESHOLDS.to_vec();
    moved[4].1 += 1;
    assert_ne!(moved, want);
}

#[test]
fn noise_sums_the_rows_and_the_bits() {
    let below = THRESHOLDS.map(|(_, th, _)| th - 1);
    let mut numbers = [0; NUMBERS];
    (0..11).for_each(|i| numbers[i] = below[i]);
    numbers[11] = below[12];
    assert_eq!(noise(&numbers, &[0; NOISE_BITS]), (0..11).map(|i| 1u64 << (31 + i)).sum::<u64>() + (2 << 42));
    numbers[11] = below[11];
    assert_eq!(noise(&numbers, &[0; NOISE_BITS]), (0..11).map(|i| 1u64 << (31 + i)).sum::<u64>() + (1 << 42));
    numbers = [1 << 45; NUMBERS];
    assert_eq!(noise(&numbers, &[1; NOISE_BITS]), 4 * ((1u64 << 31) - 1));
    assert!(noise(&[0; NUMBERS], &[1; NOISE_BITS]) < crate::field::P);
}

#[test]
fn the_moments_of_an_entry_up_to_the_eighth_are_gaussian() {
    let moments = |weights: [i64; SIGNS]| {
        let mut sums = [0.0; 5];
        for (signs, ones) in (0..1 << SIGNS).flat_map(|signs| (0..=BITS).map(move |ones| (signs, ones))) {
            let sign = |i: usize| 2 * (signs >> i & 1) - 1;
            let x = (0..SIGNS).map(|i| (weights[i] + V[i] * ones as i64) * sign(i)).sum::<i64>() as f64 / 2.0;
            let ways = [1.0, 7.0, 21.0, 35.0, 35.0, 21.0, 7.0, 1.0][ones];
            (0..5).for_each(|k| sums[k] += ways * x.powi(2 * k as i32));
        }
        let variance = sums[1] / sums[0];
        [(2, 3.0), (3, 15.0), (4, 105.0)]
            .map(|(k, normal)| sums[k] / sums[0] / variance.powi(k as i32) / normal - 1.0)
    };
    assert!(moments(M).iter().all(|gap| gap.abs() < 1e-8), "{:?}", moments(M));
    // Control: one weight moved by two misses each moment by far more.
    let mut other = M;
    other[3] += 2;
    assert!(moments(other).iter().all(|gap| gap.abs() > 1e-6));
}
