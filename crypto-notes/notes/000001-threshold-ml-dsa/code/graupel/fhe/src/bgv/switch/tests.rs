use super::*;
use crate::keys::{DERIVED, SHAPES, empty_keys};
use crate::testing::{Rng, basis_at, float, near_ties};
use num_bigint::BigInt;

/// The product of these primes, and the integer sum of y_i P/p_i at place c for signed words y_i.
fn integer(from: &[usize], y: &Limbs, c: usize) -> (BigInt, BigInt) {
    let q: BigInt = from.iter().map(|&i| BigInt::from(PRIMES[i])).product();
    let sum = from.iter().zip(y.iter()).map(|(&i, y)| &q / PRIMES[i] * (y[c] as i32)).sum();
    (q, sum)
}

#[test]
fn centred_words_give_the_centred_value_and_its_fraction() {
    let mut r = Rng(9);
    for count in [1, 3, 6, 9] {
        let (from, mut y) = (Vec::from_iter(LEVELS - count..LEVELS), Limbs::new(count));
        for (y, &i) in y.iter_mut().zip(&from) {
            let word = |(j, y): (usize, &mut u32)| {
                *y = if j < 64 { PRIMES[i] - 1 - j as u64 % 7 } else { r.below(PRIMES[i]) } as u32;
            };
            y.iter_mut().enumerate().for_each(word);
        }
        let before = y.clone();
        let (f, allowance) = centre(&from, y.slices_mut(), true).unwrap();
        let mut worst = 0.0;
        for c in (0..DEGREE).step_by(37) {
            let ((q, value), (_, old)) = (integer(&from, &y, c), integer(&from, &before, c));
            assert!(
                (&old - &value) % &q == BigInt::from(0) && float(&value).abs() <= float(&q) * (0.5 + ETA)
            );
            worst = f64::max(worst, (float(&value) / float(&q) - f[c] as f64).abs());
        }
        assert!(worst > 0.0 && worst <= allowance / ((DEGREE as f64 / 2.0).sqrt() * (DEGREE as f64).sqrt()));
    }
}

/// Lean's Rounded, on each list of primes that a digit, the special primes of a key or the last division of a
/// derivation takes, with values at a tie and near it.
#[test]
fn near_ties_meet_rounded() {
    let keys = empty_keys();
    let digits = keys.iter().flat_map(|key| (1..=key.level).flat_map(|level| key.digits(level)));
    let tops = DERIVED.iter().map(|d| Vec::from_iter(SHAPES[d.key].level..d.level));
    let mut lists = Vec::from_iter(digits.chain(tops).chain((1..=5).map(|special| places(0, special))));
    lists.sort();
    lists.dedup();
    lists.par_iter().for_each(|from| {
        let (ties, mut y) = (near_ties(&mut Rng(12), from, 300), Limbs::new(from.len()));
        for (y, &i) in y.iter_mut().zip(from) {
            let (p, others) = (PRIMES[i], product_at(from.iter().copied().filter(|&j| j != i), i));
            let word = |x: &BigInt| mulm(u64::try_from(x % p).unwrap(), invm(others, p), p) as u32;
            y.iter_mut().zip(&ties).take(4_096).for_each(|(y, x)| *y = word(x));
            y[4_096..].fill(0);
        }
        centre(from, y.slices_mut(), false);
        for (c, x) in ties.iter().enumerate().take(4_096) {
            let (q, value) = integer(from, &y, c);
            assert!((x - &value) % &q == BigInt::from(0), "{from:?}");
            assert!(value.magnitude() << 30 <= q.magnitude() * ((1u32 << 29) + 1), "{from:?}");
        }
    });
}

#[test]
fn a_near_tie_is_counted() {
    let (from, mut y) = ([9, 12], Limbs::zeros(2));
    let plain = centre(&from, y.clone().slices_mut(), true).unwrap().1;
    // (P - 1)/2 lies within 1/P of a tie.
    let half = (PRIMES[9] as u128 * PRIMES[12] as u128 - 1) / 2;
    for (a, (p, other)) in [(PRIMES[9], PRIMES[12]), (PRIMES[12], PRIMES[9])].into_iter().enumerate() {
        y[a][5] = mulm((half % p as u128) as u64, invm(other, p), p) as u32;
    }
    assert_eq!(centre(&from, y.slices_mut(), true).unwrap().1, plain + 1.0);
}

/// A digit at its largest leans toward one embedding. The bound covers it, with the transform and without.
#[test]
fn the_bound_on_digits_covers_a_leaning_digit() {
    let (cx, digit, toward) = (Context::new(), vec![0, 1, 2, 3], basis_at(777));
    let q: BigInt = digit.iter().map(|&i| BigInt::from(PRIMES[i])).product();
    let half: BigInt = &q * 4_999 / 10_000;
    let mut y = Limbs::new(4);
    for (y, &p) in y.iter_mut().zip(&PRIMES) {
        let word = |x: &BigInt| mulm(float(&(x % p)) as u64, invm(float(&(&q / p % p)) as u64, p), p) as u32;
        let (plus, minus) = (word(&half), word(&(&q - &half)));
        y.iter_mut().zip(&toward).for_each(|(y, b)| *y = if b.re >= 0.0 { plus } else { minus });
    }
    let value = cx.embedding.embed(&Vec::from_iter(toward.iter().map(|b| float(&half).copysign(b.re))));
    let (truth, (k, worst)) =
        (KEY_BOUNDS.one * KEY_BOUNDS.row * value.0[777].abs(), digit_factors(1, KEY_BOUNDS.row));
    for large in [true, false] {
        let fractions = centre(&digit, y.clone().slices_mut(), large);
        let bound = cx.digit_bound(std::slice::from_ref(&digit), vec![fractions], k, worst)[777];
        assert!(bound >= truth && bound <= 2.0 * truth);
    }
}

#[test]
fn the_chain_has_its_length() {
    assert!((PRIMES.iter().map(|&p| log2(p)).sum::<f64>() - 928.6).abs() < 0.05);
}
