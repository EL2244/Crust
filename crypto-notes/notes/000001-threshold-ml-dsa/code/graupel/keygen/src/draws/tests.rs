use super::*;
use num_bigint::BigInt;

#[test]
fn the_places_have_the_counts_of_the_specification() {
    assert_eq!(places::SECRETS, 222_784);
    assert_eq!(places::BARE, 34_188);
    assert_eq!(places::SECRETS + 2 + places::BARE, 256_974, "the long row");
}

/// e^(-t) for t = num/den, times 2^SCALE, by the series at t/2^8 and eight squarings, in integers.
const SCALE: u32 = 400;
fn exp_neg(num: i64, den: i64) -> BigInt {
    let one = BigInt::from(1) << SCALE;
    // x = t / 256, with SCALE bits after the point.
    let x = (BigInt::from(num) << SCALE) / (BigInt::from(den) * 256);
    let (mut sum, mut term, mut n) = (one.clone(), one.clone(), 1i64);
    while term != BigInt::from(0) {
        let product: BigInt = (&term * &x) >> SCALE;
        term = -product / n;
        sum += &term;
        n += 1;
    }
    for _ in 0..8 {
        sum = (&sum * &sum) >> SCALE;
    }
    sum
}

#[test]
fn the_error_table_meets_an_independent_computation() {
    // g_k = e^(-k^2 / (2 * 25.92)) = e^(-25 k^2 / 1296); mass_k = floor(2^128 g_k / (1 + 2 sum g)); tails sum masses.
    let g: Vec<BigInt> = (0..=60).map(|k| exp_neg(25 * k * k, 1_296)).collect();
    let total = &g[0] + 2 * g[1..].iter().sum::<BigInt>();
    let mass: Vec<BigInt> = g.iter().map(|gk| (gk << 128) / &total).collect();
    for k in 0..60 {
        let tail: BigInt = mass[k + 1..].iter().sum();
        assert_eq!(tail, BigInt::from(ERROR_TABLE[k]), "entry {k}");
    }
    // The control: a table for variance 25.936 differs in its first entry.
    let other: Vec<BigInt> = (0..=60).map(|k| exp_neg(2_500 * k * k, 129_680)).collect();
    let total = &other[0] + 2 * other[1..].iter().sum::<BigInt>();
    let tail: BigInt = other[1..].iter().map(|gk| (gk << 128) / &total).sum();
    assert_ne!(tail, BigInt::from(ERROR_TABLE[0]));
}

/// A stream of its own for a test.
fn stream(n: u64) -> Stream {
    moulin_mpc::hash::prf(&[7; 64], "test", &[&n.to_le_bytes()])
}

/// The mean and deviation of draws.
fn moments(x: &[f64]) -> (f64, f64) {
    let n = x.len() as f64;
    let mean = x.iter().sum::<f64>() / n;
    (mean, (x.iter().map(|v| (v - mean).powi(2)).sum::<f64>() / n).sqrt())
}

#[test]
fn the_errors_have_variance_25_92() {
    let mut s = stream(1);
    let x: Vec<f64> = (0..200_000).map(|_| row_error(&mut s) as f64).collect();
    let (mean, deviation) = moments(&x);
    assert!(mean.abs() < 0.05 && (deviation * deviation / 25.92 - 1.0).abs() < 0.02, "{mean} {deviation}");
    // The control: Gauss's own table has deviation 13.2.
    let y: Vec<f64> = (0..50_000).map(|_| gauss_from(&mut s) as f64).collect();
    assert!((moments(&y).1 / 13.2 - 1.0).abs() < 0.02);
}

/// Streams on a fixed key, with a list of those that were asked for.
#[derive(Default)]
struct Fixed(std::cell::RefCell<Vec<(Vec<u8>, u16)>>);

impl Streams for Fixed {
    fn stream(&self, step: &[u8], number: u16) -> Result<Stream, Abort> {
        self.0.borrow_mut().push((step.to_vec(), number));
        Ok(moulin_mpc::hash::prf(&[9; 64], "test", &[step, &number.to_le_bytes()]))
    }
}

#[test]
fn each_draw_of_table_3_has_its_deviation_and_a_stream_of_its_own() {
    use places::*;
    let fixed = Fixed::default();
    let (m, split) = (masks(&fixed, &[18; 242]).unwrap(), LONG_GROUPS * PROJECTION);
    let wide = |x: &[i64]| Vec::from_iter(x.iter().map(|&v| v as i128));
    let errors = [0, 1].map(|r| wide(&row_errors(&fixed, r, 20_000, false).unwrap()));
    let seed_errors = wide(&row_errors(&fixed, 5, 20_000, true).unwrap());
    let (seed, tie) = m.projections[split..].split_at(SEED_GROUPS * PROJECTION);
    let cases: [(&[i128], f64); 11] = [
        (&m.secrets, 2f64.powi(36)),
        (&m.gamma_noise, 4.250_945 * 2f64.powi(54)),
        (&m.projections[..split], 965.86),
        (seed, 61_322.0),
        (&tie[..PROJECTION], 198_670.0),
        (&tie[PROJECTION..], 92_694.0),
        (&m.m2, 2f64.powf(26.5)),
        (&m.m3, 2f64.powf(29.5)),
        (&m.digits, 2f64.powi(36)),
        (&errors[0], 25.92f64.sqrt()),
        (&seed_errors, 319.27),
    ];
    for (k, (x, expected)) in cases.into_iter().enumerate() {
        let (mean, deviation) = moments(&Vec::from_iter(x.iter().map(|&v| v as f64)));
        // Four standard errors of the mean, and 5.7 of the deviation.
        let room = 4.0 / (x.len() as f64).sqrt();
        assert!(mean.abs() < room * expected && (deviation / expected - 1.0).abs() < room, "{k}: {deviation}");
    }
    // Draws of one law differ between lines, groups, claims and rows.
    let group = |b: usize| &m.projections[b * PROJECTION..][..8];
    assert!(m.secrets[..8] != m.digits[..8] && m.digits[..8] != m.digits[18..26] && group(0) != group(1));
    assert!(errors[0][..8] != errors[1][..8]);
    // The lines and numbers of section 3, in the order of the draws.
    let lines = [(1, 0..1), (2, 0..1), (3, 0..GROUPS as u16), (4, 0..2), (5, 0..2), (6, 0..242), (7, 0..2), (8, 5..6)];
    let due = lines.into_iter().flat_map(|(l, numbers)| numbers.map(move |number| (vec![b'u', l], number)));
    assert_eq!(*fixed.0.borrow(), Vec::from_iter(due));
}
