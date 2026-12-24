use super::*;
use crate::dist::ATTEMPTS;
use crate::params::PARAM_SETS;

#[test]
fn a_wide_sum_of_dithers_rounds_exactly() {
    let (p, q) = (P as i128, Q as i128);
    for (x, dithers) in [(5, -(p << 19) - 7), (p - 1, 3 << 62), (1 << 40, -(1 << 64)), (9, 1 << 61), (0, -1)]
    {
        let exact = (2 * (q * x + dithers) + p).div_euclid(2 * p).rem_euclid(q);
        assert_eq!(round_on_sum(Fp::from_i128(x), dithers).value() as i128, exact);
    }
}

#[test]
fn summed_dithers_have_the_variance_of_the_sum() {
    let (mut rng, dither) = (Rng::new(3), PARAM_SETS[0].dithers[0]);
    for parties in [1, 2, 3, 4, 7, 17, 67, 128] {
        let sums = summed(dither, parties, 40_000, &mut rng);
        let variance = sums.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / sums.len() as f64;
        let due = 13.2 * 13.2 * crate::gauss::widths::square(dither) as f64 * parties as f64;
        assert!((variance / due - 1.0).abs() < 0.03, "{parties}: {variance} against {due}");
        assert!(sums.iter().any(|x| x % 2 != 0));
    }
}

#[test]
fn a_bit_b_of_a_block_stands_for_the_sign_2b_less_1() {
    let mut rng = Rng::new(11);
    let mut x = Vec::from_iter((0..BLOCK).map(|_| {
        let bits = rng.bits((SIGNS + BITS) as u32);
        let bit = |i: usize| (bits >> i & 1) as u8;
        dist::entry(&core::array::from_fn(bit), &core::array::from_fn(|i| bit(SIGNS + i)))
    }));
    hadamard::mix(&mut x);
    x.iter_mut().for_each(|x| *x *= 2 * rng.bits(1) as i64 - 1);
    assert!(block(&mut Rng::new(11)) == x);
}

/// <c, u> and |v|^2 for the shift v_b = scale_b c s_b, from slots.
fn shift_terms(params: &Params, c: &[Fp], cc: &[i64; N], x: &[Fp], key: &Key) -> (i128, i128) {
    let mut u = [Fp::ZERO; N];
    for b in 0..POLYNOMIALS {
        let scale = Fp::small(params.scale(b));
        u.iter_mut()
            .enumerate()
            .for_each(|(k, u)| *u = *u + scale * x[N * b + k] * key.slots[N * b + N - 1 - k]);
    }
    let dot = (0..N).fold(Fp::ZERO, |sum, k| sum + c[N - 1 - k] * u[k]) * Fp::small(N as i64).inv();
    let norm = (0..128).map(|i| cc[i] as i128 * key.gram[i] as i128 * if i == 0 { 1 } else { 2 }).sum();
    (dot.centred() as i128, norm)
}

/// The same two terms over the integers, from the products c s_b.
fn shift_terms_plain(params: &Params, c: &[i64; N], x: &[i64], s: &[i64]) -> (i128, i128) {
    let (mut dot, mut norm) = (0i128, 0i128);
    for b in 0..POLYNOMIALS {
        let (cs, scale) = (product(c, &s[N * b..][..N]), params.scale(b) as i128);
        dot += scale * cs.iter().zip(&x[N * b..][..N]).map(|(&a, &b)| a as i128 * b as i128).sum::<i128>();
        norm += scale * scale * cs.iter().map(|&a| (a as i128).pow(2)).sum::<i128>();
    }
    (dot, norm)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Test {
    True,
    /// Every attempt is accepted.
    Off,
    /// The test reads another key than the one whose shift the response carries.
    FalseKey,
}

/// The rate of acceptance, and R with its standard error. R is the sum over accepted attempts of <2v, x + 2v> over the
/// sum of |2v|^2. The response is (x + 2v)/(2 scale) up to the dither, so R is near 0 if the test removes the key's
/// shift, and near 1 if it does not.
fn statistics(params: &Params, test: Test, attempts: usize, seed: u64) -> (f64, f64, f64) {
    let mut rng = Rng::new(seed);
    let (mut key, mut other) = (Key::new(params, &mut rng), Key::new(params, &mut rng));
    let (mut total, mut next_key, mut kept) = (0, attempts / 8, Vec::new());
    while total < attempts {
        // A new key every eighth of the run makes the rate a mean over keys.
        if total >= next_key {
            (key, other, next_key) =
                (Key::new(params, &mut rng), Key::new(params, &mut rng), next_key + attempts / 8);
        }
        let read = if test == Test::FalseKey { &other } else { &key };
        let integers = block(&mut rng);
        let x = slots(&integers);
        // Each nonce meets four challenges, which spares three quarters of the blocks. Each challenge turns the shift
        // elsewhere, so these samples are nearly independent.
        for i in (0..ATTEMPTS).flat_map(|i| [i; 4]) {
            let x = &x[COORDINATES * i..][..COORDINATES];
            let (c, cc) = loop {
                let c = crate::fips::ball(&core::array::from_fn(|_| rng.bits(8) as u8));
                let cc = pick::self_product(&c);
                if pick::passes(&cc) {
                    break (c, cc);
                }
            };
            let c_slots = slots(&c);
            let Some((e, r)) = noise_and_mask(&mut rng) else { continue };
            total += 1;
            let (dot, norm) = shift_terms(params, &c_slots, &cc, x, read);
            let v = Fp::from_i128(-12 * (dot + norm) + (e + r) as i128);
            if total <= 64 {
                let integers = &integers[COORDINATES * i..][..COORDINATES];
                assert_eq!((dot, norm), shift_terms_plain(params, &c, integers, &read.s));
                assert!(v == statistic::plain(&c, &cc, &cross(params, integers, &read.s), &read.gram, e, r));
            }
            if test == Test::Off || accepts(params, v, r) {
                kept.push(shift_terms(params, &c_slots, &cc, x, &key));
            }
        }
    }
    let norms: f64 = kept.iter().map(|&(_, norm)| 4.0 * norm as f64).sum();
    let term = |(dot, norm): (i128, i128)| (2 * dot + 4 * norm) as f64;
    let ratio = kept.iter().map(|&k| term(k)).sum::<f64>() / norms;
    let error =
        kept.iter().map(|&k| (term(k) - ratio * 4.0 * k.1 as f64).powi(2)).sum::<f64>().sqrt() / norms;
    (kept.len() as f64 / total as f64, ratio, error)
}

#[test]
fn the_test_takes_the_shift_of_the_key_out_of_accepted_responses() {
    // The exact rate of the first wide set is 0.648784. Over 100,000 attempts the standard error is about 0.0016.
    let params = &crate::params::named(32).unwrap();
    let runs = [(Test::True, 0.648_784), (Test::Off, 1.0), (Test::FalseKey, 0.648_784)];
    let results = std::thread::scope(|scope| {
        runs.map(|(test, _)| scope.spawn(move || statistics(params, test, 100_000, 7)))
            .map(|h| h.join().unwrap())
    });
    for ((test, rate), (accepted, ratio, error)) in runs.into_iter().zip(results) {
        let name = format!("{test:?}: accepted {accepted:.4}, R {ratio:.3} +- {error:.3}");
        assert!((accepted - rate).abs() < 0.0064 && error < 0.25, "{name}");
        // Controls: with no test, or a test on another key, R lies near 1 and four standard errors or more from 0.
        match test {
            Test::True => assert!(ratio.abs() < 3.0 * error, "{name}"),
            _ => assert!((ratio - 1.0).abs() < 3.0 * error && ratio > 4.0 * error, "{name}"),
        }
    }
}

#[test]
fn whole_attempts_sign_and_a_stock_verifier_accepts() {
    for params in &PARAM_SETS {
        let mut rng = Rng::new(99);
        let key = Key::new(params, &mut rng);
        let (table, message) = (OffsetTable::new(key.public.matrix()), b"whole attempts in the clear");
        let mu = key.public.mu(&[&[0u8, 0][..], message].concat());
        let verifying = ml_dsa::VerifyingKey::<ml_dsa::MlDsa65>::decode(&(*key.public.bytes()).into());
        let verifies = |bytes: &[u8]| {
            let signature = ml_dsa::Signature::<ml_dsa::MlDsa65>::decode(&bytes.try_into().unwrap());
            signature.is_some_and(|s| verifying.verify_with_context(message, &[], &s))
        };
        let mut run = |blocks: usize, test: bool| {
            let mut signed = 0;
            for x in (0..blocks).map(|_| block(&mut rng)).collect::<Vec<_>>() {
                for x in x.chunks(COORDINATES) {
                    if let Outcome::Signed(mut signature) =
                        attempt(params, &key, &table, &mu, x, 17, test, &mut rng)
                    {
                        assert!(verifies(&signature));
                        // Control: a changed byte of z fails.
                        signature[100] ^= 1;
                        assert!(!verifies(&signature));
                        signed += 1;
                    }
                }
            }
            signed as f64 / (ATTEMPTS * blocks) as f64
        };
        let (with, without) = (run(40, true), run(4, false));
        assert!((0.4..0.72).contains(&with), "set {}: {with}", params.id);
        // Control: with no test nearly every attempt signs.
        assert!(without > 0.8, "set {}: {without}", params.id);
    }
}

#[test]
fn keys_have_their_ranges_and_variances() {
    let mut rng = Rng::new(5);
    for (dist, tops, variances) in
        [(KeyDist::Fips204, [4, 4], [20.0 / 3.0; 2]), (KeyDist::Wide, [15, 3], [77.5, 2.5])]
    {
        let keys = Vec::from_iter((0..40).map(|_| key(dist, &mut rng)));
        for (part, range) in [0..LEN_L, LEN_L..COORDINATES].into_iter().enumerate() {
            let values = Vec::from_iter(keys.iter().flat_map(|s| s[range.clone()].to_vec()));
            let variance = values.iter().map(|&x| (x * x) as f64).sum::<f64>() / values.len() as f64;
            assert_eq!(values.iter().map(|x| x.abs()).max(), Some(tops[part]), "{dist:?}");
            assert!((variance / variances[part] - 1.0).abs() < 0.02, "{dist:?} part {part}: {variance}");
        }
    }
}
