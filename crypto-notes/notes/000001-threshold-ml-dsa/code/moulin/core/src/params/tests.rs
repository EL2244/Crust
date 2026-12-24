use super::*;

#[test]
fn the_key_weights_make_s1_on_15_and_s2_on_3() {
    // Each sum of weights times signs has the parity of the sum of the weights, which is even, and its half reaches the
    // bound when all signs are 1.
    assert_eq!((WIDE_S1.iter().sum::<i64>(), WIDE_S2.iter().sum::<i64>()), (30, 6));
    assert_eq!(5 * 1_280 + 4 * 1_536, WIDE_KEY_SIGNS);
    let ones = crate::clear::wide_key(&[1; WIDE_KEY_SIGNS]);
    assert!(ones[..1_280].iter().all(|&x| x == 15) && ones[1_280..].iter().all(|&x| x == 3));
    // Control: a weight of 16 in place of 15 makes an odd sum.
    assert_eq!((WIDE_S1.iter().sum::<i64>() + 1) % 2, 1);
}

#[test]
fn the_windows_follow_their_formula() {
    use num_bigint::BigUint;
    let scale = BigUint::from(1u8) << 256;
    let alpha = BigUint::from(crate::dist::ALPHA);
    let nat = &alpha * 6u8;
    let window = |g0: u64, n2: u64| {
        // b times the scale, by integer roots at 256 bits past the point.
        let root = BigUint::sqrt(&(BigUint::from(1_250u64 * n2) * &scale * &scale));
        let inner = BigUint::from(49 * g0) * &scale + root * 2u8;
        let b = BigUint::sqrt(&(inner * 4u8 * &scale / &alpha));
        let ceil = |x: BigUint, d: &BigUint| u64::try_from((x + d - 1u8) / d).unwrap();
        let lower = &b * 9u8 * &nat;
        assert!(lower > &scale * &nat * 312u32 / 1_000u32, "9 b is above 0.312");
        let theta = ceil(lower, &scale) + 4 * (1 << 31);
        let top = 3 * (1u64 << 42) - ceil(&b * 168u8 * &nat, &(&scale * 10u8));
        [theta, top]
    };
    assert_eq!(window(3_281_000, 625_000_000_000), WIDE_SMALL.window);
    for set in [FIPS_SMALL, FIPS_LARGE, WIDE_LARGE] {
        let square = (set.scales[0] * set.scales[0]) as u64;
        let [low, high] = window(set.caps[0] * square, set.caps[1] * square * square);
        // A set may round its bound on the shift up, which narrows the window a little.
        assert!(low <= set.window[0] && set.window[0] - low < low / 10_000, "set {}", set.id);
        assert!(set.window[1] <= high && high - set.window[1] < high / 10_000, "set {}", set.id);
    }
    assert_ne!(WIDE_SMALL.window, [1_101_287_828_379, 11_154_436_798_244]);
    assert_ne!(window(3_281_001, 625_000_000_000), WIDE_SMALL.window);
}

#[test]
fn each_set_has_lifts_that_undo_its_scales_and_dithers_of_its_widths() {
    let p = crate::field::P;
    for set in PARAM_SETS.iter().chain(&[FIPS_SMALL_NARROW, FIPS_LARGE_NARROW]) {
        for part in 0..2 {
            // P = 2 scale q lift + 1, so the lift takes x to x/(2 scale) mod q.
            let product = 2 * set.scales[part] as u64 * set.lifts[part] * crate::field::Q as u64;
            assert_eq!(product + 1, p, "set {} part {part}", set.id);
            let deviation = 13.2 * (crate::gauss::widths::square(set.dithers[part]) as f64).sqrt();
            let aim = set.widths[part] as f64 * p as f64 / (set.signers as f64).sqrt();
            assert!(aim <= deviation && deviation < 1.002 * aim, "set {} part {part}", set.id);
            assert!(set.dithers[part].top() < 1 << 62);
        }
        assert!(set.scales[1] % set.scales[0] == 0 && set.window[0] < set.window[1] && set.window[1] < p);
        // Once the first cap holds, the sum of squares in the key test stays under P, so the test is exact.
        assert!(127 * set.caps[0] as u128 * set.caps[0] as u128 / 2 < p as u128);
    }
}

#[test]
fn sets_are_found_by_their_id_and_by_the_number_of_signers() {
    assert!(PARAM_SETS.iter().all(|set| named(set.id as usize) == Some(*set)) && named(64).is_none());
    let id = |key, signers| for_signers(key, signers).map(|set| set.id);
    assert_eq!(
        [2, 40, 41, 128, 129].map(|n| id(KeyDist::Fips204, n)),
        [Some(1), Some(1), Some(2), Some(2), None]
    );
    assert_eq!([2, 32, 33, 128].map(|n| id(KeyDist::Wide, n)), [None; 4]);
}

#[test]
fn the_narrow_sets_change_the_dithers_alone_and_have_the_specified_widths() {
    let p = crate::field::P as f64;
    let deviation = |dither| 13.2 * (crate::gauss::widths::square(dither) as f64).sqrt();
    // The square of sigma_r: what the dither keeps beside the part that rounds the nonce.
    let rest = |dither, scale: i64| {
        (deviation(dither) / p).powi(2) - crate::dist::ALPHA as f64 / (640 * scale * scale) as f64
    };
    let rows = [
        (FIPS_SMALL_NARROW, FIPS_SMALL, [[7_130, 4_617], [1_391, 301]]),
        (FIPS_LARGE_NARROW, FIPS_LARGE, [[9_182, 7_988], [1_194, 378]]),
    ];
    for (set, base, figures) in rows {
        let (id, signers, widths, dithers) = (base.id, base.signers, base.widths, base.dithers);
        assert_eq!(Params { id, signers, widths, dithers, ..set }, base);
        for part in 0..2 {
            let (dither, scale) = (set.dithers[part], set.scales[part]);
            let found = [deviation(dither) / p, rest(dither, scale).sqrt()];
            assert_eq!(found.map(|x| x.round() as i64), figures[part], "set {} part {part}", set.id);
            // The last draw keeps the chain smooth.
            let before = deviation(Gaussian::levels(dither.draws));
            assert!(13.2 * before / deviation(dither) > 1.9258);
        }
        // Control: a last weight of nine tenths leaves sigma_r under 100 in the second part.
        let thin = Gaussian::plus(set.dithers[1].draws, set.dithers[1].extra / 10 * 9);
        assert!(rest(set.dithers[1], set.scales[1]) >= 1e4 && rest(thin, set.scales[1]) < 1e4);
        assert!(named(set.id as usize).is_none());
    }
    let id = |signers| narrow_for_signers(signers).map(|set| set.id);
    assert_eq!([2, 70, 71, 128, 129].map(id), [Some(3), Some(3), Some(4), Some(4), None]);
}
