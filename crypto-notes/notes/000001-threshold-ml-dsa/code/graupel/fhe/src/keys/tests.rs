use super::*;
use crate::bgv::{places, size};
use crate::circuit::{BOTTOM, STEPS};
use crate::generator::{five, on_cycle, slot_of};
use crate::kernel::ROW;
use crate::noise::ETA;
use crate::plaintext::{DEGREE, slot_row};

#[test]
fn each_map_moves_the_slots_as_its_name_says() {
    type Place = (usize, usize, usize);
    let (keys, index): (_, Vec<usize>) = (empty_keys(), (0..DEGREE).collect());
    let at = |(z, q, a): Place| slot_row(z, q) * ROW + slot_of(a);
    let reads = |key: usize, map: &dyn Fn(usize, usize, usize) -> Place| {
        let mut source = vec![0; DEGREE];
        keys[key].auto().apply_to(&index, &mut source, 0);
        let mut all = (0..60 * ROW).map(|i| (i / ROW / 20, i / ROW % 20, i % ROW));
        all.all(|(z, q, a)| source[at((z, q, a))] == at(map(z, q, a)))
    };
    assert!((0..7).all(|k| reads(ROTATE + k, &|z, q, a| (z, q, on_cycle(a, 1 << k)))));
    assert!(
        reads(INVERT_X, &|z, q, a| (z, q, a ^ 128)) && reads(INVERT_ZETA5, &|z, q, a| (z, (q + 10) % 20, a))
    );
    assert!((1..6).all(|i| reads(SHIFT_ZETA11 + i - 1, &|z, q, a| (z, q / 10 * 10 + (q + i) % 10, a))));
    assert!((1..3).all(|i| reads(NEXT_COSET + i - 1, &|z, q, a| ((z + i) % 3, q, a))));
    assert!(reads(ROTATE_96, &|z, q, a| (z, q, on_cycle(a, 96))));
    assert!(reads(ROTATE_16_TOP, &|z, q, a| (z, q, on_cycle(a, 128 / STEPS))));
    assert!(reads(ROTATE_SOURCE, &|z, q, a| (z, q, on_cycle(a, 1))));
    assert!(!reads(ROTATE, &|z, q, a| (z, q, on_cycle(a, 127))), "control: the inverse map");
    // The certificate's term for the seed rows needs orbits with no pair of conjugate embeddings.
    assert!((0..128).all(|k| five(k) != 511));
}

/// The size at an embedding of a vector of roundings, in the worst case.
fn worst_rounding() -> f64 {
    KEY_BOUNDS.one * (DEGREE as f64).sqrt() * (0.5 + ETA)
}

/// The worst case of a derived row's error at an embedding, over sqrt(N/2), for all values of the uniform
/// halves. The digits of the first switch are integers, and those of later ones are ring elements.
fn worst_error(d: Derivation) -> f64 {
    let (keys, kb, rounding) = (empty_keys(), &KEY_BOUNDS, worst_rounding());
    let digits = keys[d.source].digits(d.level);
    let wide = digits.iter().map(|digit| size(digit).powi(2)).sum::<f64>() * digits.len() as f64;
    let term = kb.one * kb.row * wide.sqrt() / size(&places(0, keys[d.source].special));
    let path =
        d.steps as f64 * rounding * (1.0 + kb.smax) + term * (0.5 + ETA + (d.steps - 1) as f64 * rounding);
    let ratio = size(&places(0, keys[d.key].special)) / size(&places(d.level, 0)[keys[d.key].level..]);
    (ratio * path + rounding * (1.0 + kb.smax)) * (1.0 + 2.0 * ETA) / kb.one
}

#[test]
fn derived_keys_have_their_maps_and_at_most_twice_the_error_of_a_stored_row() {
    let (cx, keys) = (Context::new(), empty_keys());
    for d in DERIVED {
        let power = |[e, a, b, c]: [usize; 4]| {
            [(0..d.steps).fold(1, |x, _| x * e % 512), a * d.steps % 4, b * d.steps % 6, c * d.steps % 10]
        };
        assert!(SHAPES[d.source].map.map(power) == SHAPES[d.key].map && d.level <= SHAPES[d.source].level);
        assert_eq!(cx.special_for(d.level, &keys[d.source], 0), keys[d.source].special);
        assert!(worst_error(d) <= KEY_BOUNDS.derived);
        let lower =
            worst_error(Derivation { key: d.key, source: d.source, steps: d.steps, level: d.level - 1 });
        assert!(lower > KEY_BOUNDS.derived || d.key == SHIFT_ZETA11, "control: one prime lower");
    }
}

/// The worst cases over Q of the noise that extraction adds to a strand and to the packed constants, in the
/// Euclidean norm over the embeddings of the small ring, with times the bound on each row's error. A vector
/// of roundings has norm at most sqrt(256 * 385) sqrt(N)/2 over the embeddings of the main ring, and a later
/// sum over g maps multiplies it by g.
fn extraction_noise(times: f64) -> [f64; 2] {
    let (keys, kb) = (empty_keys(), &KEY_BOUNDS);
    let rounding = (256.0f64 * 385.0).sqrt() * (DEGREE as f64).sqrt() * (0.5 + 1e-6);
    let gain = |&(key, weight): &(usize, f64)| {
        let digits: f64 = keys[key].digits(BOTTOM).iter().map(|digit| size(digit)).sum();
        let secret = if key == TO_OPENING { kb.s2max } else { kb.smax };
        let special = size(&places(0, keys[key].special));
        weight * rounding * (1.0 + secret + digits * kb.one * times * keys[key].error / special)
    };
    let sum = |terms: &[(usize, f64)]| terms.iter().map(gain).sum::<f64>();
    let cosets = sum(&[0, 1, 2, 3].map(|i| (SHIFT_ZETA11 + i, 192.0)))
        + sum(&[(SHIFT_ZETA11 + 4, 96.0), (NEXT_COSET, 32.0), (NEXT_COSET + 1, 32.0)]);
    let halvings =
        [(FROBENIUS, 16.0), (ROTATE + 6, 8.0), (ROTATE + 5, 4.0), (ROTATE + 4, 2.0), (ROTATE + 3, 1.0)];
    let later = cosets + sum(&halvings);
    let (first, last) = (sum(&[(INVERT_ZETA5, 960.0)]), sum(&[(TO_OPENING, 1.0)]));
    let merges = 960.0 * sum(&[(INVERT_X, 16.0), (ROTATE, 4.0), (ROTATE + 1, 1.0)]);
    let strand = 50f64.sqrt() * (2.0 * (first + later) + last);
    [strand, 2.0 * (merges + later + last)].map(|x| x / size(&places(BOTTOM, 0)))
}

#[test]
fn the_worst_case_of_extraction_has_its_stated_size() {
    // A statistic reads strands with weights of l1 norm at most 449, and a reject bit reads at most eleven
    // cells. The figures are norms over the embeddings, which Table 7 of the specification states as 2^-118.55 and
    // 2^-123.9; over coefficients they are 16 times smaller, and the test divides by 16 to meet the proof's
    // 2^-122.55 and 2^-127.9.
    let of = |[strand, packed]: [f64; 2]| {
        [((packed + 449.0 * strand) / 16.0).log2(), (11.0 * strand / 16.0).log2()]
    };
    let ([statistic, bit], wide) = (of(extraction_noise(1.0)), of(extraction_noise((1u64 << 40) as f64)));
    assert!(
        (-122.57..-122.55).contains(&statistic) && (-127.92..-127.91).contains(&bit),
        "{statistic} {bit}"
    );
    assert!(wide[1] > -106.0, "control: the figure follows the errors of the rows");
    // The rule takes all special primes of each key.
    let (cx, keys) = (Context::new(), empty_keys());
    let whole = |level: usize, key: usize| cx.special_for(level, &keys[key], 0) == keys[key].special;
    assert!((ROTATE..NEXT_COSET + 2).chain([FROBENIUS, TO_OPENING]).all(|key| whole(BOTTOM, key)));
    assert!(!whole(2, ROTATE), "control: a lower level takes fewer");
}
