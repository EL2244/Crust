use super::*;
use core::array::from_fn;

#[test]
fn sums_differences_products_and_inverses_match_integer_arithmetic() {
    let q = Q as u64;
    let round_to_q = (1..4_000).map(|i| u64::MAX / 4_000 * i).flat_map(|x| [x, x / q * q, x / q * q + q - 1]);
    let values: Vec<_> = [0, 1, q - 1, q, q + 1, q * q - 1, u64::MAX].into_iter().chain(round_to_q).collect();
    for (i, &x) in values.iter().enumerate() {
        assert_eq!(Fq::reduce(x).value() as u64, x % q);
        let (a, b) = (x % q, values[(i * 31 + 5) % values.len()] % q);
        let (x, y) = (Fq::reduce(a), Fq::reduce(b));
        let ours = [x + y, x - y, x * y, -x, x.pow(3), x * x.inv()].map(|z| z.value() as u64);
        assert_eq!(ours, [a + b, a + q - b, a * b, q - a, a * a % q * a, (a != 0) as u64].map(|z| z % q));
    }
}

#[test]
fn fp_matches_integer_arithmetic_at_the_edges() {
    let p = P as u128;
    let edges = [0, 1, 2, p / 2, p / 2 + 1, p - 2, p - 1, 1 << 43, (1 << 44) % p, 12_345_678_901];
    let round_to_q = (1..3_000u128).map(|i| (i * 0x9e37_79b9_7f4a_7c15) % p);
    let values: Vec<u128> = edges.into_iter().chain(round_to_q).collect();
    for (i, &a) in values.iter().enumerate() {
        let b = values[(i * 17 + 3) % values.len()];
        let (x, y) = (Fp(a as u64), Fp(b as u64));
        let ours = [x + y, x - y, x * y, -x].map(|z| z.value() as u128);
        assert_eq!(ours, [(a + b) % p, (a + p - b) % p, a * b % p, (p - a) % p]);
    }
    // The largest inputs of reduce_wide, the largest multiples of P among its inputs, and these less 1.
    for x in (0..2_000)
        .flat_map(|i| [(1u128 << 100) - 1 - i, ((1u128 << 100) / p - i) * p, ((1 << 100) / p - i) * p - 1])
    {
        assert_eq!(Fp::reduce_wide(x).value() as u128, x % p);
    }
    assert_eq!(Fp::reduce(u64::MAX).value() as u128, u64::MAX as u128 % p);
    // Control: the estimate alone, without its last step, leaves a rest of P on a multiple of P.
    let x = (p - 1) * p;
    assert_eq!(x - (((x >> 40) * BARRETT as u128) >> 64) * p, p);
}

/// The square root under P/2 by Tonelli and Shanks, with P - 1 = 15 q 2^17 and the non-residue 7, for the test of
/// the table.
fn reference_root(x: Fp) -> Option<Fp> {
    if x == Fp::ZERO || x.is_non_residue() {
        return None;
    }
    let (mut c, mut t, mut r, mut m) = (Fp(7).pow(ODD), x.pow(ODD), x.pow(ODD.div_ceil(2)), TWOS);
    while t != Fp::ONE {
        let i = (1..m).find(|&i| (0..i).fold(t, |x, _| x * x) == Fp::ONE).expect("t has order below 2^m");
        let b = (0..m - i - 1).fold(c, |x, _| x * x);
        (r, c, t, m) = (r * b, b * b, t * b * b, i);
    }
    Some(if r.0 > P / 2 { -r } else { r })
}

#[test]
fn fp_inverse_roots_by_the_table_agree_with_tonelli_and_shanks() {
    let g = Fp(7).pow(ODD);
    let subgroup = (0..1u64 << 17).step_by(97).map(|k| g.pow(k));
    let round_to_q = (1..60_000u64).map(|i| Fp::reduce(i.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
    let edges = [1, 2, 4, 7, P / 2, P / 2 + 1, P - 1].map(Fp);
    let (mut squares, values) =
        (0, Vec::from_iter([Fp::ZERO].into_iter().chain(subgroup).chain(round_to_q).chain(edges)));
    assert_ne!(values.len() % 8, 0, "some values lie past the last eight");
    for (&x, got) in values.iter().zip(Fp::inverse_roots(&values)) {
        let got = (got != Fp::ZERO).then_some(got);
        assert_eq!((got.map(|u| u * x), got), (reference_root(x), x.inverse_root()), "{x:?}");
        if let Some(u) = got {
            // Control: the inverse of the other root fails the test of the half.
            assert!(u * u * x == Fp::ONE && (u * x).0 <= P / 2 && (-u * x).0 > P / 2);
            squares += 1;
        }
    }
    assert!(squares > 30_000 && squares < 31_500, "{squares}");
    assert_eq!((Fp::ZERO.inverse_root(), Fp(7).inverse_root()), (None, None));
    assert_eq!(Fp::inverse_roots(&values).len(), values.len());
}

#[test]
fn a_modulus_is_added_to_negative_values_alone() {
    let edges = [0, 1, (1 << 62) - 1, -1, -2, -(1i64 << 62)];
    for m in [1, Q as u64, P, (1 << 50) - 591] {
        assert_eq!(edges.map(|x| if_negative(x as u64, m)), [0, 0, 0, m, m, m]);
    }
    // Controls: a modulus that is 3 mod 4 loses bit 1, and a value of 2^62 passes for a negative one.
    assert_eq!((if_negative(u64::MAX, 7), if_negative(1 << 62, P)), (5, P));
}

#[test]
fn fp_roots_and_inverses_hold() {
    let mut squares = 0;
    for x in (1..2_000i64).map(|i| Fp::from_i64(i * 7_919_113 + 5)) {
        assert_eq!(x * x.inv(), Fp::ONE);
        match x.root() {
            Some(s) => {
                assert!(s * s == x && s.value() <= P / 2);
                assert_eq!(x.inverse_root().map(|u| u * s), Some(Fp::ONE));
                squares += 1;
            }
            None => assert!(x.is_non_residue()),
        }
    }
    // Control: about half are squares, and 7 is not one.
    assert!((800..1_200).contains(&squares) && Fp(7).root().is_none());
    assert_eq!(Fp::ZERO.root(), None);
}

/// The largest inputs of reduce_sum, multiples of P beside them, and values at the ends of both words.
#[test]
fn fp_long_sums_reduce_up_to_120_bits() {
    let (p, top) = (P as u128, 1u128 << 120);
    let near = (0..2_000).flat_map(|i| [top - 1 - i, (top / p - i) * p, (top / p - i) * p - 1]);
    let words = [0, 1, 63, 64, 65, 88, 100, 101, 119]
        .into_iter()
        .flat_map(|k| [(1u128 << k) - 1, 1 << k, (1 << k) + 1]);
    for x in near.chain(words).chain([top - (1 << 64), u64::MAX.into()]) {
        assert_eq!(Fp::reduce_sum(x).value() as u128, x % p, "{x}");
    }
    // Control: reduce_wide does not serve such sums.
    assert_ne!(Fp::reduce_wide(top - 1).value() as u128, (top - 1) % p);
}

#[test]
fn fp_products_over_the_integers_and_their_sums_are_exact_at_their_ends() {
    let (p, last) = (P as u128, Fp(P - 1));
    assert_eq!([last.times(last), last.times(Fp::ZERO), last.times(Fp::ONE)], [(p - 1) * (p - 1), 0, p - 1]);
    assert_eq!([0, 1, P - 1].map(|x| Fp::residue(x).value()), [0, 1, P - 1]);
    // The square of P - 1 is 1, so such a sum counts its places. The longest one passes the longest sum of a batch.
    for count in [0, 1, 4_095, 4_096, 4_097, 1 << 22] {
        assert_eq!(Fp::dot(&vec![last; count], &vec![last; count]).value(), count as u64);
    }
    let draw = |name: &[u8]| crate::hash::g("test", &[name]).values::<Fp>(9_000);
    let (a, b) = (draw(b"a"), draw(b"b"));
    let plain =
        |count| a.iter().zip(&*b).take(count).fold(0, |sum, (a, b)| (sum + a.0 as u128 * b.0 as u128) % p);
    assert_eq!(Fp::dot(&a, &b).value() as u128, plain(9_000));
    // The shorter vector sets the length. Control: one place fewer gives another sum.
    assert_eq!([Fp::dot(&a[..77], &b), Fp::dot(&a, &b[..77])].map(|x| x.0 as u128), [plain(77); 2]);
    assert_ne!(plain(76), plain(77));
}

/// The product mod Z^4 - c by the rule of schools, on integers.
fn quartic(a: [u64; 4], b: [u64; 4], c: u128) -> [u64; 4] {
    let mut whole = [0u128; 8];
    for (i, j) in (0..4).flat_map(|i| (0..4).map(move |j| (i, j))) {
        whole[i + j] = (whole[i + j] + a[i] as u128 * b[j] as u128) % P as u128;
    }
    from_fn(|k| ((whole[k] + c * whole[k + 4]) % P as u128) as u64)
}

fn f4(x: [u64; 4]) -> F4 {
    F4(x.map(Fp))
}

#[test]
fn f4_agrees_with_its_plain_form() {
    let drawn = crate::hash::g("test", &[b"f4"]).values::<Fp>(4 * 200);
    let edges = (0..81).map(|i: u32| from_fn(|c| [0, 1, P - 1][(i / 3u32.pow(c as u32) % 3) as usize]));
    let all = Vec::from_iter(edges.chain((0..200).map(|i| F4::at(&drawn, i).0.map(Fp::value))));
    assert_eq!(all[81 + 7], from_fn(|c| drawn[28 + c].value()));
    for (&a, &b) in all.iter().flat_map(|a| all.iter().step_by(3).map(move |b| (a, b))) {
        let wanted = f4(quartic(a, b, 7));
        assert_eq!(f4(a) * f4(b), wanted);
        let by_rows =
            f4(a).matrix().map(|row| row.iter().zip(b).fold(Fp::ZERO, |sum, (&m, b)| sum + m * Fp(b)));
        assert_eq!(F4(by_rows), wanted);
        assert_eq!(f4(a) + f4(b), f4(from_fn(|c| (a[c] + b[c]) % P)));
        assert_eq!(f4(a) - f4(b), f4(from_fn(|c| (a[c] + P - b[c]) % P)));
        assert_eq!(f4(a).scale(Fp(b[2])), f4(a) * F4::of(Fp(b[2])));
    }
    assert_eq!([F4::ZERO, F4::ONE, F4::of(Fp(5))], [[0; 4], [1, 0, 0, 0], [5, 0, 0, 0]].map(f4));
    // Control: another constant gives another product.
    assert_ne!(f4(all[100]) * f4(all[101]), f4(quartic(all[100], all[101], 6)));
}

/// Four steps x to x^P lead back to x in a field of P^4 elements.
#[test]
fn f4_powers_are_repeated_products() {
    let x = F4::at(&crate::hash::g("test", &[b"power"]).values::<Fp>(4), 0);
    let mut product = F4::ONE;
    for e in 0..1_100 {
        assert_eq!(x.pow(e), product, "{e}");
        product = product * x;
    }
    let frobenius = |x: F4| x.pow(P);
    assert_eq!(frobenius(frobenius(frobenius(frobenius(x)))), x);
    assert_eq!(x.pow(u64::MAX), x.pow(u64::MAX / 3).pow(3));
    // Control: two such steps do not lead back, so x lies in no smaller field.
    assert_ne!(frobenius(frobenius(x)), x);
}

/// Products that Python's integers give.
#[test]
fn f4_products_have_the_figures_of_another_program() {
    assert_eq!(f4([1, 2, 3, 4]) * f4([5, 6, 7, 8]), f4([432, 380, 258, 60]));
    assert_eq!(f4([0, 1, 0, 0]) * f4([0, 0, 0, 1]), f4([7, 0, 0, 0]));
    assert_eq!(f4([P - 1; 4]) * f4([P - 1; 4]), f4([22, 16, 10, 4]));
    assert_eq!(f4([P - 1, 0, 1, 2]) * f4([2, P - 2, 5, 3]), f4([5, 93, 39, P - 1]));
}

/// Whether Z^4 - c has no factor over F_P, by Rabin's test: Z^(P^4) is Z, and Z^(P^2) - Z shares no factor with it. In
/// this ring Z^(P^2) is a multiple of Z, since P is 1 mod 4, so the second test asks that the multiple is not 1.
fn has_no_factor(c: u128) -> bool {
    let step = |x: [u64; 4]| {
        let bit =
            |r, i: u32| if P >> i & 1 == 1 { quartic(quartic(r, r, c), x, c) } else { quartic(r, r, c) };
        (0..44).rev().fold([1, 0, 0, 0], bit)
    };
    let twice = step(step([0, 1, 0, 0]));
    assert!([twice[0], twice[2], twice[3]] == [0; 3], "a multiple of Z");
    step(step(twice)) == [0, 1, 0, 0] && twice[1] != 1
}

#[test]
fn f4_is_a_field_with_z_to_the_fourth_seven() {
    let z = f4([0, 1, 0, 0]);
    assert_eq!(z * z * z * z, F4::of(Fp(7)));
    // A root of Z^4 - 7 would make 7 a square.
    assert!(Fp(7).is_non_residue() && has_no_factor(7));
    // Controls: Z^4 - 49 is (Z^2 - 7)(Z^2 + 7), and Z^4 - 16 has roots.
    assert!(!has_no_factor(49) && !has_no_factor(16));
    assert_eq!(quartic([P - 7, 0, 1, 0], [7, 0, 1, 0], 49), [0; 4]);
}

fn f8(x: [u32; 8]) -> F8 {
    F8(x.map(Fq))
}

/// The product mod Z^8 - c by the rule of schools, on integers.
fn octic(a: [u32; 8], b: [u32; 8], c: u64) -> [u32; 8] {
    let mut whole = [0u64; 16];
    for (i, j) in (0..8).flat_map(|i| (0..8).map(move |j| (i, j))) {
        whole[i + j] = (whole[i + j] + a[i] as u64 * b[j] as u64) % Q as u64;
    }
    from_fn(|k| ((whole[k] + c * whole[k + 8]) % Q as u64) as u32)
}

#[test]
fn f8_agrees_with_its_plain_form_and_the_figures_of_another_program() {
    let drawn = crate::hash::g("test", &[b"f8"]).values::<Fq>(8 * 60);
    let edges = (0..8).flat_map(|c| [1, Q - 1].map(|x| from_fn(|at| if at == c { x } else { 0 })));
    let all = Vec::from_iter(
        edges.chain([[Q - 1; 8]]).chain((0..60).map(|i| F8::read(&drawn, i).0.map(Fq::value))),
    );
    assert_eq!(all[17 + 7], from_fn(|c| drawn[56 + c].value()));
    for (&a, &b) in all.iter().flat_map(|a| all.iter().map(move |b| (a, b))) {
        assert_eq!(f8(a) * f8(b), f8(octic(a, b, 5)));
        assert_eq!(
            [f8(a) + f8(b), f8(a) - f8(b)],
            [from_fn(|c| (a[c] + b[c]) % Q), from_fn(|c| (a[c] + Q - b[c]) % Q)].map(f8)
        );
    }
    // Products that Python's integers give.
    let product = f8([1, 2, 3, 4, 5, 6, 7, 8]) * f8([9, 10, 11, 12, 13, 14, 15, 16]);
    assert_eq!(product, f8([2_144, 2_168, 2_108, 1_960, 1_720, 1_384, 948, 408]));
    assert_eq!(f8([Q - 1; 8]) * f8([Q - 1; 8]), f8([36, 32, 28, 24, 20, 16, 12, 8]));
    // Control: another constant gives another product.
    assert_ne!(f8(all[30]) * f8(all[31]), f8(octic(all[30], all[31], 7)));
}

/// Z^8 - c has no factor over F_q exactly if c is no square, since q is 1 mod 4. Then Z^(q^4) is -Z.
#[test]
fn f8_is_a_field_with_z_to_the_eighth_five() {
    let z = [0, 1, 0, 0, 0, 0, 0, 0];
    let step = |x: [u32; 8], c| {
        let bit = |r, i: u32| if Q >> i & 1 == 1 { octic(octic(r, r, c), x, c) } else { octic(r, r, c) };
        (0..23).rev().fold([1, 0, 0, 0, 0, 0, 0, 0], bit)
    };
    let four = |c| (0..4).fold(z, |x, _| step(x, c));
    assert!((1..8).fold(f8(z), |x, _| x * f8(z)) == f8([5, 0, 0, 0, 0, 0, 0, 0]) && Q % 4 == 1);
    assert_eq!((Fq(5).pow((Q - 1) / 2), four(5)), (-Fq::ONE, [0, Q - 1, 0, 0, 0, 0, 0, 0]));
    // Control: 4 is a square, and Z lies in a smaller field mod Z^8 - 4.
    assert_eq!(four(4), z);
}

#[test]
fn fq_sums_of_products_are_exact_past_one_word() {
    let last = Fq(Q - 1);
    for count in [0, 1, (1 << 18) - 1, 1 << 18, (1 << 18) + 1, (1 << 20) + 5] {
        assert_eq!(Fq::dot(&vec![last; count], &vec![last; count]).0, count as u32);
    }
    let draw = |name: &[u8]| crate::hash::g("test", &[name]).values::<Fq>(500);
    let (a, b) = (draw(b"a"), draw(b"b"));
    let plain = |count| a.iter().zip(&*b).take(count).fold(Fq::ZERO, |sum, (&a, &b)| sum + a * b);
    // The shorter vector sets the length. Control: one place fewer gives another sum.
    assert_eq!(
        [Fq::dot(&a, &b), Fq::dot(&a[..77], &b), Fq::dot(&a, &b[..77])],
        [plain(500), plain(77), plain(77)]
    );
    assert_ne!(plain(76), plain(77));
}

/// The sum of r^k times value k by one product after another.
fn plain_weighed<F: Extended>(r: F::Wide, values: &[F]) -> F::Wide {
    let of = |x: F| {
        let mut values = vec![F::ZERO; F::Wide::DEGREE];
        values[0] = x;
        F::Wide::read(&values, 0)
    };
    values.iter().rev().fold(F::Wide::default(), |sum, &x| (sum + of(x)) * r)
}

#[test]
fn weigh_gives_value_k_the_weight_r_to_the_k_through_all_vectors() {
    let (r, r_q) = (f4([3, 5, 7, 11]), f8([1, 2, 3, 4, 5, 6, 7, 8]));
    let (x, x_q): (Vec<_>, Vec<_>) = (0..1_000).map(|i| (Fp(i * i + 7), Fq(i as u32 * i as u32 + 7))).unzip();
    let apart = f4([13_930_826_488_585, 14_443_030_102_051, 284_645_601_506, 8_313_516_672_346]);
    let apart_q =
        f8([8_183_467, 6_293_281, 3_424_787, 5_815_223, 4_998_543, 1_998_435, 4_172_843, 7_215_425]);
    for cut in [0, 1, 255, 256, 257, 512, 999, 1_000] {
        assert_eq!((weigh(r, &x[..cut], &x[cut..]), weigh(r_q, &x_q[..cut], &x_q[cut..])), (apart, apart_q));
        assert_eq!(
            (weigh(r, &x[..cut], &[]), weigh(r_q, &x_q[..cut], &[])),
            (plain_weighed(r, &x[..cut]), plain_weighed(r_q, &x_q[..cut]))
        );
    }
    let top = (vec![Fp(P - 1); 700], vec![Fq(Q - 1); 700]);
    assert_eq!(weigh(f4([P - 1; 4]), &top.0, &[]), plain_weighed(f4([P - 1; 4]), &top.0));
    assert_eq!(weigh(f8([Q - 1; 8]), &top.1, &[]), plain_weighed(f8([Q - 1; 8]), &top.1));
    // Two errors that sum to 0 move the sum. Control: under the weight 1 they cancel.
    for [a, b] in [[0, 1], [0, 256], [255, 256], [256, 512], [3, 999]] {
        let mut moved = x.clone();
        (moved[a], moved[b]) = (x[a] + Fp::ONE, x[b] - Fp::ONE);
        assert!(weigh(r, &moved, &[]) != apart && weigh(F4::ONE, &moved, &[]) == weigh(F4::ONE, &x, &[]));
    }
}

/// The constants of the table and of inverse_root, which the code writes as numbers, follow from P.
#[test]
fn constants_of_the_roots_follow_from_p() {
    assert_eq!((P - 1) >> TWOS, ODD);
    assert_eq!((ODD % 2, (P - 1) % (1 << TWOS)), (1, 0));
    assert_eq!((HALF >> HALF_TOP, SLOTS), (1, 1 << 18));
    assert_eq!(WORD, (1u128 << 64) % P as u128);
    assert_ne!(TWOS, (P - 1).trailing_zeros() + 1);
}

/// The product in F_P[Y]/(Y^3 - c), by schoolbook multiplication on integers.
fn cubic(a: [u64; 3], b: [u64; 3], c: u128) -> [u64; 3] {
    let mut out = [0u128; 3];
    for (i, j) in (0..3).flat_map(|i| (0..3).map(move |j| (i, j))) {
        let term = a[i] as u128 * b[j] as u128 % P as u128 * if i + j >= 3 { c } else { 1 };
        out[(i + j) % 3] = (out[(i + j) % 3] + term) % P as u128;
    }
    out.map(|x| x as u64)
}

#[test]
fn f3_is_a_field_and_agrees_with_its_plain_form() {
    let f3 = |x: [u64; 3]| F3(x.map(Fp));
    let values =
        [[0, 0, 0], [1, 0, 0], [0, 1, 0], [P - 1, P - 1, P - 1], [3, P - 5, 1 << 43], [1 << 40, 7, P / 2]];
    for (a, b) in values.into_iter().flat_map(|a| values.map(|b| (a, b))) {
        assert_eq!(f3(a) * f3(b), f3(cubic(a, b, 7)));
        assert_eq!((f3(a) + f3(b) - f3(b), f3(a) + -f3(a)), (f3(a), F3::ZERO));
        assert_eq!(f3(a).scale(Fp(b[0])), f3(a) * F3::of(Fp(b[0])));
        assert!(a == [0; 3] || f3(a) * f3(a).inv() == F3::ONE);
    }
    assert_eq!(
        (F3::Y * F3::Y * F3::Y, F3::at(&[1, 2, 3, 4, 5, 6].map(Fp), 1)),
        (F3::of(Fp(7)), f3([4, 5, 6]))
    );
    // 3 divides P - 1 and 7 is no cube, so Y^3 - 7 has no root. Control: 8 is a cube.
    assert!((P - 1) % 3 == 0 && Fp(7).pow((P - 1) / 3) != Fp::ONE && Fp(8).pow((P - 1) / 3) == Fp::ONE);
    assert_ne!(f3(values[4]) * f3(values[5]), f3(cubic(values[4], values[5], 8)));
}

/// The roots of 1/4 are (P - 1)/2 and (P + 1)/2, so this value stands at the edge of the choice of root.
#[test]
fn the_root_of_a_quarter_is_the_one_below_the_half() {
    let quarter = Fp(4).inv();
    assert_eq!(quarter.inverse_root().map(|u| (u * quarter).0), Some(P / 2));
    assert_eq!(Fp::inverse_roots(&[quarter; 9]), [-Fp(2); 9]);
}
