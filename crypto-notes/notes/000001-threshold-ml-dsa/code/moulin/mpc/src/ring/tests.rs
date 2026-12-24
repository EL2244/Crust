use num_bigint::BigInt;

use super::prime::power;
use super::slot::ZETA;
use super::*;
use crate::field::{Fp, P};
use crate::testing::tape;

fn big(x: I192) -> BigInt {
    BigInt::from_signed_bytes_le(&x.0.map(u64::to_le_bytes).concat())
}

/// Integers of size up to 2^bits, which start with both extremes.
fn integers(name: &str, bits: u32, count: usize) -> Vec<i64> {
    let mut stream = tape(name);
    let random = (2..count).map(|_| i64::from_le_bytes(stream.bytes()) >> (63 - bits));
    [1 << bits, -1 << bits].into_iter().chain(random).collect()
}

/// The product in Z[Z]/(Z^d + 1).
fn schoolbook(x: &[i64], y: &[i64]) -> Vec<i128> {
    let (d, mut out) = (x.len(), vec![0; x.len()]);
    for (i, j) in (0..d).flat_map(|i| (0..d).map(move |j| (i, j))) {
        out[(i + j) % d] += if i + j < d { 1 } else { -1 } * x[i] as i128 * y[j] as i128;
    }
    out
}

#[test]
fn products_are_exact_on_one_two_and_three_primes() {
    for (d, bits) in [(4, 28), (8, 28), (128, 26), (256, 55), (1_024, 55)] {
        let (x, y, size) = (integers("x", bits, d), integers("y", bits, d), 2 * bits + d.ilog2());
        let product = |size| {
            let mut sum = Sums::zero(d, size, d);
            sum.add_product(&Evals::of(d, size, &x), &Evals::of(d, size, &y));
            sum
        };
        let (want, mut residues) = (schoolbook(&x, &y), vec![0; d]);
        match product(size).primes {
            1 => {
                assert_eq!(product(size).words().iter().map(|&x| x as i64 as i128).collect::<Vec<_>>(), want)
            }
            _ => assert_eq!(product(size).integers().to_vec(), want),
        }
        for (size, prime) in [(size, PRIMES[0]), (181, PRIMES[1]), (size, FIELD)] {
            product(size).residues(prime, &mut residues);
            assert!(want.iter().zip(&residues).all(|(x, &r)| x.rem_euclid(prime.value as i128) == r as i128));
        }
    }
}

#[test]
fn the_largest_sums_fit_and_larger_ones_do_not() {
    let square = |bits: u32, size| {
        let (x, mut sum) = (Evals::of(128, size, &vec![1 << bits; 128]), Sums::zero(128, size, 128));
        sum.add_product(&x, &x);
        sum
    };
    assert_eq!(square(26, 59).words()[127], 1 << 59);
    assert_eq!(square(56, 120).integers()[127], 1 << 119);
    assert_ne!(square(27, 59).words()[127], 1 << 61);
}

#[test]
fn inner_products_sum_the_products_of_parts() {
    for degree in [BASE, ESCROW] {
        let (f, x, parts) = (integers("f", 40, 4 * degree), integers("x", 40, 2 * degree), degree / BASE);
        let mut sum = Sums::zero(BASE, 100, 2 * BASE);
        sum.add_inner(&Evals::of_parts(degree, 100, &f), &Evals::of_parts(degree, 100, &x));
        let part = |v: &[i64], k: usize| {
            Vec::from_iter((0..BASE).map(|m| v[k / parts * degree + parts * m + k % parts]))
        };
        let row = |r: usize| (0..2 * parts).map(move |k| (2 * parts * r + k, k));
        let total = |r, m| row(r).map(|(a, b)| schoolbook(&part(&f, a), &part(&x, b))[m]).sum::<i128>();
        let got = sum.integers();
        [(0, 0), (0, 127), (1, 5)].into_iter().for_each(|(r, m)| assert_eq!(got[BASE * r + m], total(r, m)));
    }
}

#[test]
fn slots_are_values_at_odd_powers_and_come_back() {
    let x = integers("x", 50, N);
    let at = |c: u64| {
        x.iter().rev().fold(Fp::ZERO, |y, &x| y * Fp::reduce(power(ZETA, 2 * c + 1, P)) + Fp::from_i64(x))
    };
    let values = slots(&x);
    assert!([values[0], values[1], values[N - 1]] == [at(0), at(1), at(N as u64 - 1)]);
    let back = from_slots(&values);
    assert!((0..N).all(|i| Fp::from_i64(back[i]) == Fp::from_i64(x[i]) * Fp::from_i64(N as i64)));
    assert!(back.iter().all(|x| x.unsigned_abs() <= P / 2));
}

#[test]
fn residues_lift_scale_and_multiply() {
    for modulus in [Modulus::Q1, Modulus::Q2, Modulus::Q3, Modulus::Rest] {
        let (values, m) = (integers("v", 60, 256), big(modulus.value()));
        let mut x = Residues::of(modulus, &values);
        assert!((0..256).all(|i| big(x.centred(i)) == values[i].into()));
        x.scale(I192::pow2(150));
        assert!((0..256).all(|i| big(x.lift(i)) == (((BigInt::from(values[i]) << 150) % &m) + &m) % &m));
        assert!(Residues::read(modulus, 256, &x.write()).same(&x));
        let (f, y) = (integers("f", 30, 128), integers("y", 13, 128));
        let product = Residues::of(modulus, &f).times(&Factor::new(128, &y, 13));
        assert!(product.same(&Residues::of_wide(modulus, &schoolbook(&f, &y))));
    }
}

#[test]
fn wide_integers_agree_with_big_ones() {
    let (words, wrap) = (integers("w", 62, 64), |x: BigInt| {
        ((x + (BigInt::from(1) << 191)) & ((BigInt::from(1) << 192) - 1)) - (BigInt::from(1) << 191)
    });
    for w in words.chunks(4) {
        let (x, k) = (I192([w[0] as u64, w[1] as u64, (w[2] >> 4) as u64]), (w[3] as i128) << 40);
        assert_eq!(big(x.mul_i128(k)), wrap(big(x) * k));
        assert_eq!(big(x.mul_i64(w[3])), wrap(big(x) * w[3]));
        assert_eq!([big(x.shr(70)), big(x.shl(70))], [big(x) >> 70, wrap(big(x) << 70)]);
        assert_eq!(x.above(I192::pow2(180)) != 0, big(x).magnitude() > big(I192::pow2(180)).magnitude());
        assert_eq!(FIELD.of_big(x), Fp::from_i64((big(x) % P).try_into().unwrap()).value());
    }
}

#[test]
fn a_draw_stops_after_its_tries() {
    let stream = |refused: usize| {
        let mut bytes = vec![0xff; 7 * refused];
        bytes.extend([5, 0, 0, 0, 0, 0, 0]);
        crate::hash::Stream::given(bytes)
    };
    assert_eq!(PRIMES[0].draw(&mut stream(TRIES - 1)), 5);
    let mut spent = stream(TRIES);
    assert_eq!([PRIMES[0].draw(&mut spent), PRIMES[0].draw(&mut spent)], [0, 5]);
}
