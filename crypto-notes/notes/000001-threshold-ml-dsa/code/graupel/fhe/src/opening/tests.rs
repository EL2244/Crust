use super::*;
use crate::testing::{Rng, centred_values};
use num_bigint::{BigInt, BigUint};

/// The product of two elements by the definition of the ring. The basis element of row 10 b + c is
/// zeta_7^(3^b) zeta_11^(2^c), and the power 0 of a root of unity is minus the sum of the others.
fn schoolbook(a: &[(usize, i64)], x: &[i64]) -> Vec<i64> {
    let product = |r: usize, i: usize, j: usize| -> Vec<(usize, i64)> {
        let e = (power_of_generator(r, i) + power_of_generator(r, j)) % r;
        let log = (0..r - 1).find(|&k| power_of_generator(r, k) == e);
        log.map_or((0..r - 1).map(|k| (k, -1)).collect(), |k| vec![(k, 1)])
    };
    let mut out = vec![0; DEGREE];
    for &(at, value) in a {
        for (j, &y) in x.iter().enumerate() {
            let (power, term) = (at % ROW + j % ROW, value * y);
            let term = if power < ROW { term } else { -term };
            for (b, s) in product(7, at / ROW / 10, j / ROW / 10) {
                for (c, t) in product(11, at / ROW % 10, j / ROW % 10) {
                    out[(10 * b + c) * ROW + power % ROW] += s * t * term;
                }
            }
        }
    }
    out
}

fn small(ring: &Ring, slots: &[u32]) -> Vec<i64> {
    centred_values(&ring.residues(slots, DEGREE), &PRIMES).iter().map(|x| i64::try_from(x).unwrap()).collect()
}

#[test]
fn products_follow_the_definition_of_the_ring() {
    let (ring, mut r) = (Ring::new(), Rng(1));
    let x = Vec::from_iter((0..DEGREE).map(|_| r.below(2_001) as i64 - 1_000));
    let terms = [(3, 5), (31 * ROW + 200, -7), (59 * ROW + 255, 11)];
    let mut a = vec![0; DEGREE];
    terms.iter().for_each(|&(at, value)| a[at] = value);
    let found = small(&ring, &ring.mul(&ring.from_integers(&a), &ring.from_integers(&x)));
    assert_eq!(found, schoolbook(&terms, &x));
    assert_ne!(found, schoolbook(&terms[..2], &x), "control");
    let unit = ring.from_integers(&Vec::from_iter((0..DEGREE).map(|i| i64::from(i % ROW == 0))));
    assert!(ring.plain(&unit).iter().all(|&v| v == 1), "the unit is 1 at each slot");
    assert_eq!(ring.from_plain(&ring.plain(&unit)), unit);
}

#[test]
fn sums_and_multiples_take_any_length() {
    let ring = Ring::new();
    for n in [1, 16, 40] {
        let below = |gap: u64, step: u64| {
            Vec::from_iter((0..LIMBS * n).map(|j| (PRIMES[j / n] - gap - step * j as u64) as u32))
        };
        let (mut a, b) = (below(1, 3), below(1, 7));
        ring.add(&mut a, &b);
        ring.scale(&mut a, &[5; LIMBS]);
        ring.subtract(&mut a, &b);
        assert!(a == below(9, 43) && a != below(9, 44));
        assert_eq!(a, *ring.combine(&[below(1, 3), b].map(Words::new), &[[5; LIMBS], [4; LIMBS]]));
    }
}

#[test]
fn integers_scales_and_fractions_follow_long_arithmetic() {
    let ring = Ring::new();
    let x =
        [0, 1, -1, PRIMES[0] as i64, -(PRIMES[3] as i64), (1 << 62) - 1, 1 - (1 << 62), 123_456_789_012_345];
    let back = centred_values(&ring.residues(&ring.from_integers(&x), x.len()), &PRIMES);
    assert_eq!(back, x.map(BigInt::from));

    let q: BigUint = PRIMES.iter().map(|&p| BigUint::from(p)).product();
    for (num, den) in [(1, 8_380_417), (123_456_789_012, 769u64.pow(4)), (768, 769), (3, 1 << 11)] {
        let due = |add: u64| PRIMES.map(|p| u64::try_from((&q * num + add) / den % p).unwrap());
        assert_eq!(ring.scaled(num, den), due(den / 2));
        assert_ne!(due(0), due(den - 1), "control: the rounding matters");
    }

    let mut r = Rng(2);
    let values = Vec::from_iter((0..64).map(|_| (&q * r.word() * r.word() * r.word()) >> 192));
    let residues = Vec::from_iter(PRIMES.iter().flat_map(|&p| values.iter().map(move |x| x % p)));
    let residues = Vec::from_iter(residues.into_iter().map(|x: BigUint| u32::try_from(x).unwrap()));
    let found = ring.residue_fractions(&residues);
    assert_eq!(found, ring.fractions(&ring.from_residues(&residues), 64));
    let gap = |(x, &f): (&BigUint, &u128)| u128::try_from((x << 128) / &q).unwrap().wrapping_sub(f);
    assert!(values.iter().zip(found.iter()).map(gap).all(|gap| gap <= 6));
}

#[test]
fn the_lock_coefficients_fill_the_columns_of_the_matrix_product() {
    let (ring, mut r) = (Ring::new(), Rng(3));
    let x = Vec::from_iter((0..DEGREE).map(|_| r.below(1 << 40) as i64));
    let read = ring.lock_coefficients(&ring.from_integers(&x));
    let values = Vec::from_iter((0..LOCK_KEY_LEN).map(|i| x[i / STRIDE * ROW + i % STRIDE]));
    assert_eq!(centred_values(&read, &PRIMES), Vec::from_iter(values.iter().map(|&v| BigInt::from(v))));

    let matrix =
        vec![Vec::from_iter((0..4).map(|_| Vec::from_iter((0..ROW).map(|_| r.below(769) as i64 - 384))))];
    let scale = [1, 2, 3, 4];
    let mut due = vec![0; ROW];
    for (column, a) in matrix[0].iter().enumerate() {
        for (i, j) in (0..ROW * COLUMN).map(|k| (k / COLUMN, k % COLUMN)) {
            let term = a[i] * scale[column] as i64 * values[column * COLUMN + j];
            due[(i + j) % ROW] += if i + j < ROW { term } else { -term };
        }
    }
    let found = ring.multiply_columns(&ring.multipliers(&matrix, &scale), &[read]);
    let fractions = |due: &[i64]| ring.fractions(&ring.from_integers(due), ROW);
    assert_eq!(found, fractions(&due));
    let large = ring.scaled(1, 3);
    let mut moved = Ciphertext { c0: ring.from_integers(&due), c1: zeros(LIMBS * DEGREE) };
    ring.add_constant(&mut moved, 1, 3);
    assert_ne!(found, ring.fractions(&moved.c0, ROW), "control: a constant shows");
    assert_eq!(
        ring.residues(&moved.c0, 1)[0] as i64,
        (due[0] + large[0] as i64).rem_euclid(PRIMES[0] as i64)
    );
}
