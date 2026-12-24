use super::*;
use graupel_fhe::opening::{DEGREE, PRIMES, Ring};
use moulin_core::ntt;
use std::sync::LazyLock;

static MAPS: LazyLock<Maps> = LazyLock::new(maps);

/// A small deterministic generator for test inputs.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn small(&mut self, count: usize, width: i64) -> Vec<i64> {
        (0..count).map(|_| (self.next() % (2 * width as u64 + 1)) as i64 - width).collect()
    }
}

/// points_small on plain values.
fn points(x: &[i64]) -> Vec<Vec<Fp>> {
    let mut slots: Vec<Fp> = x.iter().map(|&v| Fp::from_i64(v)).collect();
    ntt::forward_each(&mut slots);
    (0..POINTS)
        .map(|k| {
            (0..ROW)
                .map(|t| (0..UNITS).fold(Fp::ZERO, |s, j| s + MAPS.to_points[k][j] * slots[ROW * j + t]))
                .collect()
        })
        .collect()
}

/// from_points_small on plain values, as centred integers.
fn from_points(values: &[Vec<Fp>]) -> Vec<i64> {
    let mut slots = vec![Fp::ZERO; UNITS * ROW];
    for j in 0..UNITS {
        for t in 0..ROW {
            slots[ROW * j + t] = (0..POINTS).fold(Fp::ZERO, |s, k| s + MAPS.from_points[j][k] * values[k][t]);
        }
    }
    ntt::inverse_each(&mut slots);
    slots.iter().map(|v| v.centred()).collect()
}

#[test]
fn products_at_points_meet_the_small_rings_product() {
    // The control multiplies with one point's value off by one, which must change the product.
    let mut r = Rng(7);
    let (x, y) = (r.small(DEGREE, 1), r.small(DEGREE, 1));
    let ring = Ring::new();
    let product = ring.residues(&ring.mul(&ring.from_integers(&x), &ring.from_integers(&y)), DEGREE);
    let p = PRIMES[0] as i64;
    let expected: Vec<i64> = (0..DEGREE)
        .map(|i| {
            let v = product[i] as i64;
            if v > p / 2 { v - p } else { v }
        })
        .collect();
    let (px, py) = (points(&x), points(&y));
    let mut at: Vec<Vec<Fp>> = (0..POINTS).map(|k| (0..ROW).map(|t| px[k][t] * py[k][t]).collect()).collect();
    assert_eq!(from_points(&at), expected);
    at[5][3] = at[5][3] + Fp::ONE;
    assert_ne!(from_points(&at), expected);
}

#[test]
fn the_maps_invert_where_they_should() {
    // Points of x then back gives x, for any x: the product with the unit.
    let mut r = Rng(11);
    let x = r.small(DEGREE, 40);
    assert_eq!(from_points(&points(&x)), x);
    let parts = product(&MAPS.to_parts, &MAPS.from_parts);
    for i in 0..PARTS {
        for j in 0..PARTS {
            assert!(parts[i][j] == if i == j { Fp::ONE } else { Fp::ZERO });
        }
    }
}

/// points_main on plain values: 119 vectors of 1,024 slots, part after part.
fn points_main_plain(x: &[i64]) -> Vec<Vec<Fp>> {
    let mut slots: Vec<Fp> = x.iter().map(|&v| Fp::from_i64(v)).collect();
    ntt::forward_each(&mut slots);
    let block = ROW * UNITS;
    let mut at_roots = vec![Fp::ZERO; PARTS * block];
    for r in 0..PARTS {
        for i in 0..block {
            at_roots[block * r + i] =
                (0..PARTS).fold(Fp::ZERO, |s, a| s + MAPS.to_parts[r][a] * slots[block * a + i]);
        }
    }
    (0..POINTS)
        .map(|k| {
            let mut v = Vec::with_capacity(PARTS * ROW);
            for r in 0..PARTS {
                for t in 0..ROW {
                    v.push(
                        (0..UNITS).fold(Fp::ZERO, |s, j| {
                            s + MAPS.to_points[k][j] * at_roots[block * r + ROW * j + t]
                        }),
                    );
                }
            }
            v
        })
        .collect()
}

/// from_points_main on plain values, as centred integers.
fn from_points_main_plain(values: &[Vec<Fp>]) -> Vec<i64> {
    let block = ROW * UNITS;
    let mut out = vec![Fp::ZERO; PARTS * block];
    for a in 0..PARTS {
        for j in 0..UNITS {
            for t in 0..ROW {
                let mut sum = Fp::ZERO;
                for r in 0..PARTS {
                    let unit = (0..POINTS)
                        .fold(Fp::ZERO, |s, k| s + MAPS.from_points[j][k] * values[k][ROW * r + t]);
                    sum = sum + MAPS.from_parts[a][r] * unit;
                }
                out[block * a + ROW * j + t] = sum;
            }
        }
    }
    ntt::inverse_each(&mut out);
    out.iter().map(|v| v.centred()).collect()
}

#[test]
fn products_at_points_meet_the_main_rings_product() {
    // R1 = R2[zeta_5], with part a on zeta_5^(2^a) and 1 = -(sum of the four parts' units).
    let mut r = Rng(13);
    let (x, y) = (r.small(PARTS * DEGREE, 1), r.small(PARTS * DEGREE, 1));
    let ring = Ring::new();
    let p = PRIMES[0] as i64;
    let exponent = [1usize, 2, 4, 3];
    let mut expected = vec![0i64; PARTS * DEGREE];
    for a in 0..PARTS {
        for b in 0..PARTS {
            let xa = ring.from_integers(&x[DEGREE * a..DEGREE * (a + 1)]);
            let yb = ring.from_integers(&y[DEGREE * b..DEGREE * (b + 1)]);
            let prod = ring.residues(&ring.mul(&xa, &yb), DEGREE);
            let s = (exponent[a] + exponent[b]) % 5;
            for i in 0..DEGREE {
                let v = prod[i] as i64;
                let v = if v > p / 2 { v - p } else { v };
                if s == 0 {
                    for c in 0..PARTS {
                        expected[DEGREE * c + i] -= v;
                    }
                } else {
                    let c = exponent.iter().position(|&e| e == s).unwrap();
                    expected[DEGREE * c + i] += v;
                }
            }
        }
    }
    let (px, py) = (points_main_plain(&x), points_main_plain(&y));
    let at: Vec<Vec<Fp>> =
        (0..POINTS).map(|k| (0..PARTS * ROW).map(|t| px[k][t] * py[k][t]).collect()).collect();
    assert_eq!(from_points_main_plain(&at), expected);
}

#[test]
fn the_constants_are_the_least_generator_and_the_cyclotomic_polynomial() {
    let generates = |g: i64| {
        [2, 3, 5, moulin_core::field::Q as u64].iter().all(|&p| Fp::from_i64(g).pow((P - 1) / p) != Fp::ONE)
    };
    assert_eq!((2..).find(|&g| generates(g)), Some(GENERATOR));
    assert!(root(120).pow(120) == Fp::ONE);
    // The polynomial times (Z^7 - 1)(Z^11 - 1) = Z^18 - Z^11 - Z^7 + 1 is Z^78 - Z^77 - Z + 1.
    let mut times = [0; 79];
    for (d, c) in CYCLOTOMIC.into_iter().enumerate() {
        [(18, 1), (11, -1), (7, -1), (0, 1)].into_iter().for_each(|(e, sign)| times[d + e] += sign * c);
    }
    let mut due = [0; 79];
    (due[78], due[77], due[1], due[0]) = (1, -1, -1, 1);
    assert_eq!(times, due);
}
