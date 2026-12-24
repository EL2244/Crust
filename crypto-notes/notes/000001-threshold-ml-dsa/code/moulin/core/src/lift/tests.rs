use super::*;
use crate::field::Scalar;

fn round_to_q_exact(x: u64, dither: i128) -> u64 {
    (2 * (Q as i128 * x as i128 + dither) + P).div_euclid(2 * P).rem_euclid(Q as i128) as u64
}

fn numerator(x: u64, dither: i128) -> i128 {
    2 * (Q as i128 * x as i128 + dither) + P + 2 * P * Q as i128
}

fn near_multiples(x: u64) -> Vec<i128> {
    let base = numerator(x, 0);
    let k = (base + P) / (2 * P);
    [k - 1, k, k + 1].map(|k| (k * 2 * P + 1 - base) / 2).to_vec()
}

#[test]
fn round_to_q_is_the_rounded_quotient_at_the_edges_of_x_and_of_the_dither() {
    let p = Fp::MODULUS;
    let mut xs = vec![0, 1, 2, p / 2, p / 2 + 1, p - 2, p - 1];
    // Values of x at which q x sits next to a multiple of P/2, where halves round.
    for k in [1u64, 2, 3, 1_000, 4_190_207, 8_380_416] {
        let at = (k as u128 * p as u128 / (2 * Q as u128)) as u64;
        xs.extend([at.saturating_sub(1), at, at + 1].into_iter().filter(|&x| x < p));
    }
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    for _ in 0..2_000 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        xs.push(seed % p);
    }
    let dithers =
        [0, 1, -1, P / 2, -P / 2, P, -P, 1 << 55, -(1 << 55), DITHER_BOUND - 1, -(DITHER_BOUND - 1)];
    let (mut uncentred_differs, mut checked) = (0, 0);
    for &x in &xs {
        for dither in dithers.into_iter().chain(near_multiples(x)) {
            assert_eq!(
                round_to_q(Fp::reduce(x), dither).value() as u64,
                round_to_q_exact(x, dither),
                "x {x}, dither {dither}"
            );
            // Control: the residue of -q x - dither read in [0, P), not centred, gives another y wherever it lies above P/2.
            let residue = (-(Q as i128) * x as i128 - dither).rem_euclid(P);
            uncentred_differs +=
                ((dither + residue).rem_euclid(Q as i128) as u64 != round_to_q_exact(x, dither)) as usize;
            checked += 1;
        }
    }
    assert!(uncentred_differs > checked / 4, "{uncentred_differs} of {checked}");
}

#[test]
fn phase_is_the_rounded_fraction_on_every_value_mod_q() {
    let (mut floors_differ, mut short_differs) = (0, 0);
    for w in 0..Q as u64 {
        let want = ((((w as u128) << 15) + Q as u128) / (2 * Q as u128)) as u64 & 0x3fff;
        assert_eq!(phase(Fq::reduce(w)) as u64, want, "w {w}");
        let short = ((((w as u128) << 15) + Q as u128) * (RECIPROCAL - (1 << 16)) as u128) >> 63;
        short_differs += (short as u64 & 0x3fff != want) as u64;
        floors_differ += ((((w as u128) << 14) / Q as u128) as u64 & 0x3fff != want) as u64;
    }
    // The phase of 0 is 0, and the last values round to 2^14, which is 0 mod 2^14 too.
    assert_eq!((phase(Fq::reduce(0)), phase(Fq::reduce(Q as u64 - 1))), (0, 0));
    // Control: rounding down in place of to the nearest value differs on about half of all values.
    assert!(floors_differ > Q as u64 / 3, "{floors_differ}");
    // Control: a reciprocal that is short by one part in 2^23 gives another value somewhere.
    assert!(short_differs > 0);
}
