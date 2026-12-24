//! After the final check of a batch: the lift of each nonce from mod P to mod q, the masked commitment that each party
//! sends ahead, and the values that all attempts read.
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::{LEN_K, LEN_L, Matrix, PublicKey};
use moulin_core::lift::{phase, round_to_q};
use moulin_core::ntt::{self, N};
use moulin_core::params::{POLYNOMIALS, Params};
use moulin_core::pick::OffsetTable;
use moulin_core::secret::Secret;

use crate::mac::KEYS;
use crate::online::{Attempt, AttemptRows, Loaded, PACKED};
use crate::placement::GRAM;

/// Turns the slots of x into Lambda (x + pad) by coefficient.
pub fn scale_up(x: &mut [Fp], pad: &[Fp], params: &Params) {
    for b in 0..POLYNOMIALS {
        ntt::inverse(&mut x[N * b..N * b + N]);
        let lift = Fp::reduce(params.lift(N * b));
        for i in N * b..N * b + N {
            x[i] = (x[i] + pad[i]) * lift;
        }
    }
}

/// One attempt at a party, on fresh dithers for y and y'. With x_i its share of the masks that carry x plus a
/// zero-share, it forms y_i = round((q [Lambda x_i]_P + e_i) / P) mod q and w_i = A y_i + y'_i. It gives y_i, and the
/// values that it sends: w_i rounded to 14 bits, two coefficients in one value, less its share of the masks on the
/// digit rows.
pub fn hide_commitment(
    params: &Params,
    a: &Matrix,
    rows: &AttemptRows,
    zero_share: &[Fp],
    dither: &[i64],
    dither_2: &[i64],
) -> (Secret<Vec<Fq>>, Secret<Vec<Fp>>) {
    assert!(
        zero_share.len() == COORDINATES && dither.len() == LEN_L && dither_2.len() == LEN_K,
        "one a coefficient"
    );
    let mut x = Secret::new(Vec::with_capacity(COORDINATES));
    for n in 0..COORDINATES {
        x.push(rows.test.mask(0, n));
    }
    scale_up(&mut x, zero_share, params);
    let mut y = Secret::new(Vec::with_capacity(LEN_L));
    for i in 0..LEN_L {
        y.push(round_to_q(x[i], dither[i] as i128));
    }
    let mut w = a.times(&y);
    for i in 0..LEN_K {
        w[i] = w[i] + round_to_q(x[LEN_L + i], dither_2[i] as i128);
    }
    let mut sent = Secret::new(Vec::with_capacity(PACKED));
    for i in 0..PACKED {
        let packed = phase(w[2 * i]) as u64 | (phase(w[2 * i + 1]) as u64) << 21;
        sent.push(Fp::reduce(packed) - rows.digits.mask(i / KEYS, i % KEYS));
    }
    (y, sent)
}

/// The attempt as the online rounds take it, with the sums that the coordinator returned for its masked commitment. The
/// ties of x are the public part of x, which lifts with no dither.
pub fn attempt(params: &Params, rows: AttemptRows, y: Secret<Vec<Fq>>, sums: &[Fp]) -> Attempt {
    let mut x = Vec::with_capacity(COORDINATES);
    for n in 0..COORDINATES {
        x.push(rows.test.tie(0, n));
    }
    scale_up(&mut x, &[Fp::ZERO; COORDINATES], params);
    let mut public = Vec::with_capacity(COORDINATES);
    for n in 0..COORDINATES {
        public.push(round_to_q(x[n], 0));
    }
    Attempt { masked_w: sums.to_vec(), public, y, rows }
}

/// What all attempts read, from the sums d that loading returned: the key is its masks plus d.
pub fn loaded(key: &PublicKey, params: &Params, d: &[Fp]) -> Loaded {
    let mut slots = d[..COORDINATES].to_vec();
    ntt::forward_each(&mut slots);
    let gram = d[COORDINATES..COORDINATES + GRAM].to_vec();
    Loaded { key: key.clone(), table: OffsetTable::new(key.matrix()), params: *params, slots, gram }
}
