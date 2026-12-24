//! Share conversion: from shares of s1 mod P to Shamir shares mod q.
//!
//! Shares mod P do not reduce mod q. So each party also deals wide integers wm mod q. After the final check the parties
//! open dq = s1 - wm, which is a small integer mod P, and each receiver adds it mod q to its dealt share of wm. No MAC
//! covers the dealt values, so 21 weighted sums of s1 open under MACs, on weights cw_j from a seed that opens after dq,
//! and must fit the receivers' shares.
use moulin_core::field::{F3, Fp, Fq, P, Scalar};
use moulin_core::hash::{Digest, Stream, g};

use crate::hash::uniform;
use moulin_core::pack::write_values;
use moulin_core::secret::Secret;

use crate::labels;
use crate::mac::{KEYS, Opening, Placed, Rows, power};
use crate::program::{Program, Wires};
use crate::{Abort, check};

/// The values of s1, and the 21 values mb_j, each with its wide mask.
pub const BASE: usize = 1_280;
pub const CHECKS: usize = 21;
pub const WIDE: usize = BASE + CHECKS;
/// The rows of the late seed hold twelve values.
pub const SEED: usize = 12;

/// The weight vectors cw_j, entries in [-128, 128).
pub type Weights = Vec<[i16; BASE]>;

/// A wide value mod the field, with no branch or division on it. A multiple of the modulus near 2^62 makes it positive.
pub fn of_wide<F: Scalar>(w: i128) -> F {
    let offset = (1 << 62) / F::MODULUS * F::MODULUS;
    F::reduce(offset.wrapping_add(w as u64))
}

/// Lets the first 1,280 masks of each conversion row carry the first 1,280 of these values: s1, or its masks.
pub fn carry(program: &mut Program, rows: &mut Placed, values: Wires) {
    let mut each = Vec::with_capacity(BASE);
    for k in 0..BASE {
        each.push(Wires::repeat(program.at(values, k), rows.rows()));
    }
    rows.carry_in_rows(program, 0, &each);
}

/// What a party sends, before the zero-share: the value that conversion row 0 carries at each of its first
/// 1,280 masks (s1, or s1(m) in a resharing), then the 21 bare masks mb, each less its wide mask.
pub fn masked(rows: &Rows, wide: &[i128]) -> Secret<Vec<Fp>> {
    assert!(wide.len() == WIDE, "wm and wb");
    let mut values = Secret::new(Vec::with_capacity(WIDE));
    for k in 0..BASE {
        values.push(rows.value(0, k) - of_wide(wide[k]));
    }
    for l in 0..CHECKS {
        values.push(rows.value(l / KEYS, BASE + l % KEYS) - of_wide(wide[BASE + l]));
    }
    values
}

/// cw_j: 1,280 bytes of G on the session name, the late seed and j, each less 128.
fn weight_vector(sid: &Digest, seed: &[u8], j: u16) -> [i16; BASE] {
    centred_bytes(g(labels::CONVERT, &[sid, seed, &j.to_le_bytes()]).bytes())
}

fn centred_bytes(bytes: [u8; BASE]) -> [i16; BASE] {
    let mut out = [0; BASE];
    for k in 0..BASE {
        out[k] = bytes[k] as i16 - 128;
    }
    out
}

/// The 21 weight vectors.
pub fn weights(sid: &Digest, seed: &[Fp]) -> Weights {
    let (bytes, mut weights) = (write_values(seed), Vec::with_capacity(CHECKS));
    for j in 0..CHECKS {
        weights.push(weight_vector(sid, &bytes, j as u16));
    }
    weights
}

/// rho, from the seed's first ten values read as a number in base P, low digit first, mod 2^256.
pub fn rho(seed: &[Fp]) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    let mut d = 10;
    while d > 0 {
        d -= 1;
        // bytes = bytes P + digit, mod 2^256, one byte at a time with a carry.
        let mut carry = seed[d].value() as u128;
        for i in 0..32 {
            carry += bytes[i] as u128 * P as u128;
            bytes[i] = carry as u8;
            carry >>= 8;
        }
    }
    bytes
}

/// The inner product of a weight vector with x.
fn dot<F: Scalar>(weights: &[i16; BASE], x: &[F]) -> F {
    let mut sum = F::ZERO;
    for k in 0..BASE {
        sum = sum + F::small(weights[k] as i64) * x[k];
    }
    sum
}

/// dq, from the summed openings: each sum of the first 1,280 plus the public shift of s1 from the base, centred mod P
/// and read mod q. The shift is 0 in key generation, and s1(d) in a resharing.
pub fn dq(sums: &[Fp], shift: &[Fp]) -> Vec<Fq> {
    assert!(
        sums.len() == WIDE && shift.len() == BASE,
        "the sums of the base and of mb, and a shift of the base"
    );
    let mut out = Vec::with_capacity(BASE);
    for k in 0..BASE {
        out.push(Fq::from_i64((sums[k] + shift[k]).centred()));
    }
    out
}

/// Row g opens Xi_j = <cw_j, s1> + mb_j - db_j for j = 3g to 3g + 2 as one element. Its first masks carry s1 less the
/// public shift, and the db_j are the last 21 sums.
pub fn claims(rows: Rows, weights: &Weights, sums: &[Fp], shift: &[Fp]) -> Opening {
    let (count, masks) = (rows.rows(), BASE + KEYS);
    let (mut factors, mut constants) = (Vec::with_capacity(count * masks), vec![F3::ZERO; count]);
    for i in 0..count * masks {
        let (j, k) = (KEYS * (i / masks), i % masks);
        if k < BASE {
            let own = [weights[j][k] as i64, weights[j + 1][k] as i64, weights[j + 2][k] as i64];
            factors.push(F3([Fp::from_i64(own[0]), Fp::from_i64(own[1]), Fp::from_i64(own[2])]));
        } else {
            factors.push(power(k - BASE));
        }
    }
    for j in 0..CHECKS {
        constants[j / KEYS].0[j % KEYS] = dot(&weights[j], shift) - sums[BASE + j];
    }
    rows.combine(factors, &constants)
}

/// The values <cw_j, f> + fb_j mod q that a receiver lists, from what it was dealt: f and then fb.
pub fn listed(weights: &Weights, dealt: &[Fq]) -> Vec<Fq> {
    let mut out = Vec::with_capacity(CHECKS);
    for l in 0..CHECKS {
        out.push(dot(&weights[l], &dealt[..BASE]) + dealt[BASE + l]);
    }
    out
}

/// The test of conversion: for each j, the opened Xi_j centred mod P less <cw_j, dq> at the point 0 and the
/// receivers' listed values at their points 1, 2, 3 and so on lie on one polynomial of degree below t mod q.
pub fn test(opened: &[Fp], weights: &Weights, dq: &[Fq], listed: &[Fq], t: usize) -> Result<(), Abort> {
    let mut points = Vec::with_capacity(CHECKS + listed.len());
    for l in 0..CHECKS {
        points.push(Fq::from_i64(opened[l].centred()) - dot(&weights[l], dq));
    }
    points.extend_from_slice(listed);
    check(Abort::DegreeModQ, low_degree(points, CHECKS, t))
}

/// A receiver's share: the first values that it was dealt, each plus its public shift.
pub fn shifted<F: Scalar>(dealt: &[F], shift: &[F]) -> Secret<Vec<F>> {
    let mut out = Secret::new(Vec::with_capacity(shift.len()));
    for i in 0..shift.len() {
        out.push(dealt[i] + shift[i]);
    }
    out
}

/// Whether lists of values at the points 0, 1, 2 and so on, held point by point, lie on polynomials of degree below t.
/// On points in a row this holds exactly if all differences of order t are 0.
pub fn low_degree<F: Scalar>(mut points: Vec<F>, lists: usize, t: usize) -> bool {
    for _ in 0..t {
        let mut next = Vec::with_capacity(points.len() - lists);
        for i in 0..points.len() - lists {
            next.push(points[i + lists] - points[i]);
        }
        points = next;
    }
    let mut zero = true;
    for i in 0..points.len() {
        zero = zero && points[i] == F::ZERO;
    }
    zero
}

/// One step of Horner's rule on a vector: (point + coefficient) x.
fn horner<F: Scalar>(point: &mut [F], coefficients: &[F], x: F) {
    for i in 0..point.len() {
        point[i] = (point[i] + coefficients[i]) * x;
    }
}

/// Shamir shares at the points 1 to n of each value, on polynomials of degree below t. The stream gives the higher
/// coefficients, those of degree t - 1 first.
pub fn share_out<F: Scalar>(
    values: &[F],
    t: usize,
    n: usize,
    stream: &mut Stream,
) -> Result<Vec<Secret<Vec<F>>>, Abort> {
    let (mut points, mut drawn) = (Vec::with_capacity(n), true);
    for _ in 0..n {
        points.push(Secret::new(vec![F::ZERO; values.len()]));
    }
    for _ in 1..t {
        drawn &= next_degree(&mut points, values.len(), stream).is_ok();
    }
    check(Abort::Draw, drawn)?;
    for j in 0..n {
        horner(&mut points[j], values, F::small(1));
    }
    Ok(points)
}

/// One step of Horner's rule at all points, on a fresh vector of coefficients.
fn next_degree<F: Scalar>(
    points: &mut [Secret<Vec<F>>],
    count: usize,
    stream: &mut Stream,
) -> Result<(), Abort> {
    let coefficients = uniform::<F>(stream, count)?;
    for j in 0..points.len() {
        horner(&mut points[j], &coefficients, F::small(j as i64 + 1));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
