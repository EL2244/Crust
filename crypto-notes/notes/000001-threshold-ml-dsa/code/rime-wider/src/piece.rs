//! Vectors of the scheme, pieces drawn on the grid, and the products that the test and the response read.
use crate::hash;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::wipe::Wiped;
use gauss::Shape;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;

/// A vector of 5 + 6 polynomials with small integer coefficients: a piece in units of the grid, a nonce or a noise.
pub(crate) type Vector = Vec<SignedPoly>;
/// A vector of 5 + 6 polynomials with large integer coefficients: a share or a rest, scaled to be integral.
pub(crate) type Long = Vec<[i64; 256]>;

/// The zero vector, in a holder for secrets.
pub(crate) fn zero() -> Wiped<Vector> {
    Wiped::new(vec![[0; 256]; L + K])
}
/// The zero vector of large coefficients, in a holder for secrets.
pub(crate) fn zero_long() -> Wiped<Long> {
    Wiped::new(vec![[0; 256]; L + K])
}

/// The shape of a piece, and of a noise.
pub(crate) fn piece_shape(row: &Row) -> Shape {
    Shape::new(row.piece[0], row.piece[1], L, K)
}
pub(crate) fn noise_shape(row: &Row) -> Shape {
    Shape::new(row.noise[0], row.noise[1], L, K)
}
/// The shape of two variances, each a fraction.
pub(crate) fn shape(v: [(u64, u64); 2]) -> Shape {
    Shape::new(v[0], v[1], L, K)
}

/// Draws a vector of the shape from blocks, and says whether the draw is good.
pub(crate) fn draw(shape: &Shape, blocks: &[gauss::Block]) -> (Wiped<Vector>, bool) {
    let mut out = zero();
    let (one, two) = out.0.split_at_mut(L);
    let good = shape.sample(blocks, one, two);
    (out, good)
}

/// The piece at a place of the family, from its seed and the run's salt, and whether the draw is good.
pub(crate) fn piece(shape: &Shape, seed: &[u8], salt: &crate::Digest, place: usize) -> (Wiped<Vector>, bool) {
    draw(shape, &hash::piece(seed, salt, place, shape.blocks()).0)
}

/// The image A x1 + x2 mod q of a vector whose coefficients are given mod q.
pub(crate) fn image(a: &Matrix, x: &[Poly]) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(vec![[0; 256]; K]);
    a.times(&x[..L], &mut out.0);
    for l in 0..K {
        ring::add_assign(&mut out.0[l], &x[L + l]);
    }
    out
}

/// x mod q, for coefficients of size below 2^50.
pub(crate) fn reduce(x: &Long) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(vec![[0; 256]; x.len()]);
    for l in 0..x.len() {
        for j in 0..256 {
            out.0[l][j] = ring::reduce_signed(x[l][j]);
        }
    }
    out
}

/// Adds X^e x to out mod q, or takes it off.
fn add_turned(out: &mut Poly, x: &Poly, e: usize, up: bool) {
    for j in 0..256 {
        let wraps = j + e >= 256;
        let term = if wraps == up { negate(x[j]) } else { x[j] };
        out[(j + e) % 256] = add(out[(j + e) % 256], term);
    }
}

/// c x mod q, for x mod q and a challenge c with coefficients 0, 1 and q - 1. The branches follow c and the position,
/// which are public; the arithmetic on x is branch-free.
pub(crate) fn times_challenge(c: &Poly, x: &Poly) -> Poly {
    let mut out = [0u32; 256];
    for e in 0..256 {
        if c[e] != 0 {
            add_turned(&mut out, x, e, c[e] == 1);
        }
    }
    out
}

/// q - v mod q for v mod q, with the mask hidden from the compiler, which would otherwise branch on v = 0.
#[inline(always)]
fn negate(v: u32) -> u32 {
    let d = 0u32.wrapping_sub(v);
    d.wrapping_add(mldsa::Q & core::hint::black_box(0u32.wrapping_sub(d >> 31)))
}

/// a + b mod q for a and b mod q, with the mask hidden from the compiler.
#[inline(always)]
fn add(a: u32, b: u32) -> u32 {
    let s = a.wrapping_add(b).wrapping_sub(mldsa::Q);
    s.wrapping_add(mldsa::Q & core::hint::black_box(0u32.wrapping_sub(s >> 31)))
}

/// Adds sign times X^e x to out over the integers.
fn add_shifted(out: &mut [i64; 256], x: &[i64; 256], e: usize, sign: i64) {
    for j in 0..256 - e {
        out[j + e] += sign * x[j];
    }
    for j in 256 - e..256 {
        out[j + e - 256] -= sign * x[j];
    }
}

/// c x over the integers, for one polynomial. The branches follow c, which is public.
fn shift_poly(c: &Poly, x: &[i64; 256], out: &mut [i64; 256]) {
    for e in 0..256 {
        if c[e] == 1 {
            add_shifted(out, x, e, 1);
        } else if c[e] != 0 {
            add_shifted(out, x, e, -1);
        }
    }
}

/// The shift c x over the integers, for a large vector x and a challenge c with 49 terms.
pub(crate) fn shift(c: &Poly, x: &Long) -> Wiped<Long> {
    let mut out = zero_long();
    for l in 0..x.len() {
        shift_poly(c, &x[l], &mut out.0[l]);
    }
    out
}

/// Adds a vector of small coefficients to x.
pub(crate) fn add_small(x: &mut [[i64; 256]], v: &[SignedPoly]) {
    for l in 0..L + K {
        for j in 0..256 {
            x[l][j] += i64::from(v[l][j]);
        }
    }
}

/// Multiplies each value mod q by a mod q.
pub(crate) fn scale_by(x: &mut [Poly], a: u32) {
    for l in 0..x.len() {
        ring::scale(&mut x[l], a);
    }
}
