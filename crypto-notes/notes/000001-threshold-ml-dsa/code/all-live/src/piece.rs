//! Pieces of the key: how the dealer draws them, the test that bounds their shifts, and their encoding.
use crate::Party;
use crate::hash;
use crate::params::DENOMINATOR;
use crate::params::FILTER;
use crate::params::K;
use crate::params::L;
use crate::params::Pieces;
use crate::params::RESERVE;
use crate::params::Row;
use crate::params::TAU;
use crate::wipe::Wiped;
use crate::wipe::cut;
use core::hint::black_box;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;
use zeroize::Zeroize;

/// A vector over the integers in two parts of 5 and 6 polynomials, such as a piece, a nonce or a shift.
pub(crate) struct Pair {
    pub one: Vec<SignedPoly>,
    pub two: Vec<SignedPoly>,
}

impl Zeroize for Pair {
    fn zeroize(&mut self) {
        self.one.zeroize();
        self.two.zeroize()
    }
}

/// The zero vector, in a holder for secrets.
pub(crate) fn zero() -> Wiped<Pair> {
    Wiped::new(Pair { one: vec![[0; 256]; L], two: vec![[0; 256]; K] })
}

/// Half the sum of the weights under the signs that the low five bits of b give.
fn ladder(weights: &[i32; 5], half: i32, b: u8) -> i32 {
    let mut x = -half;
    for e in 0..5 {
        x = x.wrapping_add(weights[e] & (((b >> e) & 1) as i32).wrapping_neg());
    }
    x
}

/// The sign that the top bit of b gives if the low seven bits are below dense, else 0.
fn sparse(dense: i32, b: u8) -> i32 {
    let kept = black_box(((b & 127) as i32).wrapping_sub(dense) >> 31);
    kept & 1i32.wrapping_sub(((b >> 7) as i32) << 1)
}

fn narrow(row: &Row, bytes: &[u8], out: &mut Pair) {
    let half = row.range().0;
    for p in 0..256 * L {
        out.one[p / 256][p % 256] = ladder(&row.weights, half, bytes[p]);
    }
    for p in 0..256 * K {
        out.two[p / 256][p % 256] = sparse(row.dense, bytes[256 * L + p]);
    }
}

/// Whether party i draws coefficient p, counted through both parts. Each coefficient has T such parties.
fn draws(row: &Row, i: Party, p: usize) -> bool {
    (p + usize::from(i)) % row.parties() < usize::from(row.t)
}

/// Copies the coefficients that party i draws, for polynomials that start at place first.
fn window(row: &Row, i: Party, first: usize, from: &[Poly], out: &mut [SignedPoly]) {
    for p in 0..256 * out.len() {
        if draws(row, i, first + p) {
            out[p / 256][p % 256] = ring::centre(from[p / 256][p % 256]);
        }
    }
}

fn stock(row: &Row, i: Party, seed: &[u8; 64], out: &mut Pair) {
    let (mut one, mut two) = (Wiped::new(vec![[0; 256]; L]), Wiped::new(vec![[0; 256]; K]));
    hash::secret(seed, &mut one.0, &mut two.0);
    window(row, i, 0, &one.0, &mut out.one);
    window(row, i, 256 * L, &two.0, &mut out.two);
}

/// Draw number count of the piece of party i from the dealer's seed.
pub(crate) fn draw(row: &Row, seed: &[u8; 64], i: Party, count: u16) -> Wiped<Pair> {
    let mut out = zero();
    if row.kind == Pieces::Narrow {
        narrow(row, &hash::deal(seed, 1, i, count, 256 * (L + K)).0, &mut out.0);
    } else {
        stock(row, i, &cut(&hash::deal(seed, 1, i, count, 64).0, 0).0, &mut out.0);
    }
    out
}

/// The product of x with the slice of 256 values from place at on.
fn lagged(x: &SignedPoly, turned: &[i32; 512], at: usize) -> i64 {
    let mut s = 0i32;
    for j in 0..256 {
        s = s.wrapping_add(x[j].wrapping_mul(turned[at + j]));
    }
    s as i64
}

/// Adds weight times coefficients 0 to 127 of x conj(x) to a.
fn add_correlation(weight: i64, x: &SignedPoly, a: &mut [i64; 128]) {
    let mut turned = Wiped::new([0i32; 512]);
    for j in 0..256 {
        turned.0[j] = x[j].wrapping_neg();
        turned.0[256 + j] = x[j];
    }
    for d in 0..128 {
        a[d] = a[d].wrapping_add(weight.wrapping_mul(lagged(x, &turned.0, 256 - d)));
    }
}

/// A negative number if some coefficient passes the bound in size, and else not.
fn beyond(v: &[SignedPoly], bound: i32) -> i32 {
    let mut out = 0i32;
    for p in 0..256 * v.len() {
        let x = v[p / 256][p % 256];
        out |= bound.wrapping_sub(x) | bound.wrapping_add(x);
    }
    out
}

/// The test of a piece with coefficients of size at most 8. With a the weighed sum of x conj(x) over its polynomials,
/// the weighed energy of c times the piece is at most tau a_0 + 2 sqrt(FILTER (a_1^2 + .. + a_127^2)) for each
/// challenge c that the filter admits. The test asks that this be at most 32 B^2 (V - RESERVE), and tests the ranges.
pub(crate) fn passes(row: &Row, x: &Pair) -> bool {
    let mut a = Wiped::new([0i64; 128]);
    for l in 0..L {
        add_correlation(1, &x.one[l], &mut a.0);
    }
    for l in 0..K {
        add_correlation(32, &x.two[l], &mut a.0);
    }
    let mut off = 0i64;
    for d in 1..128 {
        off = off.wrapping_add(a.0[d].wrapping_mul(a.0[d]));
    }
    let (most, unit) = (32 * row.bound * row.bound * (row.variance - RESERVE), DENOMINATOR * DENOMINATOR);
    let room = (most as i64).wrapping_sub((unit * TAU).wrapping_mul(a.0[0])) as i128;
    let spread = (4 * FILTER as i128 * unit as i128 * unit as i128).wrapping_mul(off as i128);
    let left = room.wrapping_mul(room).wrapping_sub(spread);
    let (one, two) = row.range();
    let wide = (beyond(&x.one, one) | beyond(&x.two, two)) as i128;
    ct::open(black_box((room | left | wide) >> 127) == 0)
}

fn put_part(v: &[SignedPoly], out: &mut [u8], at: usize) {
    for p in 0..128 * v.len() {
        let (x, y) = (v[p / 128][2 * (p % 128)], v[p / 128][2 * (p % 128) + 1]);
        out[at + p] = (x.wrapping_add(7) | (y.wrapping_add(7) << 4)) as u8;
    }
}

/// Writes a piece at four bits a coefficient, each plus 7.
pub(crate) fn put(x: &Pair, out: &mut [u8]) {
    put_part(&x.one, out, 0);
    put_part(&x.two, out, 128 * L);
}

fn take_part(b: &[u8], at: usize, v: &mut [SignedPoly]) {
    for p in 0..128 * v.len() {
        v[p / 128][2 * (p % 128)] = ((b[at + p] & 15) as i32).wrapping_sub(7);
        v[p / 128][2 * (p % 128) + 1] = ((b[at + p] >> 4) as i32).wrapping_sub(7);
    }
}

/// Reads a piece, with coefficients from -7 to 8.
pub(crate) fn take(b: &[u8]) -> Wiped<Pair> {
    let mut out = zero();
    take_part(b, 0, &mut out.0.one);
    take_part(b, 128 * L, &mut out.0.two);
    out
}

/// The image A x1 + x2 mod q, for coefficients of size below q.
pub(crate) fn image(a: &Matrix, x: &Pair) -> Wiped<Vec<Poly>> {
    let (mut one, mut out) = (Wiped::new(vec![[0; 256]; L]), Wiped::new(vec![[0; 256]; K]));
    for l in 0..L {
        one.0[l] = ring::lifted(&x.one[l]);
    }
    a.times(&one.0, &mut out.0);
    for l in 0..K {
        ring::add_assign(&mut out.0[l], &ring::lifted(&x.two[l]));
    }
    out
}

/// The shift c x over the integers.
pub(crate) fn shift(c: &Poly, x: &Pair) -> Wiped<Pair> {
    let mut out = zero();
    for l in 0..L {
        out.0.one[l] = ring::challenge_times(c, &x.one[l]);
    }
    for l in 0..K {
        out.0.two[l] = ring::challenge_times(c, &x.two[l]);
    }
    out
}

#[cfg(test)]
#[path = "../tests/unit/piece.rs"]
mod tests;
