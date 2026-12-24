//! Small steps on integers and polynomials. Those that read secrets use masks in place of branches. Each mask passes
//! through black_box, a best-effort barrier that keeps the compiler from turning it back into a branch.
use crate::fips::Matrix;
use crate::fips::Poly;
use crate::fips::freeze;
use crate::fips::mat_vec;
use crate::params::Level;
use crate::wipe::Wiped;
use core::hint::black_box;
use zeroize::Zeroize;

/// A vector over the integers in two parts of l and k polynomials, such as a piece, a share or a nonce.
pub(crate) struct Pair {
    pub one: Vec<Poly>,
    pub two: Vec<Poly>,
}
impl Zeroize for Pair {
    fn zeroize(&mut self) {
        self.one.zeroize();
        self.two.zeroize()
    }
}

/// count zero polynomials.
pub(crate) fn zeros(count: usize) -> Vec<Poly> {
    vec![[0; 256]; count]
}

/// The zero vector, in a holder for secrets.
pub(crate) fn zero(level: &Level) -> Wiped<Pair> {
    Wiped::new(Pair { one: zeros(level.l), two: zeros(level.k) })
}

/// max(x, 0).
pub(crate) fn positive(x: i64) -> i64 {
    x & !black_box(x >> 63)
}

/// All ones if x < y, else 0. Where the signs differ, x & !y has the sign bit exactly when x is the negative one.
/// Where they agree, x - y does not overflow and has the sign of the comparison.
fn below(x: i64, y: i64) -> i64 {
    ((x & !y) | (!(x ^ y) & x.wrapping_sub(y))) >> 63
}

/// a where the mask m is all ones, and b where it is 0.
fn pick(m: i64, a: i64, b: i64) -> i64 {
    b ^ (black_box(m) & (a ^ b))
}

/// |x|, for x above the least value of the type.
pub(crate) fn magnitude(x: i64) -> i64 {
    let s = black_box(x >> 63);
    (x ^ s).wrapping_sub(s)
}

/// x clamped to lo..hi, for lo <= hi.
pub(crate) fn clamp(x: i64, lo: i64, hi: i64) -> i64 {
    let x = pick(below(hi, x), hi, x);
    pick(below(x, lo), lo, x)
}

/// min(x, y).
pub(crate) fn least(x: i64, y: i64) -> i64 {
    pick(below(y, x), y, x)
}

/// The largest integer whose square is at most x, for x below 2^63, since the test of each step reads bit 63.
pub(crate) fn isqrt(x: u64) -> u64 {
    let mut r = 0u64;
    let mut x = x;
    for step in 0..32u32 {
        let bit = 1u64 << (62 - 2 * step);
        let t = r + bit;
        let take = black_box(0u64.wrapping_sub((x.wrapping_sub(t) >> 63) ^ 1));
        x -= t & take;
        r = (r >> 1) + (bit & take);
    }
    r
}

/// a mod q in 0..q-1, for |a| < 2^50.
pub(crate) fn freeze64(a: i64) -> i32 {
    mldsa::ring::reduce_signed(a) as i32
}

/// The inner product of two polynomials' coefficients. The sum wraps only so that the loop has no test of overflow;
/// each caller keeps it inside 64 bits.
fn dot(a: &Poly, b: &Poly) -> i64 {
    let mut s = 0i64;
    for i in 0..256 {
        s = s.wrapping_add((a[i] as i64).wrapping_mul(b[i] as i64));
    }
    s
}

/// The inner product of two vectors.
pub(crate) fn dots(a: &[Poly], b: &[Poly]) -> i64 {
    let mut s = 0i64;
    for l in 0..a.len() {
        s += dot(&a[l], &b[l]);
    }
    s
}

/// p(X^-1).
pub(crate) fn conj(p: &Poly) -> Poly {
    let mut o = *p;
    for i in 1..256 {
        o[i] = -p[256 - i];
    }
    o
}

/// Where the product of a with X^e starts in the layout (-a, a, -a), for e in 0..511.
pub(crate) fn start(e: usize) -> usize {
    if e < 256 { 256 - e } else { 768 - e }
}

/// A public polynomial with coefficients -1, 0 and 1, as the starts of its terms X^j and -X^j = X^(j + 256).
pub(crate) struct Turns {
    pub starts: [u16; 256],
    pub count: usize,
}

pub(crate) fn turns(c: &Poly) -> Turns {
    let mut t = Turns { starts: [0; 256], count: 0 };
    for j in 0..256 {
        t.starts[t.count] = start(if c[j] < 0 { j + 256 } else { j }) as u16;
        t.count += usize::from(c[j] != 0);
    }
    t
}

fn add_turned(turned: &[i32], o: &mut [i32; 32]) {
    for i in 0..32 {
        o[i] = o[i].wrapping_add(turned[i]);
    }
}

/// Writes the 32 coefficients of the product from place at on.
fn mul_part(c: &Turns, ext: &[i32; 768], at: usize, out: &mut Poly) {
    let mut o = [0i32; 32];
    for m in 0..c.count {
        let from = c.starts[m] as usize + at;
        add_turned(&ext[from..from + 32], &mut o);
    }
    out[at..at + 32].copy_from_slice(&o);
}

/// c p over the integers.
pub(crate) fn mul_turns(c: &Turns, p: &Poly) -> Poly {
    let mut ext = [0i32; 768];
    for i in 0..256 {
        ext[i] = p[i].wrapping_neg();
        ext[256 + i] = p[i];
        ext[512 + i] = p[i].wrapping_neg();
    }
    let mut o = [0i32; 256];
    for m in 0..8 {
        mul_part(c, &ext, 32 * m, &mut o);
    }
    ext.zeroize();
    o
}

/// c p over the integers, for a challenge c.
pub(crate) fn mul_sparse(c: &Poly, p: &Poly) -> Poly {
    mul_turns(&turns(c), p)
}

/// Sets out to c v over the integers, for a challenge c.
#[inline(never)]
pub(crate) fn scale(c: &Poly, v: &[Poly], out: &mut [Poly]) {
    let terms = turns(c);
    for l in 0..v.len() {
        out[l] = mul_turns(&terms, &v[l]);
    }
    #[cfg(test)]
    crate::wipe::noted::polys(out);
}

/// c times a share, over the integers.
pub(crate) fn times(level: &Level, c: &Poly, share: &Pair) -> Wiped<Pair> {
    let mut w = zero(level);
    scale(c, &share.one, &mut w.0.one);
    scale(c, &share.two, &mut w.0.two);
    w
}

fn add_poly(weight: i32, x: &Poly, acc: &mut Poly) {
    for i in 0..256 {
        acc[i] = acc[i].wrapping_add(weight.wrapping_mul(x[i]));
    }
}

/// Adds weight times x to acc over the integers. Each caller keeps the values inside 32 bits.
pub(crate) fn add_times(weight: i32, x: &[Poly], acc: &mut [Poly]) {
    for l in 0..x.len() {
        add_poly(weight, &x[l], &mut acc[l]);
    }
}

/// Adds weight times (e1, 4 e2) to acc over the integers. The factor 4 makes the norm of a share nearly round.
pub(crate) fn add_scaled(weight: i32, e: &Pair, acc: &mut Pair) {
    add_times(weight, &e.one, &mut acc.one);
    add_times(4 * weight, &e.two, &mut acc.two);
}

fn reduce_poly(p: &mut Poly) {
    for i in 0..256 {
        p[i] = freeze(p[i]);
    }
}

/// Adds weight times x to acc mod q, for values of either sign with |acc + weight x| below 2^31.
pub(crate) fn add_mod(weight: i32, x: &[Poly], acc: &mut [Poly]) {
    for l in 0..x.len() {
        add_poly(weight, &x[l], &mut acc[l]);
        reduce_poly(&mut acc[l]);
    }
}

/// The image A x1 + x2 mod q.
#[inline(never)]
pub(crate) fn image(a: &Matrix, x: &Pair) -> Wiped<Vec<Poly>> {
    let mut out = Wiped::new(zeros(a.k));
    mat_vec(a, &x.one, &mut out.0);
    add_mod(1, &x.two, &mut out.0);
    out
}

fn respond_poly(y: &Poly, w: &Poly, inverse: i32) -> Poly {
    let mut o = [0i32; 256];
    for i in 0..256 {
        o[i] = freeze(y[i].wrapping_add(freeze64((w[i] as i64).wrapping_mul(inverse as i64))));
    }
    o
}

/// y + w / D mod q, a response before its masks, where inverse is 1 / D mod q.
#[inline(never)]
pub(crate) fn respond(y: &[Poly], w: &[Poly], inverse: i32) -> Wiped<Vec<Poly>> {
    let mut z = Wiped::new(zeros(y.len()));
    for l in 0..y.len() {
        z.0[l] = respond_poly(&y[l], &w[l], inverse);
    }
    #[cfg(test)]
    crate::wipe::noted::polys(&z.0);
    z
}

fn differ_poly(a: &Poly, b: &Poly) -> i32 {
    let mut d = 0i32;
    for i in 0..256 {
        d |= a[i] ^ b[i];
    }
    d
}

/// Whether two vectors of one length are equal, with no early exit. The verdict is public.
pub(crate) fn equal(a: &[Poly], b: &[Poly]) -> bool {
    let mut d = 0i32;
    for l in 0..a.len() {
        d |= differ_poly(&a[l], &b[l]);
    }
    ct::open(black_box(d) == 0)
}

#[cfg(test)]
mod tests {
    #[test]
    fn differences_do_not_cancel() {
        let (a, mut b) = ([[0; 256]; 2], [[0; 256]; 2]);
        assert!(super::equal(&a, &b));
        (b[0][0], b[0][9]) = (5, 5);
        assert!(!super::equal(&a, &b));
    }
}
