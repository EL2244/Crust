//! The test Narrow: a bound on the largest singular value of the matrix of digits at each root of X^256 + 1, by a
//! Cholesky elimination in integers. All values are public.
//!
//! The words hold each value for K <= m, 0 <= lam < 2^19 and digits of size at most B with m (2 B)^2 <= 2^19.
//! - A folded digit is at most 2 B < 2^10 in size, a part at most 2^21 B and a root's value at most 2^22 B < 2^31.
//! - An inner product of two lines is at most 2^61, so a first entry of G is below 2^46.
//! - A diagonal entry is at most 2^11 lam < 2^30 and never grows.
//! - After the tests of a pivot d, x^2 + y^2 <= d G_ii <= 2^60 for each entry (x, y) of its line. So 2^30 x is below
//!   2^60, each of a x, b y, a y and b x is at most 2^60 + 2^30, and a pivot moves an entry by at most 2^31 + 3.

/// The coefficients of a digit polynomial.
pub(crate) type Digit = [i16; 256];
/// Four quarters of a folded polynomial.
type Folded = [[i16; 64]; 4];
/// An entry of G: its real and its imaginary part.
type Entry = [i64; 2];

/// 2^14 cos(pi e / 256), rounded.
const COSINES: [i16; 512] = [
    16384, 16383, 16379, 16373, 16364, 16353, 16340, 16324, 16305, 16284, 16261, 16235, 16207, 16176, 16143,
    16107, 16069, 16029, 15986, 15941, 15893, 15843, 15791, 15736, 15679, 15619, 15557, 15493, 15426, 15357,
    15286, 15213, 15137, 15059, 14978, 14896, 14811, 14724, 14635, 14543, 14449, 14354, 14256, 14155, 14053,
    13949, 13842, 13733, 13623, 13510, 13395, 13279, 13160, 13039, 12916, 12792, 12665, 12537, 12406, 12274,
    12140, 12004, 11866, 11727, 11585, 11442, 11297, 11151, 11003, 10853, 10702, 10549, 10394, 10238, 10080,
    9921, 9760, 9598, 9434, 9269, 9102, 8935, 8765, 8595, 8423, 8250, 8076, 7900, 7723, 7545, 7366, 7186,
    7005, 6823, 6639, 6455, 6270, 6084, 5897, 5708, 5520, 5330, 5139, 4948, 4756, 4563, 4370, 4176, 3981,
    3786, 3590, 3393, 3196, 2999, 2801, 2603, 2404, 2205, 2006, 1806, 1606, 1406, 1205, 1005, 804, 603, 402,
    201, 0, -201, -402, -603, -804, -1005, -1205, -1406, -1606, -1806, -2006, -2205, -2404, -2603, -2801,
    -2999, -3196, -3393, -3590, -3786, -3981, -4176, -4370, -4563, -4756, -4948, -5139, -5330, -5520, -5708,
    -5897, -6084, -6270, -6455, -6639, -6823, -7005, -7186, -7366, -7545, -7723, -7900, -8076, -8250, -8423,
    -8595, -8765, -8935, -9102, -9269, -9434, -9598, -9760, -9921, -10080, -10238, -10394, -10549, -10702,
    -10853, -11003, -11151, -11297, -11442, -11585, -11727, -11866, -12004, -12140, -12274, -12406, -12537,
    -12665, -12792, -12916, -13039, -13160, -13279, -13395, -13510, -13623, -13733, -13842, -13949, -14053,
    -14155, -14256, -14354, -14449, -14543, -14635, -14724, -14811, -14896, -14978, -15059, -15137, -15213,
    -15286, -15357, -15426, -15493, -15557, -15619, -15679, -15736, -15791, -15843, -15893, -15941, -15986,
    -16029, -16069, -16107, -16143, -16176, -16207, -16235, -16261, -16284, -16305, -16324, -16340, -16353,
    -16364, -16373, -16379, -16383, -16384, -16383, -16379, -16373, -16364, -16353, -16340, -16324, -16305,
    -16284, -16261, -16235, -16207, -16176, -16143, -16107, -16069, -16029, -15986, -15941, -15893, -15843,
    -15791, -15736, -15679, -15619, -15557, -15493, -15426, -15357, -15286, -15213, -15137, -15059, -14978,
    -14896, -14811, -14724, -14635, -14543, -14449, -14354, -14256, -14155, -14053, -13949, -13842, -13733,
    -13623, -13510, -13395, -13279, -13160, -13039, -12916, -12792, -12665, -12537, -12406, -12274, -12140,
    -12004, -11866, -11727, -11585, -11442, -11297, -11151, -11003, -10853, -10702, -10549, -10394, -10238,
    -10080, -9921, -9760, -9598, -9434, -9269, -9102, -8935, -8765, -8595, -8423, -8250, -8076, -7900, -7723,
    -7545, -7366, -7186, -7005, -6823, -6639, -6455, -6270, -6084, -5897, -5708, -5520, -5330, -5139, -4948,
    -4756, -4563, -4370, -4176, -3981, -3786, -3590, -3393, -3196, -2999, -2801, -2603, -2404, -2205, -2006,
    -1806, -1606, -1406, -1205, -1005, -804, -603, -402, -201, 0, 201, 402, 603, 804, 1005, 1205, 1406, 1606,
    1806, 2006, 2205, 2404, 2603, 2801, 2999, 3196, 3393, 3590, 3786, 3981, 4176, 4370, 4563, 4756, 4948,
    5139, 5330, 5520, 5708, 5897, 6084, 6270, 6455, 6639, 6823, 7005, 7186, 7366, 7545, 7723, 7900, 8076,
    8250, 8423, 8595, 8765, 8935, 9102, 9269, 9434, 9598, 9760, 9921, 10080, 10238, 10394, 10549, 10702,
    10853, 11003, 11151, 11297, 11442, 11585, 11727, 11866, 12004, 12140, 12274, 12406, 12537, 12665, 12792,
    12916, 13039, 13160, 13279, 13395, 13510, 13623, 13733, 13842, 13949, 14053, 14155, 14256, 14354, 14449,
    14543, 14635, 14724, 14811, 14896, 14978, 15059, 15137, 15213, 15286, 15357, 15426, 15493, 15557, 15619,
    15679, 15736, 15791, 15843, 15893, 15941, 15986, 16029, 16069, 16107, 16143, 16176, 16207, 16235, 16261,
    16284, 16305, 16324, 16340, 16353, 16364, 16373, 16379, 16383,
];

/// x with the places p and 256 - p joined, whose cosines are opposite and whose sines are equal at each root. The
/// differences at even and at odd p come first, then the sums. x[0] has no sine and x[128] no cosine, so they share
/// a place.
fn fold(x: &Digit) -> Folded {
    let mut f = [[0; 64]; 4];
    (f[0][0], f[2][0]) = (x[0], x[128]);
    for p in 1..128 {
        f[p % 2][p / 2] = x[p] - x[256 - p];
        f[2 + p % 2][p / 2] = x[p] + x[256 - p];
    }
    f
}
fn fold_all(u: &[Digit]) -> Vec<Folded> {
    let mut out = Vec::with_capacity(u.len());
    for j in 0..u.len() {
        out.push(fold(&u[j]));
    }
    out
}
/// The cosines and sines of the powers of root s, at the places of fold.
fn waves(s: usize) -> Folded {
    let mut w = [[0; 64]; 4];
    for p in 0..128 {
        w[p % 2][p / 2] = COSINES[p * (2 * s + 1) % 512];
        w[2 + p % 2][p / 2] = COSINES[(p * (2 * s + 1) + 384) % 512];
    }
    w[2][0] = COSINES[(128 * (2 * s + 1) + 384) % 512];
    w
}
/// The sum wraps only so that the loop has no test of overflow. It is not inlined, since in line the compiler widens w
/// ahead of the loop over polynomials and does not multiply 16-bit words in pairs.
#[inline(never)]
fn part(x: &[i16; 64], w: &[i16; 64]) -> i32 {
    let mut sum = 0i32;
    for p in 0..64 {
        sum = sum.wrapping_add((x[p] as i32).wrapping_mul(w[p] as i32));
    }
    sum
}
/// The four parts of each polynomial's value at root s.
fn parts(u: &[Folded], w: &Folded) -> Vec<[i32; 4]> {
    let mut out = Vec::with_capacity(u.len());
    for j in 0..u.len() {
        out.push([
            part(&u[j][0], &w[0]),
            part(&u[j][1], &w[1]),
            part(&u[j][2], &w[2]),
            part(&u[j][3], &w[3]),
        ]);
    }
    out
}
/// a times part number at plus b times the next part, for each polynomial.
fn values(v: &[[i32; 4]], at: usize, a: i32, b: i32) -> Vec<i32> {
    let mut out = Vec::with_capacity(v.len());
    for j in 0..v.len() {
        out.push(a * v[j][at] + b * v[j][at + 1]);
    }
    out
}
/// The inner product of two lines of one length. The sum wraps only so that the loop has no test of overflow.
fn dot(a: &[i32], b: &[i32]) -> i64 {
    let mut sum = 0i64;
    for c in 0..a.len() {
        sum = sum.wrapping_add((a[c] as i64).wrapping_mul(b[c] as i64));
    }
    sum
}
/// G[i, l] before the first pivot.
fn entry(m: usize, lam: i64, re: &[i32], im: &[i32], i: usize, l: usize) -> Entry {
    let (ri, ii) = (&re[m * i..m * (i + 1)], &im[m * i..m * (i + 1)]);
    let (rl, il) = (&re[m * l..m * (l + 1)], &im[m * l..m * (l + 1)]);
    let top = if i == l { lam << 28 } else { 0 };
    [(top - dot(ri, rl) - dot(ii, il)) >> 17, (dot(ri, il) - dot(ii, rl)) >> 17]
}
/// Writes G[i, l] for l from i on.
fn lay_line(k: usize, m: usize, lam: i64, re: &[i32], im: &[i32], i: usize, t: &mut [Entry]) {
    for l in i..k {
        t[k * i + l] = entry(m, lam, re, im, i, l);
    }
}
/// G at a root, with G[i, l] at place k i + l. The places below the diagonal hold zeros that nothing reads.
fn gram(k: usize, m: usize, lam: i64, re: &[i32], im: &[i32]) -> Vec<Entry> {
    let mut t = vec![[0; 2]; k * k];
    for i in 0..k {
        lay_line(k, m, lam, re, im, i, &mut t);
    }
    t
}
/// The tests on G[p, i] = e under the pivot d, with the real part of G[i, i]. The squares are formed only in range.
fn fits(lam: i64, d: i64, e: Entry, diagonal: i64) -> bool {
    let most = lam << 11;
    let small = -most <= e[0] && e[0] <= most && -most <= e[1] && e[1] <= most;
    diagonal > 0 && small && e[0] * e[0] + e[1] * e[1] <= d * diagonal
}
/// Whether pivot p passes its tests.
fn sound(k: usize, lam: i64, t: &[Entry], p: usize) -> bool {
    let d = t[k * p + p][0];
    let mut fine = d > 0;
    for i in p + 1..k {
        fine = fine && fits(lam, d, t[k * p + i], t[k * i + i][0]);
    }
    fine
}
/// Takes (a + b i) 2^-30 times the entry at place from off the entry at place to.
fn less(a: i64, b: i64, t: &mut [Entry], from: usize, to: usize) {
    let (x, v) = (t[from], t[to]);
    t[to] = [v[0] - ((a * x[0] - b * x[1]) >> 30), v[1] - ((a * x[1] + b * x[0]) >> 30)];
}
/// x / d rounded down, for d > 0.
fn floor_div(x: i64, d: i64) -> i64 {
    if x >= 0 { (x as u64 / d as u64) as i64 } else { -1 - ((-1 - x) as u64 / d as u64) as i64 }
}
/// Takes a multiple of line p from line i.
fn clear(k: usize, t: &mut [Entry], p: usize, i: usize) {
    let (d, e) = (t[k * p + p][0], t[k * p + i]);
    let (a, b) = (floor_div(e[0] << 30, d), floor_div(-(e[1] << 30), d));
    for l in i..k {
        less(a, b, t, k * p + l, k * i + l);
    }
}
fn clear_below(k: usize, t: &mut [Entry], p: usize) {
    for i in p + 1..k {
        clear(k, t, p, i);
    }
}
/// Pivot p. It changes G only if its tests pass.
fn pivot(k: usize, lam: i64, t: &mut [Entry], p: usize) -> bool {
    let fine = sound(k, lam, t, p);
    if fine {
        clear_below(k, t, p);
    }
    fine
}
fn pivots(k: usize, lam: i64, t: &mut [Entry]) -> bool {
    let (mut fine, mut p) = (true, 0);
    while fine && p < k {
        fine = pivot(k, lam, t, p);
        p += 1;
    }
    fine
}
/// The tests at root s for sign = 1, and at root 127 - s for sign = -1, where the cosines at odd p and the sines at
/// even p change their sign. With the parts v0 to v3 at root s, re = v0 + sign v1 and im = sign v2 + v3. The term of
/// x[0] lies in v0 and that of x[128] in v2, with the other even p.
fn root(k: usize, m: usize, lam: i64, v: &[[i32; 4]], sign: i32) -> bool {
    pivots(k, lam, &mut gram(k, m, lam, &values(v, 0, 1, sign), &values(v, 2, sign, 1)))
}
fn roots(k: usize, m: usize, lam: i64, v: &[[i32; 4]]) -> bool {
    root(k, m, lam, v, 1) && root(k, m, lam, v, -1)
}
/// Narrow on the k m digit polynomials of u, which follow the attempts and then the columns. It takes the roots in
/// pairs, which does not change the result, since all roots must pass.
pub(crate) fn narrow(k: usize, m: usize, lam: i64, u: &[Digit]) -> bool {
    let (folded, mut fine, mut s) = (fold_all(u), true, 0);
    while fine && s < 64 {
        fine = roots(k, m, lam, &parts(&folded, &waves(s)));
        s += 1;
    }
    fine
}

#[cfg(test)]
mod tests {
    use super::*;

    /// k lines of digits in these bases, from SHAKE256 of one byte.
    fn digits(seed: u8, k: usize, bases: &[u8]) -> Vec<Digit> {
        let mut b = vec![0; 256 * k * bases.len()];
        crate::hash::shake256(&[seed], &mut b);
        let digit = |(at, x): (usize, &[u8])| {
            let base = bases[at % bases.len()];
            core::array::from_fn(|p| (x[p] % base) as i16 - (base / 2) as i16)
        };
        b.chunks(256).enumerate().map(digit).collect()
    }

    /// The least bounds that pass come from the specification's procedure, run in exact integers.
    #[test]
    fn the_least_bound_that_passes_is_the_specifications() {
        let (mixed, threes) = ([7, 7, 9].repeat(8), [3; 48].to_vec());
        for (seed, k, bases, least) in [(1, 3, &mixed, 65378), (2, 9, &mixed, 90509), (3, 5, &threes, 15211)]
        {
            let u = digits(seed, k, bases);
            assert!(narrow(k, bases.len(), least, &u) && !narrow(k, bases.len(), least - 1, &u));
        }
    }

    #[test]
    fn each_entry_beside_a_pivot_is_tested() {
        let t = |far: i64| [[4, 0], [far, 0], [0, 0], [0, 0], [4, 0], [0, 0], [0, 0], [0, 0], [4, 0]];
        assert!(sound(3, 1, &t(4), 0) && !sound(3, 1, &t(5), 0));
    }

    /// A wave of height 3 has a squared value near (128 * 3)^2 at its own root, and a small one at all others.
    #[test]
    fn each_of_the_128_roots_is_tested() {
        for s in 0..128 {
            let wave = core::array::from_fn(|p| {
                (3.0 * f64::from(COSINES[p * (2 * s + 1) % 512]) / 16384.0).round() as i16
            });
            assert!(!narrow(1, 1, 100_000, &[wave]) && narrow(1, 1, 200_000, &[wave]), "root {s}");
        }
    }

    #[test]
    fn the_table_holds_rounded_cosines() {
        for e in 0..512 {
            let exact = 16384.0 * (core::f64::consts::PI * e as f64 / 256.0).cos();
            assert_eq!(COSINES[e], exact.round() as i16);
        }
    }

    #[test]
    fn division_rounds_down() {
        for (x, d) in [(7, 2), (-7, 2), (-8, 2), (0, 5), (-1, 1 << 30), (1 << 60, 3), (-(1 << 60), 3)] {
            assert_eq!(floor_div(x, d), x.div_euclid(d));
        }
    }
}
