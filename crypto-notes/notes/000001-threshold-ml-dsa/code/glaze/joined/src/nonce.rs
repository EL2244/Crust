//! The nonce of glaze::nonce::build by faster programs that give the same integers from the same bytes: products of
//! polynomials by limbs of 27 bits, quotients by public reciprocals, and half the table of the rounding.
//! No branch, index or division depends on a secret, apart from redraws whose number is opened.
//!
//! The programs agree with Glaze's wherever its sums fit their words (each part of w and each sum of phi w below 2^31,
//! each product of the rest with h = kappa^-1 g_0 - phi w below 2^47), if entries of the scaled rest stay within 2^27
//! in size, those of n_0 within 2^23 and those of h within 2^28. Outside these ranges the programs wrap. Builds for
//! tests stop at the ranges of entries and of quotients, and not at the other sums.
//!
//! A rest that passes the key check has entries under 2^21, kappa over 2^-10 and Gamma under kappa^2 and 2^-6 at each
//! root. The sampler keeps n_0 within 14 deviations, so its norm over them is under 868, and the latent's is under 24.
//! If Newton's steps for kappa^-1 and phi start well, as Glaze's proof asks, then in norm h is under 2^10 (868 + 24)
//! over the scale, each part of w under 868 / 8, the sums of phi w under 2^27, and with deviations under 2^16 the sums
//! of a product of the rest with h under 2^33.
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::fixed;
use glaze::fixed::wide_mul;
use glaze::key::Tested;
use glaze::nonce::Nonce;
use glaze::nonce::Samplers;
use glaze::params::Q;
use glaze::ring::Int;
use glaze::ring::N;
use glaze::ring::WIDE;
use glaze::ring::Wide;
use glaze::tables::KEEP;
use glaze::tables::ROUND;
use glaze_proof::field::quotient;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The rounding takes offsets up to this size.
const REACH: usize = 224;
/// The values of its table.
const PLACES: usize = 2 * REACH + 1;
/// The partial sums below this place lie under 2^126.
const SMALL: usize = 212;
/// Bits after the point in the series of the coin.
const SERIES: u32 = 112;
/// Bits between the wide elements and the latent, and between the latent and a centre.
const DOWN: u32 = 16;
/// Bits of each limb of h but the last.
const LIMB: u32 = 27;

/// The partial sums of glaze::normal::Rounder below the offset 0. The masses are even in the offset, so these give
/// all sums. The small ones stand in two limbs of 63 bits.
pub struct Rounder {
    high: [u64; SMALL],
    low: [u64; SMALL],
    large: [u128; REACH - SMALL],
    total: u128,
}

/// All ones if a < b.
fn under(a: u128, b: u128) -> u128 {
    0u128.wrapping_sub(black_box(a.overflowing_sub(b).1 as u64) as u128)
}

/// All ones if x is negative. The mask passes through black_box, a best-effort barrier against a branch on it.
fn minus(x: i128) -> i128 {
    black_box((x >> 127) as i64) as i128
}

/// floor(a b / 2^SERIES), for a quotient below 2^127 in size.
fn mul_series(a: i128, b: i128) -> i128 {
    let (hi, lo) = wide_mul(a as u128, b as u128);
    let hi = hi.wrapping_sub((minus(a) & b) as u128).wrapping_sub((minus(b) & a) as u128);
    ((hi << (128 - SERIES)) | (lo >> SERIES)) as i128
}

/// The chance to keep a try, by Clenshaw's rule on the series of Glaze.
fn keep(t: i128) -> i128 {
    clenshaw(&KEEP, t)
}

fn clenshaw(c: &[i128], t: i128) -> i128 {
    let mut b = [0i128; 2];
    for i in 1..c.len() {
        b = [c[c.len() - i].wrapping_add(mul_series(t << 1, b[0])).wrapping_sub(b[1]), b[0]];
    }
    c[0].wrapping_add(mul_series(t, b[0])).wrapping_sub(b[1])
}

/// The chance, with 64 bits after the point, to keep the value at this place of the table around a centre with the
/// fraction f. It is zero past the table.
fn chance(place: u64, f: i128, square: i128) -> i128 {
    let y = (place as i128).wrapping_sub(REACH as i128);
    let t = (y << 1).wrapping_mul(f).wrapping_sub(square) << (SERIES - fixed::FRAC - 8);
    (keep(t) >> (SERIES - fixed::FRAC)) & minus((place as i128).wrapping_sub(PLACES as i128))
}

fn word(b: &[u8; 24], at: usize) -> u64 {
    let mut w = [0u8; 8];
    w.copy_from_slice(&b[at..at + 8]);
    u64::from_le_bytes(w)
}

impl Rounder {
    /// Builds the table.
    pub fn new() -> Rounder {
        let (mut high, mut low, mut large, mut sum) = ([0; SMALL], [0; SMALL], [0; REACH - SMALL], 0u128);
        for i in 0..REACH {
            sum += ROUND[REACH - i];
            if i < SMALL {
                (high[i], low[i]) = ((sum >> 63) as u64, sum as u64 & (u64::MAX >> 1));
            } else {
                large[i - SMALL] = sum;
            }
        }
        Rounder { high, low, large, total: 2 * sum + ROUND[0] }
    }

    /// The number of sums of this half that pass u, by a scan of them all.
    fn above(&self, u: u128) -> u64 {
        let cut = u | !under(u, 1 << 126);
        let (h, l, mut count) = ((cut >> 63) as u64 & (u64::MAX >> 1), cut as u64 & (u64::MAX >> 1), 0u64);
        for i in 0..SMALL {
            let borrow = l.wrapping_sub(self.low[i]) >> 63;
            count = count.wrapping_add(h.wrapping_sub(self.high[i]).wrapping_sub(borrow) >> 63);
        }
        for i in 0..REACH - SMALL {
            count = count.wrapping_add(u.overflowing_sub(self.large[i]).1 as u64);
        }
        count
    }

    /// The number of all partial sums at or below u. From the last sum of the half on, sum i is at most u just when
    /// sum 447 - i passes total - 1 - u. From the total on, u names no value.
    fn place(&self, u: u128) -> u64 {
        let (lower, named) = (under(u, self.large[REACH - SMALL - 1]), under(u, self.total));
        let above = self.above((u & lower) | (self.total.wrapping_sub(1).wrapping_sub(u) & !lower));
        let place = (REACH as u64).wrapping_add((above ^ lower as u64).wrapping_sub(lower as u64));
        (place & named as u64) | (PLACES as u64 & !named as u64)
    }

    /// The value of glaze::normal::Rounder::round. The number of tries is opened.
    pub fn round(&self, d: &mut Draw, c: i128) -> i64 {
        let base = c.wrapping_add(fixed::ONE / 2) >> fixed::FRAC;
        let f = c.wrapping_sub(base << fixed::FRAC);
        let (square, mut b) = (fixed::mul(f, f), [0u8; 24]);
        loop {
            d.fill(&mut b);
            let place = self.place((word(&b, 0) as u128) << 64 | word(&b, 8) as u128);
            if ct::open((word(&b, 16) as i128) < chance(place, f, square)) {
                return base.wrapping_add(place as i128).wrapping_sub(REACH as i128) as i64;
            }
        }
    }
}

impl Default for Rounder {
    fn default() -> Self {
        Self::new()
    }
}

/// A polynomial b laid out as (-b, b), with 2^31 added to each entry.
type Laid = [u64; 2 * N];

fn raised(x: i64) -> u64 {
    debug_assert!(x.unsigned_abs() <= 1 << 27);
    (x as u32 ^ 1 << 31) as u64
}

/// Adds the product of a and b to out, for entries within 2^27 and sums below 2^63 in size. It multiplies the raised
/// entries modulo 2^64, and takes off 2^31 times the sums of both factors. The squares of 2^31 add up to 2^70.
fn add_product(a: &Int, b: &Laid, out: &mut Int) {
    const WIDTH: usize = 16;
    let (mut up, mut both) = ([0u64; N], 0u64);
    for i in 0..N {
        up[i] = raised(a[i]);
        both = both.wrapping_add(up[i]).wrapping_add(b[i]);
    }
    for from in 0..N / WIDTH {
        let mut sum = [0u64; WIDTH];
        for i in 0..N {
            let part = &b[N - i + from * WIDTH..N - i + (from + 1) * WIDTH];
            for j in 0..WIDTH {
                sum[j] = sum[j].wrapping_add((up[i] as u32 as u64).wrapping_mul(part[j] as u32 as u64));
            }
        }
        for j in 0..WIDTH {
            let at = from * WIDTH + j;
            both = both.wrapping_add(b[N + at]).wrapping_sub(b[at]);
            out[at] = out[at].wrapping_add(sum[j].wrapping_sub(both << 31) as i64);
        }
    }
}

/// The adjoint of x.
fn adjoint(x: &Int) -> Laid {
    let mut out = [0u64; 2 * N];
    (out[0], out[N]) = (raised(x[0].wrapping_neg()), raised(x[0]));
    for i in 1..N {
        (out[i], out[N + i]) = (raised(x[N - i]), raised(x[N - i].wrapping_neg()));
    }
    out
}

/// Limb k of each entry. The last of the four limbs holds the sign.
fn limb(h: &Wide, k: u32) -> Laid {
    let (mut out, mask) = ([0u64; 2 * N], if k == 3 { -1 } else { (1 << LIMB) - 1 });
    for i in 0..N {
        debug_assert!(-(1 << 108) <= h[i] && h[i] <= 1 << 108);
        let x = (h[i] >> (k * LIMB)) as i64 & mask;
        (out[i], out[N + i]) = (raised(x.wrapping_neg()), raised(x));
    }
    out
}

/// glaze::ring::mul_wide, with sizes and signs taken apart once.
fn mul_wide(a: &Wide, b: &Wide) -> Wide {
    let (mut size, mut sign) = ([0u128; N], [0i64; N]);
    let (mut other, mut turned) = ([0u128; 2 * N], [0i64; 2 * N]);
    for i in 0..N {
        let (s, t) = (minus(a[i]), minus(b[i]));
        (size[i], sign[i]) = ((a[i] ^ s).wrapping_sub(s) as u128, s as i64);
        let m = (b[i] ^ t).wrapping_sub(t) as u128;
        (other[i], other[N + i], turned[i], turned[N + i]) = (m, m, !t as i64, t as i64);
    }
    let mut out = [0i128; N];
    for j in 0..N {
        let mut sum = 0u128;
        for i in 0..N {
            let (hi, lo) = wide_mul(size[i], other[N + j - i]);
            let (lo, carry) = lo.overflowing_add(1 << (WIDE - 1));
            let term = (hi.wrapping_add(carry as u128) << (128 - WIDE)) | (lo >> WIDE);
            let s = (sign[i] ^ turned[N + j - i]) as i128 as u128;
            sum = sum.wrapping_add((term ^ s).wrapping_sub(s));
        }
        out[j] = sum as i128;
    }
    out
}

/// A public fraction c / d, with its whole part and 128 bits of the rest.
struct Ratio {
    c: u128,
    d: u128,
    whole: u128,
    part: u128,
}

impl Ratio {
    fn new(c: u128, d: u128) -> Ratio {
        Ratio { c, d, whole: c / d, part: fixed::wide_div(c % d, 0, d) }
    }

    /// x c / d, cut toward zero, for d below 2^126 and a quotient below 2^127. The first guess is short by one at most.
    fn of(&self, x: i64) -> i128 {
        let s = minus(x as i128) as i64;
        let m = (x ^ s).wrapping_sub(s) as u64 as u128;
        debug_assert!(wide_mul(m << 1, self.whole + 1).0 == 0);
        let guess = m.wrapping_mul(self.whole).wrapping_add(wide_mul(m, self.part).0);
        let left = m.wrapping_mul(self.c).wrapping_sub(guess.wrapping_mul(self.d));
        let q = guess.wrapping_add(1).wrapping_sub(left.wrapping_sub(self.d) >> 127);
        (q as i128 ^ s as i128).wrapping_sub(s as i128)
    }
}

/// Whether each entry stays within 2^23 in size.
fn short(x: &Int) -> bool {
    let mut all = true;
    for i in 0..N {
        all &= x[i].unsigned_abs() <= 1 << 23;
    }
    all
}

/// w = sum_j x_j* n_0j / sigma_0j^2, with 96 bits after the point. Polynomial l has a sum of its own on a centred row.
fn weigh(t: &Tested, n0: &[Int]) -> Wide {
    let (mut sums, apart) = ([[0i64; N]; 3], t.wide != t.variances[1]);
    for j in 0..n0.len() {
        debug_assert!(short(&n0[j]));
        let part = if j < t.l { 0 } else { 2 - (apart && j == t.l) as usize };
        add_product(&n0[j], &adjoint(&t.rest.x[j]), &mut sums[part]);
    }
    let (v, mut out) = ([t.variances[0], t.wide, t.variances[1]], [0i128; N]);
    for p in 0..3 {
        let ratio = Ratio::new((v[p].1 as u128) << WIDE, v[p].0 as u128 * t.rest.scale as u128);
        for i in 0..N {
            out[i] = out[i].wrapping_add(ratio.of(sums[p][i]));
        }
    }
    out
}

/// glaze::ring::mul_int, for h by its limbs.
fn mul_limbs(x: &Int, h: &[Laid; 4]) -> Wide {
    let mut out = [0i128; N];
    for k in 0..4 {
        let mut sum = [0i64; N];
        add_product(x, &h[k], &mut sum);
        for i in 0..N {
            out[i] = out[i].wrapping_add((sum[i] as i128) << (k as u32 * LIMB));
        }
    }
    out
}

/// glaze::nonce::centres. The caller wipes the result and the stack.
pub fn centres(t: &Tested, g0: &[i128], n0: &[Int]) -> Vec<Wide> {
    let mut h = [0i128; N];
    for i in 0..N {
        h[i] = g0[i] << DOWN;
    }
    let (head, tail) = (mul_wide(&t.inverse, &h), mul_wide(&t.phi, &weigh(t, n0)));
    for i in 0..N {
        h[i] = head[i].wrapping_sub(tail[i]).wrapping_add(1 << (DOWN - 1)) >> DOWN;
    }
    let (limbs, mut out) =
        ([limb(&h, 0), limb(&h, 1), limb(&h, 2), limb(&h, 3)], Vec::with_capacity(n0.len()));
    for j in 0..n0.len() {
        let mut c = mul_limbs(&t.rest.x[j], &limbs);
        for i in 0..N {
            let shift = c[i].wrapping_add(1 << (DOWN - 1)) >> DOWN;
            c[i] = ((n0[j][i] as i128) << fixed::FRAC).wrapping_add(shift);
        }
        out.push(c);
    }
    out
}

/// glaze::nonce::build, for cells of this width. The caller wipes the stack.
pub fn build(
    d: &mut Draw,
    s: &Samplers,
    r: &Rounder,
    p: &Public,
    cell: i64,
    t: &Tested,
    g0: &[i128],
) -> Nonce {
    loop {
        let n0 = Zeroizing::new(s.draw(d));
        let centres = Zeroizing::new(centres(t, g0, &n0));
        let mut y = vec![[0i64; N]; centres.len()];
        for j in 0..y.len() {
            for i in 0..N {
                y[j][i] = r.round(d, centres[j][i]);
            }
        }
        let (mut w, mut top) = (p.image(&y), false);
        let mut cells = vec![[0u16; N]; w.len()];
        for j in 0..w.len() {
            for i in 0..N {
                top |= w[j][i] as i64 == Q - 1;
                cells[j][i] = quotient(w[j][i] as u64, cell as u64) as u16;
            }
        }
        w.zeroize();
        let nonce = Nonce { y, cells };
        if !ct::open(top) {
            return nonce;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use glaze::key::Rest;
    use glaze::ring;

    fn wide(d: &mut Draw, bits: u32) -> i128 {
        (((d.u64() as u128) << 64 | d.u64() as u128) as i128) >> (127 - bits)
    }

    /// At each partial sum and beside it, and at both ends of each half.
    #[test]
    fn places_are_those_of_whole_words() {
        let (r, mut sums, mut sum) = (Rounder::new(), Vec::new(), 0u128);
        for i in 0..PLACES {
            sum += ROUND[i.abs_diff(REACH)];
            sums.push(sum);
        }
        let near = |s: &u128| {
            [s.saturating_sub(1), *s, s + 1, s & !0 << 64, s | u64::MAX as u128, s ^ 1 << 63, s ^ 1 << 127]
        };
        for u in sums.iter().flat_map(near).chain([0, u128::MAX]) {
            let want = sums.iter().filter(|&&s| s <= u).count() as u64;
            assert_eq!(r.place(u), want);
        }
        assert_eq!(r.place(u128::MAX), PLACES as u64);
        assert!(chance(PLACES as u64, 0, 0) == 0 && chance(PLACES as u64 - 1, 0, 0) == chance(0, 0, 0));
    }

    /// The coin bit for bit, at all places and many fractions, against the steps of Glaze's text with products by size
    /// and sign, and against the exact values that Glaze's series meets within 2^-75.
    #[test]
    fn the_coin_is_glazes() {
        let floor = |a: i128, b: i128| {
            let (hi, lo) = wide_mul(a.unsigned_abs(), b.unsigned_abs());
            let (size, more) = ((hi << 16 | lo >> 112) as i128, lo << 16 != 0);
            if (a < 0) != (b < 0) { -size - more as i128 } else { size }
        };
        let series = |t: i128| {
            let b = KEEP[1..].iter().rev().fold([0, 0], |b, c| [c + floor(2 * t, b[0]) - b[1], b[0]]);
            KEEP[0] + floor(t, b[0]) - b[1]
        };
        let (mut d, half) = (Draw::new("glaze/test", &[b"coin"]), fixed::ONE / 2);
        for f in [0, 1, -1, half - 1, -half].into_iter().chain((0..200).map(|_| wide(&mut d, 63))) {
            for place in 0..PLACES as i128 {
                let t = (2 * (place - 224) * f - fixed::mul(f, f)) << 40;
                assert!(keep(t) == series(t) && chance(place as u64, f, fixed::mul(f, f)) == series(t) >> 48);
            }
        }
        let exact = include_str!("../../core/vectors/exact.txt").lines().filter_map(|l| l.strip_prefix("k "));
        let off = |w: Vec<i128>| (((keep(w[0] << 108) + (1 << 23)) >> 24) - w[1]).abs();
        let offs: Vec<i128> =
            exact.map(|l| off(l.split(' ').map(|x| x.parse().unwrap()).collect())).collect();
        assert!(offs.len() == 33 && offs.iter().all(|&x| x < 1 << 13));
    }

    /// Equal values from equal bytes, at centres with fractions near 0 and near a half on both sides.
    #[test]
    fn roundings_are_glazes() {
        let (ours, theirs, half) = (Rounder::new(), glaze::normal::Rounder::new(), fixed::ONE / 2);
        let (mut d, mut e) = (Draw::new("glaze/test", &[b"round"]), Draw::new("glaze/test", &[b"round"]));
        let mut c = Draw::new("glaze/test", &[b"centres"]);
        for n in 0..60_000 {
            let edge = [0, 1, -1, half, half - 1, -half, -half - 1, wide(&mut c, 63)][n % 8];
            let centre = (wide(&mut c, 21) << 64) + edge;
            assert_eq!(ours.round(&mut d, centre), theirs.round(&mut e, centre));
        }
        assert_eq!(d.u64(), e.u64());
    }

    #[test]
    fn quotients_are_cut_toward_zero() {
        let mut d = Draw::new("glaze/test", &[b"ratio"]);
        for (c, den) in
            [(25u128 << 96, 135_000u128 * 135_000 * 2520), (7 << 96, 12 << 31), (3, 7), (1 << 60, 1)]
        {
            let (ratio, most) = (Ratio::new(c, den), (1i64 << 62) - 1);
            let multiples = (1..40).flat_map(|k| [-1, 0, 1].map(|e| (k * den as i128 + e) as i64));
            for x in multiples.chain([0, most]).chain((0..2000).map(|_| wide(&mut d, 56) as i64)) {
                for x in [x, -x] {
                    assert_eq!(
                        ratio.of(x),
                        fixed::mul_div(x as i128, c as i128, den as i128),
                        "{x} {c} {den}"
                    );
                }
            }
        }
    }

    /// On random entries, on halves of the last place, and at the ends of the ranges with all signs alike.
    #[test]
    fn products_are_glazes() {
        let mut d = Draw::new("glaze/test", &[b"products"]);
        for bits in [116, 100, 48, 47] {
            let (a, b) =
                ([0; N].map(|_| wide(&mut d, bits)), [0; N].map(|_| wide(&mut d, 213 - bits.max(100))));
            assert!(mul_wide(&a, &b) == ring::mul_wide(&a, &b));
        }
        let (a, b) = ([0; N].map(|_| wide(&mut d, 8) << 47), [0; N].map(|_| (wide(&mut d, 8) | 1) << 48));
        assert!(mul_wide(&a, &b) == ring::mul_wide(&a, &b));
        let (a, b) = ([(1 << 64) - (1 << 20); N], [(1 << 64) + (1 << 20); N]);
        assert!(mul_wide(&a, &b) == ring::mul_wide(&a, &b));
        let limbs = |h: &Wide| [limb(h, 0), limb(h, 1), limb(h, 2), limb(h, 3)];
        // The sums of Glaze's program hold 127 bits, so a long rest meets a short h there, and each limb its own end.
        for (x, h) in [(1 << 27, (1 << 81) - 1), (1 << 10, (1 << 108) - 1), (1 << 21, (1 << 97) - 1)] {
            for (x, h) in [(x, h), (-x, h), (x, -h - 1), (-x, -h - 1)] {
                assert!(mul_limbs(&[x; N], &limbs(&[h; N])) == ring::mul_int(&[x; N], &[h; N]));
            }
        }
        let (mut top, end) = ([0i64; N], 1 << 27);
        add_product(&[end; N], &limb(&[-(1 << 108); N], 3), &mut top);
        assert_eq!(top[N - 1], -(1 << 62));
    }

    /// The figures of the head, on each row. Gamma is at most B^2 (1 / tau + sqrt(254) / spread) at a root.
    #[test]
    fn rows_keep_the_ranges() {
        for row in crate::rows::ROWS.into_iter().chain(crate::rows::GROUPED) {
            let (v, f) = (glaze::key::three_variances(&crate::rows::follows(&row).score), row.core.format);
            assert!(v.iter().all(|v| 14 * 14 * v.0 < v.1 << 40 && v.0 > v.1 << 24 && v.0 < v.1 << 32));
            assert!(14 * 14 * 256 * (f.l() + f.k()) <= 868 * 868);
            let (tau, spread) = (f.tau() as i64, f.spread_hundredths());
            assert!(row.b5 * row.b5 * (spread + 1600 * tau) * 64 < 10_000_000_000 * tau * spread);
        }
    }

    /// Centres at the ends of the ranges of rest and draw, on a centred row and on a plain one.
    #[test]
    fn centres_are_glazes_at_the_ends() {
        let mut d = Draw::new("glaze/test", &[b"ends"]);
        for (wide_part, end) in [((9 << 31, 5), 1), ((1 << 33, 7), 1), ((9 << 31, 5), -1), ((1 << 33, 7), 0)]
        {
            let mut entry = |bits: u32| if end == 0 { wide(&mut d, bits) as i64 } else { end << bits };
            let x: Vec<Int> = (0..15).map(|_| [0; N].map(|_| entry(27))).collect();
            let n0: Vec<Int> = (0..15).map(|_| [0; N].map(|_| entry(23))).collect();
            let (inverse, phi) = ([0; N].map(|_| wide(&mut d, 80)), [0; N].map(|_| wide(&mut d, 60)));
            let g: Vec<i128> = (0..N).map(|_| wide(&mut d, 84)).collect();
            let (rest, variances) = (Rest { x, scale: 2520 }, [(1 << 34, 7), (1 << 33, 7)]);
            let (kappa, bound) = ([0; N], (0, 0));
            let t = Tested { rest, kappa, inverse, phi, variances, wide: wide_part, row: 0, bound, l: 7 };
            assert!(centres(&t, &g, &n0) == glaze::nonce::centres(&t, &g, &n0));
            let two = glaze::key::weigh_wide(&glaze::key::part_sums(7, &t.rest.x, &n0), &variances, 2520);
            assert_eq!(weigh(&t, &n0) == two, wide_part == variances[1]);
        }
    }
}
