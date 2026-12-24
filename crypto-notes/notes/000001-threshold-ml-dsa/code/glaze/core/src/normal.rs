//! Samplers of the latent and the nonce: standard normal values and the chi radius within a shell by inversion, and the
//! discrete Gaussian of deviation 16 around a real centre by rejection from a table. No branch, index or division
//! depends on a secret, apart from redraws whose number is opened.
use crate::draw::Draw;
use crate::fixed;
use crate::fixed::ONE;
use crate::tables::KEEP;
use crate::tables::LOG2;
use crate::tables::NORMAL;
use crate::tables::RADIUS_HIGH;
use crate::tables::RADIUS_LOW;
use crate::tables::ROUND;
use core::hint::black_box;

/// Bits after the point of a standard normal value.
pub const NORMAL_FRAC: u32 = 80;
/// Bits after the point in the Chebyshev series.
const WIDE: u32 = 112;
/// Terms of the series on a piece, and the number of pieces.
const TERMS: usize = 32;
const PIECES: usize = 7;

/// All ones if x is negative as a signed word, else zero. Each mask passes through black_box, a best-effort
/// barrier that keeps the compiler from turning it back into a branch.
fn negative(x: u64) -> u64 {
    black_box(((x as i64) >> 63) as u64)
}

/// All ones if x is zero, else zero.
pub(crate) fn zero(x: u64) -> u64 {
    negative(!x & x.wrapping_sub(1))
}

/// a where the mask is all ones, b where it is zero.
fn pick(mask: u64, a: u64, b: u64) -> u64 {
    b ^ (mask & (a ^ b))
}

/// A mask of 64 bits as one of 128.
fn widen(mask: u64) -> i128 {
    mask as i64 as i128
}

/// floor(a b / 2^WIDE), for a quotient below 2^127 in magnitude: the unsigned product of the two's complements, less
/// 2^128 b if a is negative and 2^128 a if b is.
fn mul_wide(a: i128, b: i128) -> i128 {
    let (hi, lo) = fixed::wide_mul(a as u128, b as u128);
    let over_a = widen(negative((a >> 64) as u64)) & b;
    let over_b = widen(negative((b >> 64) as u64)) & a;
    let hi = hi.wrapping_sub(over_a as u128).wrapping_sub(over_b as u128);
    ((hi << (128 - WIDE)) | (lo >> WIDE)) as i128
}

/// The Chebyshev series with coefficients c at t in [-1, 1], by Clenshaw's rule.
fn chebyshev(c: &[i128], t: i128) -> i128 {
    let mut b = [0i128; 2];
    for i in 1..c.len() {
        b = [c[c.len() - i] + mul_wide(2 * t, b[0]) - b[1], b[0]];
    }
    c[0] + mul_wide(t, b[0]) - b[1]
}

/// Shifts q left until its top bit is set, by 64, 32, ..., 1 bits where so many top bits are zero, and gives the
/// shift, for q of at least 2^64.
fn normalize(q: &mut [u64; 3]) -> u64 {
    let z = zero(q[2]);
    q[2] = pick(z, q[1], q[2]);
    q[1] = pick(z, q[0], q[1]);
    q[0] &= !z;
    let mut k = z & 64;
    for i in 0..6 {
        let c = 32 >> i;
        let z = zero(q[2] >> (64 - c));
        q[2] = pick(z, (q[2] << c) | (q[1] >> (64 - c)), q[2]);
        q[1] = pick(z, (q[1] << c) | (q[0] >> (64 - c)), q[1]);
        q[0] = pick(z, q[0] << c, q[0]);
        k += z & c;
    }
    k
}

/// For a tail chance q in [2^-127, 1/2], with 192 bits after the point in three words from the lowest: a mask for each
/// piece, set at the i with l = -log2 q in [2^i, 2^(i + 1)], and the place t = 2^(1 - i) l - 3 of l in that piece. An
/// inverse distribution function is smooth in l on each piece, however thin the tail.
fn locate(mut q: [u64; 3]) -> ([u64; PIECES], i128) {
    let k = normalize(&mut q);
    // q = m 2^-k with m in [1/2, 1), and l = k - log2 m lies in (k, k + 1]; k = 0 only at q = 1/2.
    let x = ((((q[2] as u128) << 64 | q[1] as u128) >> (126 - WIDE)) as i128) - (3 << WIDE);
    let l = ((k as i128) << WIDE) + chebyshev(&LOG2, x);
    let mut here = [0u64; PIECES];
    let mut t = 0i128;
    for i in 0..PIECES {
        here[i] = zero(((k | 1) >> i) ^ 1);
        t |= widen(here[i]) & ((2 * l) >> i);
    }
    (here, t - (3 << WIDE))
}

/// Reads every row, and adds to c the row of the marked piece if the mask on is set.
fn gather(c: &mut [i128; TERMS], rows: &[[i128; TERMS]; PIECES], here: &[u64; PIECES], on: u64) {
    for i in 0..PIECES {
        let m = widen(black_box(here[i] & on));
        for j in 0..TERMS {
            c[j] |= m & rows[i][j];
        }
    }
}

/// x with the given bits after the point in place of WIDE, rounded to the nearest.
fn narrow(x: i128, bits: u32) -> i128 {
    (x + (1 << (WIDE - bits - 1))) >> (WIDE - bits)
}

/// The normal value with the sign of the top bit of x and |z| = Phi^-1(1 - (x' + 1) / 2^192) for the other 191 bits
/// x' >= 2^96, in three words from the lowest. It has NORMAL_FRAC bits after the point and is within 2^-80 of the exact
/// value.
pub fn standard_at(x: [u64; 3]) -> i128 {
    let mut q = [x[0], x[1], x[2] & (u64::MAX >> 1)];
    let mut carry = 1u128;
    for w in 0..3 {
        let t = q[w] as u128 + carry;
        q[w] = t as u64;
        carry = t >> 64;
    }
    let (here, t) = locate(q);
    let mut c = [0i128; TERMS];
    gather(&mut c, &NORMAL, &here, u64::MAX);
    let minus = widen(negative(x[2]));
    (narrow(chebyshev(&c, t), NORMAL_FRAC) ^ minus) - minus
}

/// A standard normal value with NORMAL_FRAC bits after the point, from 192 uniform bits, drawn again (with chance
/// 2^-95) while |z| would pass 11.24.
pub fn standard(d: &mut Draw) -> i128 {
    loop {
        let x = [d.u64(), d.u64(), d.u64()];
        if ct::open(zero((x[2] << 1) | (x[1] >> 32)) == 0) {
            return standard_at(x);
        }
    }
}

/// A vector of n independent standard normal values, with NORMAL_FRAC bits after the point.
pub fn vector_wide(d: &mut Draw, n: usize) -> Vec<i128> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(standard(d));
    }
    out
}

/// The same with 64 bits after the point.
pub fn vector(d: &mut Draw, n: usize) -> Vec<i128> {
    let mut out = vector_wide(d, n);
    for i in 0..n {
        out[i] = (out[i] + (1 << (NORMAL_FRAC - fixed::FRAC - 1))) >> (NORMAL_FRAC - fixed::FRAC);
    }
    out
}

/// The level p = p_s + u (p_(s+1) - p_s) of shell s as q = p, or as q = 1 - p where the mask high is set, with 192 bits
/// after the point in three words from the lowest. The levels are 2^-78, k/32, 31/32 + k/1024 and 1 - 2^-78, so q is
/// a/1024 (and 2^-78 in shell 0) plus or minus u times the width: 1/32 or 1/1024, less 2^-78 in shells 0 and 62.
fn level(s: u64, u: u128, high: u64) -> [u64; 3] {
    let top = negative(30u64.wrapping_sub(s));
    let a = pick(top, 63 - s, pick(high, 1024u64.wrapping_sub(32 * s), 32 * s));
    let base = [0, zero(s) & (1 << 50), a << 54];
    let part = [
        pick(top, (u as u64) << 54, (u as u64) << 59),
        pick(top, (u >> 10) as u64, (u >> 5) as u64),
        pick(top, (u >> 74) as u64, (u >> 69) as u64),
    ];
    let end = zero(s) | zero(s ^ 62);
    let less = [(u >> 14) as u64 & end, (u >> 78) as u64 & end, 0];
    // One of part and less is subtracted, as its complement plus one.
    let mut q = [0u64; 3];
    let mut carry = 1u128;
    for w in 0..3 {
        let t = base[w] as u128 + (part[w] ^ high) as u128 + (less[w] ^ !high) as u128 + carry;
        q[w] = t as u64;
        carry = t >> 64;
    }
    q
}

/// The chi_257 value F^-1(p_s + u (p_(s+1) - p_s)) of shell s < 63, for u read as u / 2^128, with F the distribution
/// function and p_s the level of the shell's lower end. It has 64 bits after the point and is within 2^-64 of the exact
/// value. Shells from 16 on invert the upper tail.
pub fn radius_at(s: usize, u: u128) -> i128 {
    let high = negative(15u64.wrapping_sub(s as u64));
    let (here, t) = locate(level(s as u64, u, high));
    let mut c = [0i128; TERMS];
    gather(&mut c, &RADIUS_LOW, &here, !high);
    gather(&mut c, &RADIUS_HIGH, &here, high);
    narrow(chebyshev(&c, t), fixed::FRAC)
}

/// 128 uniform bits, the high half first.
fn wide(d: &mut Draw) -> u128 {
    let hi = d.u64();
    let lo = d.u64();
    (hi as u128) << 64 | lo as u128
}

/// A chi_257 value within shell s < 63, by inversion of 128 uniform bits.
pub fn radius(d: &mut Draw, s: usize) -> i128 {
    radius_at(s, wide(d))
}

/// The table sampler of the integers with weights exp(-y^2 / 2 r^2), r = 16. Each mass is rounded down to 128 bits and
/// the leftover is drawn again, so no value is likelier than under the exact law by more than a factor 1 + 2^-119.
pub struct Rounder {
    /// sums[i] is the sum of the masses of -REACH..=i - REACH, for i in 0..=2 REACH.
    sums: Vec<u128>,
}

/// The deviation of the final rounding.
pub const ROUND_DEVIATION: i128 = 16;
const REACH: i128 = 14 * ROUND_DEVIATION;
/// The values of the table, -REACH..=REACH.
const PLACES: usize = 2 * REACH as usize + 1;

impl Rounder {
    /// Builds the partial sums.
    pub fn new() -> Rounder {
        let mut sums = Vec::with_capacity(PLACES);
        let mut acc = 0u128;
        for i in 0..PLACES {
            let y = i as i128 - REACH;
            acc += ROUND[y.max(-y) as usize];
            sums.push(acc);
        }
        Rounder { sums }
    }

    /// The number of partial sums at or below u, by a scan of them all: REACH + y where u names the value y, and PLACES
    /// where u lies in the leftover.
    fn place(&self, u: u128) -> u64 {
        let mut above = 0u64;
        for i in 0..PLACES {
            above += u.overflowing_sub(self.sums[i]).1 as u64;
        }
        PLACES as u64 - above
    }

    /// A value of the discrete Gaussian of deviation 16 around the fixed-point centre c: y from the centred table, z =
    /// round(c) + y, kept with chance exp((2 y f - f^2 - REACH) / 2 r^2) for f = c - round(c), and never from the
    /// leftover. A try is kept with the same chance at every centre, up to the roundings and a smoothing factor, so the
    /// number of tries is opened.
    pub fn round(&self, d: &mut Draw, c: i128) -> i64 {
        let base = (c + ONE / 2) >> fixed::FRAC;
        let f = c - (base << fixed::FRAC);
        loop {
            let place = self.place(wide(d));
            let y = place as i128 - REACH;
            // t = (2 y f - f^2) / r^2.
            let t = ((2 * y).wrapping_mul(f) - fixed::mul(f, f)) << (WIDE - fixed::FRAC - 8);
            let keep = (chebyshev(&KEEP, t) >> (WIDE - fixed::FRAC)) & widen(!zero(place ^ PLACES as u64));
            if ct::open((d.u64() as i128) < keep) {
                return (base + y) as i64;
            }
        }
    }
}

impl Default for Rounder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tables::ENDS;

    const EXACT: &str = include_str!("../vectors/exact.txt");

    fn f(x: i128) -> f64 {
        x as f64 / ONE as f64
    }

    #[test]
    fn normal_moments() {
        let mut d = Draw::new("glaze/test", &[b"normal"]);
        let n = 200000;
        let v = vector(&mut d, n);
        let moment = |k: i32| v.iter().map(|&x| f(x).powi(k)).sum::<f64>() / n as f64;
        let (m1, m2, m3, m4) = (moment(1), moment(2), moment(3), moment(4));
        let near = m1.abs() < 0.01 && (m2 - 1.0).abs() < 0.015 && m3.abs() < 0.04 && (m4 - 3.0).abs() < 0.1;
        assert!(near, "{m1} {m2} {m3} {m4}");
    }

    /// Against the exact mean and variance of chi_257 within each shell, from vectors/exact.txt.
    #[test]
    fn radius_moments_in_each_shell() {
        let mut d = Draw::new("glaze/test", &[b"radius"]);
        let (n, mut seen) = (20000, 0);
        for line in EXACT.lines().filter(|l| l.starts_with("m ")) {
            let w: Vec<&str> = line.split(' ').collect();
            let s: usize = w[1].parse().unwrap();
            let (mean, var): (f64, f64) = (w[2].parse().unwrap(), w[3].parse().unwrap());
            let (mut sum, mut sq) = (0.0, 0.0);
            for _ in 0..n {
                let r = radius(&mut d, s);
                assert!(ENDS[s] <= r && r <= ENDS[s + 1] + 1, "shell {s}");
                sum += f(r) - mean;
                sq += (f(r) - mean) * (f(r) - mean);
            }
            let (off, got) = (sum / n as f64, sq / n as f64);
            assert!(off.abs() < 4.5 * (var / n as f64).sqrt(), "shell {s}: the mean is off by {off}");
            assert!((got / var - 1.0).abs() < 0.07, "shell {s}: variance {got}, not {var}");
            seen += 1;
        }
        assert_eq!(seen, 63);
    }

    #[test]
    fn radius_reads_sixteen_bytes() {
        for s in 0..63 {
            let mut d = Draw::new("glaze/test", &[b"count"]);
            let mut e = Draw::new("glaze/test", &[b"count"]);
            radius(&mut d, s);
            e.fill(&mut [0u8; 16]);
            assert_eq!(d.u64(), e.u64(), "shell {s}");
        }
    }

    fn median(v: &[f64]) -> f64 {
        let mut v = v.to_vec();
        v.sort_by(f64::total_cmp);
        v[v.len() / 2]
    }

    /// The greatest over the least of the times of a sampler, over each shell with fresh values of u and over the two
    /// end shells with u near 0 and near 1. The cases take short turns in an order drawn for each round, a turn's time
    /// is read against the median of its round, so that the load of the machine drops out, and a case's time is the
    /// median over its turns.
    fn time_spread(sampler: fn(usize, u128) -> i128) -> f64 {
        let mut cases: Vec<(usize, u32, u128)> = (0..63).map(|s| (s, 0, 0)).collect();
        for s in [0, 62] {
            for shift in [20, 60, 100, 127] {
                cases.extend([(s, shift, 0), (s, shift, u128::MAX)]);
            }
        }
        let mut d = Draw::new("glaze/test", &[b"time"]);
        let mut turns = vec![Vec::new(); cases.len()];
        for _ in 0..500 {
            let us: Vec<u128> = (0..8).map(|_| wide(&mut d)).collect();
            let mut round = vec![0.0; cases.len()];
            // The number of cases, 79, is prime, so each step walks through them all.
            let step = 1 + d.below(78) as usize;
            for i in 0..79 {
                let case = (i + 1) * step % 79;
                let (s, shift, flip) = cases[case];
                let start = std::time::Instant::now();
                for &u in &us {
                    black_box(sampler(black_box(s), black_box((u >> shift) ^ flip)));
                }
                round[case] = start.elapsed().as_nanos() as f64;
            }
            let usual = median(&round);
            turns.iter_mut().zip(&round).for_each(|(t, x)| t.push(x / usual));
        }
        let times: Vec<f64> = turns.iter().map(|t| median(t)).collect();
        times.iter().fold(0.0, |m: f64, &x| m.max(x)) / times.iter().fold(f64::MAX, |m, &x| m.min(x))
    }

    /// The control sums one more series in one shell, which the measure must see.
    #[test]
    fn radius_time_is_flat() {
        let uneven = |s, u| radius_at(s, u) ^ if s == 40 { chebyshev(&LOG2, (u >> 20) as i128) } else { 0 };
        let (flat, control) = (time_spread(radius_at), time_spread(uneven));
        assert!(flat < 1.1 && control > 1.1, "{flat} {control}");
    }

    /// Each value takes exactly its mass of the 2^128 draws, the masses reach 13 deviations, and the leftover names none.
    #[test]
    fn rounding_table_gives_each_value_its_mass() {
        let r = Rounder::new();
        let last = r.sums[PLACES - 1];
        assert!(u128::MAX - last < 448 && ROUND[208] > 0 && ROUND[209] == 0);
        assert_eq!((r.place(0), r.place(last - 1)), (224 - 208, 224 + 208));
        assert_eq!((r.place(last), r.place(u128::MAX)), (PLACES as u64, PLACES as u64));
        for y in -208i64..=208 {
            let (i, mass) = ((y + 224) as usize, ROUND[y.unsigned_abs() as usize]);
            assert_eq!((r.place(r.sums[i] - mass), r.place(r.sums[i] - 1)), (i as u64, i as u64));
            let exact =
                (-(y * y) as f64 / 512.0).exp() / (16.0 * core::f64::consts::TAU.sqrt()) * 2f64.powi(128);
            assert!((mass as f64 - exact).abs() <= 1.0 + 1e-13 * exact, "{y}");
        }
    }

    /// The chance to keep a try, against 2^88 times its exact value.
    #[test]
    fn keep_against_exact_vectors() {
        let mut seen = 0;
        for line in EXACT.lines().filter(|l| l.starts_with("k ")) {
            let w: Vec<i128> = line[2..].split(' ').map(|x| x.parse().unwrap()).collect();
            let off = narrow(chebyshev(&KEEP, w[0] << (WIDE - 4)), 88) - w[1];
            assert!(off.abs() < 1 << 13, "{}: off by {off} / 2^88", w[0]);
            seen += 1;
        }
        assert_eq!(seen, 33);
        assert_eq!(REACH * 16, 7 * 2 * ROUND_DEVIATION * ROUND_DEVIATION, "KEEP takes REACH / 2 r^2 = 7/16");
    }

    /// The margin on the mean is under the distance of 0.4 and -7.5 from the integers, so the keep step is seen.
    #[test]
    fn rounding_is_centred() {
        let r = Rounder::new();
        let mut d = Draw::new("glaze/test", &[b"round"]);
        for &c in &[0.0f64, 0.4, -7.5, 1234.9] {
            let mut sum = 0i64;
            let mut sq = 0i64;
            for _ in 0..60000 {
                let z = r.round(&mut d, (c * ONE as f64) as i128);
                sum += z;
                sq += z * z;
            }
            let m = sum as f64 / 60000.0;
            let var = sq as f64 / 60000.0 - m * m;
            assert!((m - c).abs() < 0.25 && (var.sqrt() - 16.0).abs() < 0.2, "{c}: {m} {var}");
        }
    }
}
