//! Standard normal values for the public rotation, by the method of Box and Muller in fixed point with 48 bits after
//! the point. A fixed integer program, so every party and every build gets the same values.
use crate::draw::Draw;

/// Bits after the point.
pub const BITS: u32 = 48;
const ONE: i128 = 1 << BITS;
/// ln 2 and 2 pi, rounded.
const LN2: i128 = 195_103_586_505_167;
const TWO_PI: i128 = 1_768_559_438_007_110;

/// a b / 2^48, rounded: the program m of the specification.
pub(crate) fn mul(a: i128, b: i128) -> i128 {
    (a * b + (1 << (BITS - 1))) >> BITS
}

/// ln(x / 2^64) for an integer x in [1, 2^64]: x = m 2^e with m in [1, 2), then 2 atanh((m - 1) / (m + 1)) to 16 terms.
fn ln_fraction(x: i128) -> i128 {
    let lead = 127 - x.leading_zeros() as i32;
    let m = (x << BITS) >> lead;
    let t = ((m - ONE) << BITS) / (m + ONE);
    let t2 = mul(t, t);
    let mut term = t;
    let mut sum = 0i128;
    for k in 0..16 {
        sum += term / (2 * k + 1);
        term = mul(term, t2);
    }
    2 * sum + (lead as i128 - 64) * LN2
}

/// cos and sin of 2 pi v for v in [0, 1).
pub(crate) fn cos_sin(v: i128) -> (i128, i128) {
    let eighth = ONE / 8;
    let o = (v / eighth) as usize;
    let mut w = v - o as i128 * eighth;
    let odd = o % 2 == 1;
    if odd {
        w = eighth - w;
    }
    let a = mul(w, TWO_PI);
    let a2 = mul(a, a);
    let (mut c, mut s, mut tc, mut ts) = (ONE, a, ONE, a);
    for k in 1..9 {
        tc = -mul(tc, a2) / ((2 * k - 1) * (2 * k));
        ts = -mul(ts, a2) / ((2 * k) * (2 * k + 1));
        c += tc;
        s += ts;
    }
    let (c, s) = if odd { (s, c) } else { (c, s) };
    match o / 2 {
        0 => (c, s),
        1 => (-s, c),
        2 => (-c, -s),
        _ => (s, -c),
    }
}

/// Two standard normal values, from 64 random bits each for u and v, drawn again while u is below 2^-36, where its cell
/// is too wide to fix the radius.
pub fn pair(d: &mut Draw) -> (i128, i128) {
    let mut x = d.u64();
    let mut y = d.u64();
    while x < 1 << 28 {
        x = d.u64();
        y = d.u64();
    }
    let l = ln_fraction(x as i128 + 1);
    let v = (y >> (64 - BITS)) as i128;
    let r2 = (-2 * l) as u128;
    let r = (r2 << BITS).isqrt() as i128;
    let (c, s) = cos_sin(v);
    (mul(r, c), mul(r, s))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn moments_of_the_radius_and_ends_of_the_logarithm() {
        let mut d = Draw::new("glaze/test", &[b"quick"]);
        let n = 20000;
        let (mut s1, mut s2) = (0f64, 0f64);
        for _ in 0..n / 2 {
            let (a, b) = pair(&mut d);
            for x in [a, b] {
                let f = x as f64 / ONE as f64;
                s1 += f;
                s2 += f * f;
            }
        }
        let m = s1 / n as f64;
        let v = s2 / n as f64 - m * m;
        assert!(m.abs() < 0.03 && (v - 1.0).abs() < 0.04, "{m} {v}");
        assert!((ln_fraction(1 << 63) + LN2).abs() < 1 << 4);
        assert!(ln_fraction(1 << 64).abs() < 1 << 4);
        // The logarithm never passes zero near u = 1, where a positive value would have no root.
        for j in 0..20000 {
            assert!(ln_fraction((1 << 64) - (j << 14)) <= 0, "{j}");
        }
        let (c, s) = cos_sin(ONE / 8 + 12345);
        assert!((mul(c, c) + mul(s, s) - ONE).abs() < 1 << 6);
    }
}
