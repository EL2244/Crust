//! Arithmetic in F_q beyond ring's sums and products: powers, inverses, square and cube roots, and the
//! quadratic character. Roots and characters are taken of opened values alone.
use alloc::vec::Vec;
pub use mldsa::ring::{Q, add, mul, reduce, sub};

/// The inverse of 2.
pub const HALF: u32 = 4190209;

/// -x.
pub fn neg(x: u32) -> u32 {
    sub(0, x)
}

/// a^e, for a public exponent.
pub fn pow(a: u32, e: u32) -> u32 {
    let mut result = 1;
    let mut base = a;
    let mut rest = e;
    while rest > 0 {
        if rest % 2 == 1 {
            result = mul(result, base);
        }
        base = mul(base, base);
        rest /= 2;
    }
    result
}

/// The inverse of a, and 0 for 0.
pub fn inverse(a: u32) -> u32 {
    pow(a, Q - 2)
}

/// The inverses of a list of values by one inversion and three products each. A zero gives 0 and leaves the
/// others right.
pub fn inverses(a: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut running = 1;
    for i in 0..a.len() {
        out.push(running);
        if a[i] != 0 {
            running = mul(running, a[i]);
        }
    }
    let mut back = inverse(running);
    let mut j = a.len();
    while j > 0 {
        j -= 1;
        if a[j] == 0 {
            out[j] = 0;
        } else {
            out[j] = mul(out[j], back);
            back = mul(back, a[j]);
        }
    }
    out
}

/// The quadratic character: 1 for a nonzero square, q - 1 for a non-square, and 0 for 0.
pub fn chi(a: u32) -> u32 {
    pow(a, (Q - 1) / 2)
}

/// Whether a is a quadratic non-residue. Zero is not.
pub fn is_non_residue(a: u32) -> bool {
    chi(a) == Q - 1
}

/// The root of a square g that lies in [0, (q - 1)/2], or None if g is no square (Tonelli and Shanks, with
/// q - 1 = 2^13 * 1023). The root of 0 is 0.
pub fn low_root(g: u32) -> Option<u32> {
    if g == 0 {
        return Some(0);
    }
    if chi(g) != 1 {
        return None;
    }
    // 10 is a non-residue, so c = 10^1023 has order 2^13. Throughout, r^2 = g t.
    let mut r = pow(g, 512);
    let mut t = pow(g, 1023);
    let mut c = 1938117;
    let mut i = 0;
    while i < 12 {
        let c2 = mul(c, c);
        if pow(t, 1 << (11 - i)) != 1 {
            t = mul(t, c2);
            r = mul(r, c);
        }
        c = c2;
        i += 1;
    }
    if r > (Q - 1) / 2 { Some(Q - r) } else { Some(r) }
}

/// The exponent that takes a cube g to one of its cube roots: 3 e = 1 mod (q - 1)/3.
pub const CUBE_ROOT: u32 = 1862315;

/// s = g^CUBE_ROOT, a cube root of g if g is a nonzero cube, or None otherwise.
pub fn cube_root(g: u32) -> Option<u32> {
    if g == 0 {
        return None;
    }
    let s = pow(g, CUBE_ROOT);
    if mul(mul(s, s), s) == g { Some(s) } else { None }
}

/// A square root of -3, which turns (w - w^2) into 1 or -1 for a cube root of unity w other than 1.
pub const ROOT_MINUS_3: u32 = 1898495;

/// The centred value of x in [-(q - 1)/2, (q - 1)/2].
pub fn centre(x: u32) -> i64 {
    if x > (Q - 1) / 2 { x as i64 - Q as i64 } else { x as i64 }
}

/// The field element of a small signed integer.
pub fn of_signed(x: i64) -> u32 {
    let r = x % (Q as i64);
    if r < 0 { (r + Q as i64) as u32 } else { r as u32 }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roots_and_characters() {
        assert_eq!(mul(ROOT_MINUS_3, ROOT_MINUS_3), Q - 3);
        assert!(is_non_residue(5) && is_non_residue(10));
        for g in [1u32, 4, 9, 12345, 7777777] {
            let s = mul(g, g);
            let r = low_root(s).unwrap();
            assert_eq!(mul(r, r), s);
            assert!(r <= (Q - 1) / 2);
        }
        assert_eq!(low_root(5), None);
        let c = mul(mul(777, 777), 777);
        let s = cube_root(c).unwrap();
        assert_eq!(mul(mul(s, s), s), c);
        let inv = inverses(&[3, 0, 5]);
        assert_eq!((mul(inv[0], 3), inv[1], mul(inv[2], 5)), (1, 0, 1));
    }
}
