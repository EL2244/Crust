//! Shared bits and trits modulo P from opened squares and cubes. All values here but points are public.
use crate::Abort;
use seed_engine::large;
use seed_engine::large::P;

/// The odd part of P - 1 = 2^6 ODD.
const ODD: u64 = (P - 1) >> 6;
/// The exponent of a cube root.
const THIRD: u64 = 112_470_112_651_307;
/// A root of -3.
const ROOT: u64 = 142_677_775_827_555;

/// The powers of g = 31^ODD.
fn powers() -> [u64; 64] {
    let (mut out, g) = ([1; 64], large::power(31, ODD));
    for e in 1..64 {
        out[e] = large::mul(out[e - 1], g);
    }
    out
}

/// The e under 32 with g^(2 e) = x, or 64.
fn half_of(powers: &[u64; 64], x: u64) -> usize {
    let mut half = 64;
    for e in 0..32 {
        if powers[2 * e] == x {
            half = e;
        }
    }
    half
}

/// 1 / r for the root r of a square in [1, (P - 1) / 2], or 0 on zero or on no square. With w = x^((ODD - 1) / 2),
/// x w^2 = g^e, and w g^(-e / 2) inverts a root.
fn over_root(powers: &[u64; 64], square: u64) -> u64 {
    let w = large::power(square, ODD / 2);
    let half = half_of(powers, large::mul(square, large::mul(w, w)));
    if half == 64 {
        return 0;
    }
    let inverse = large::mul(w, powers[(64 - half) % 64]);
    if large::mul(square, inverse) > P / 2 { P - inverse } else { inverse }
}

/// 1 / c for c = cube^THIRD, or 0 on zero or on no cube.
fn over_cube(cube: u64) -> u64 {
    let t = large::power(cube, P - 1 - THIRD);
    if large::mul(large::mul(t, t), large::mul(t, cube)) == 1 { t } else { 0 }
}

/// Appends the points of the bits (a / r + 1) / 2, for the root r of the opened square. Test on zero or on no square.
pub fn bits(points: &[u64], squares: &[u64], out: &mut Vec<u64>) -> Result<(), Abort> {
    let (powers, mut good) = (powers(), true);
    for i in 0..squares.len() {
        let inverse = over_root(&powers, squares[i]);
        good &= inverse != 0;
        out.push(large::mul(large::add(large::mul(points[i], inverse), 1), P / 2 + 1));
    }
    if good { Ok(()) } else { Err(Abort::Test) }
}

/// Appends the points of the trits (a / c - a^2 / c^2) / ROOT for c = (a^3)^THIRD, from points of a and of a^2. Test on
/// zero or on no cube.
pub fn trits(points: &[u64], kept: &[u64], cubes: &[u64], out: &mut Vec<u64>) -> Result<(), Abort> {
    let (scale, mut good) = (large::inverse(ROOT), true);
    for i in 0..cubes.len() {
        let t = over_cube(cubes[i]);
        good &= t != 0;
        out.push(large::mul(large::sub(points[i], large::mul(kept[i], t)), large::mul(t, scale)));
    }
    if good { Ok(()) } else { Err(Abort::Test) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digits_are_even_and_false_values_fail() {
        let mut s = seed_engine::hash::oracle("frazil/test", &[]);
        let a: Vec<u64> = (0..3000).map(|_| large::draw(&mut s)).collect();
        let two: Vec<u64> = a.iter().map(|&x| large::mul(x, x)).collect();
        let three: Vec<u64> = a.iter().zip(&two).map(|(&x, &y)| large::mul(x, y)).collect();
        let (mut b, mut t) = (Vec::new(), Vec::new());
        assert!(bits(&a, &two, &mut b).is_ok() && trits(&a, &two, &three, &mut t).is_ok());
        assert!((0..3000).all(|i| b[i] == (a[i] <= P / 2) as u64));
        let counts = [0, 1, P - 1].map(|v| t.iter().filter(|&&x| x == v).count());
        assert!(counts.iter().sum::<usize>() == 3000 && counts.iter().all(|c| (900..1100).contains(c)));
        for x in [0, 31] {
            for (at, one) in [(0, [1; 3]), (1, [1; 3]), (2, [1; 3])] {
                let mut shown = one;
                assert!(bits(&one, &shown, &mut b).is_ok() && trits(&one, &one, &shown, &mut t).is_ok());
                shown[at] = x;
                assert!(bits(&one, &shown, &mut b).is_err() && trits(&one, &one, &shown, &mut t).is_err());
            }
        }
    }
}
