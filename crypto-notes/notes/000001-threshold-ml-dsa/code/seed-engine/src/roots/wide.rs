//! The same bits and trits modulo P.
use super::picks;
use crate::Abort;
use crate::prime;
use crate::prime::P;
use crate::prime::TWIST;
use zeroize::Zeroizing;

/// P - 1 is 2^18 times this odd number.
const ODD: u64 = (P - 1) >> 18;
/// 1 / 2.
const HALF: u64 = P / 2 + 1;
/// The power of a cube that is one of its roots, and a root of -3.
const THIRD: u64 = 80_552_121_248_427;
const GAP: u64 = 16_231_567_131_392;

/// 1 / r for the root r in [1, (P - 1) / 2] of a public value, and 0 for 0. With w = x^((ODD - 1) / 2), the value x w^2
/// has a power of two as its order, and powers of TWIST^ODD clear it from the top. None if x is no square.
fn inverse_root(x: u64) -> Option<u64> {
    let (mut w, mut c) = (prime::power(x, ODD / 2), prime::power(TWIST, ODD));
    for i in 0..17 {
        if prime::power(prime::mul(x, prime::mul(w, w)), 1 << (16 - i)) != 1 {
            w = prime::mul(w, c);
        }
        c = prime::mul(c, c);
    }
    let root = prime::mul(x, w);
    if prime::mul(root, root) != x { None } else { Some(if root > P / 2 { P - w } else { w }) }
}

/// The points of count bits, as roots::bits gives them.
pub fn bits(points: &[u64], squares: &[u64], count: usize) -> Result<Zeroizing<Vec<u64>>, Abort> {
    ct::wiped!(1 << 12, {
        assert!(points.len() == squares.len() && count <= points.len());
        let (pick, mut inverse, mut good) = (picks(squares, count, P)?, vec![0; squares.len()], true);
        for i in 0..squares.len() {
            match inverse_root(squares[i]) {
                Some(x) => inverse[i] = x,
                None => good = false,
            }
        }
        if !good {
            return Err(Abort::Test);
        }
        let mut out = Zeroizing::new(Vec::with_capacity(count));
        for i in 0..count {
            let sign = prime::mul(points[pick[i]], inverse[pick[i]]);
            out.push(prime::mul(prime::add(sign, 1), HALF));
        }
        Ok(out)
    })
}

/// The points of count trits (a / s - a^2 / s^2) / GAP for s = (a^3)^THIRD, as roots::trits gives them.
pub fn trits(
    points: &[u64],
    kept: &[u64],
    cubes: &[u64],
    count: usize,
) -> Result<Zeroizing<Vec<u64>>, Abort> {
    ct::wiped!(1 << 12, {
        assert!(points.len() == cubes.len() && kept.len() == cubes.len() && count <= points.len());
        let (pick, mut inverse, mut wrong) = (picks(cubes, count, P)?, vec![0; cubes.len()], false);
        for i in 0..cubes.len() {
            inverse[i] = prime::power(cubes[i], P - 1 - THIRD);
            wrong |= cubes[i] != 0 && prime::mul(prime::power(inverse[i], 3), cubes[i]) != 1;
        }
        if wrong {
            return Err(Abort::Test);
        }
        let (mut out, scale) = (Zeroizing::new(Vec::with_capacity(count)), prime::inverse(GAP));
        for i in 0..count {
            let t = inverse[pick[i]];
            let gap = prime::sub(points[pick[i]], prime::mul(kept[pick[i]], t));
            out.push(prime::mul(gap, prime::mul(t, scale)));
        }
        Ok(out)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn residues(n: usize) -> Vec<u64> {
        let mut s = crate::hash::oracle("test/wide", &[]);
        (0..n).map(|_| prime::draw(&mut s)).collect()
    }

    #[test]
    fn bits_are_signs_and_zeros_take_spares() {
        let mut a = residues(303);
        (a[5], a[77], a[300], a[9], a[10]) = (0, 0, 0, 1, P - 1);
        let mut squares: Vec<u64> = a.iter().map(|&x| prime::mul(x, x)).collect();
        let (got, from) =
            (bits(&a, &squares, 300).unwrap(), |i| [i, 301, 302][(i == 5) as usize + 2 * (i == 77) as usize]);
        assert!((0..300).all(|i| got[i] == (a[from(i)] <= P / 2) as u64));
        assert_eq!(bits(&a[..302], &squares[..302], 300), Err(Abort::Test));
        assert_eq!(bits(&[1, 1], &[P, 1], 1), Err(Abort::Malformed));
        squares[302] = prime::mul(squares[302], TWIST);
        assert_eq!(bits(&a, &squares, 5), Err(Abort::Test));
    }

    #[test]
    fn trits_take_each_value_on_one_root() {
        let third = prime::power(TWIST, (P - 1) / 3);
        let turns = |x: u64| [0, 1, 2].map(|j| prime::mul(x, prime::power(third, j)));
        let a: Vec<u64> = residues(100).into_iter().flat_map(turns).chain([0, 7]).collect();
        let kept: Vec<u64> = a.iter().map(|&x| prime::mul(x, x)).collect();
        let mut cubes: Vec<u64> = a.iter().zip(&kept).map(|(&x, &y)| prime::mul(x, y)).collect();
        for three in trits(&a, &kept, &cubes, 300).unwrap().chunks(3) {
            assert!([0, 1, P - 1].iter().all(|x| three.contains(x)));
        }
        assert!(trits(&a, &kept, &cubes, 301).is_ok() && prime::mul(GAP, GAP) == P - 3);
        assert_eq!(trits(&a[..301], &kept[..301], &cubes[..301], 301), Err(Abort::Test));
        cubes[301] = TWIST;
        assert_eq!(trits(&a, &kept, &cubes, 300), Err(Abort::Test));
    }
}
