//! Lifted bits. The square rho^2 + rho of a drawn rho modulo 2^n opens, and its even root turns the points of rho into
//! points of the bit rho mod 2, read modulo 2^n.
use crate::Abort;
use crate::gr;

/// The even root of x^2 + x = square modulo 2^n, and 1 / (-1 - 2 root), for a public even square.
fn root(square: u64) -> (u64, u64) {
    let (mut x, mut over) = (0u64, 1u64);
    for _ in 0..6 {
        let slope = x.wrapping_mul(2).wrapping_add(1);
        over = over.wrapping_mul(2u64.wrapping_sub(slope.wrapping_mul(over)));
        over = over.wrapping_mul(2u64.wrapping_sub(slope.wrapping_mul(over)));
        x = x.wrapping_sub(x.wrapping_mul(x).wrapping_add(x).wrapping_sub(square).wrapping_mul(over));
    }
    let slope = x.wrapping_mul(2).wrapping_add(1);
    over = over.wrapping_mul(2u64.wrapping_sub(slope.wrapping_mul(over)));
    (x, over.wrapping_neg())
}

/// Bit i of a reply, or 0 if there is none.
fn bit(kept: Option<&[u64]>, i: usize) -> u64 {
    if let Some(e) = kept { (e[i / 64] >> (i % 64)) & 1 } else { 0 }
}

/// The factor of rho and the constant that give weight times the lifted bit. An odd square counts as the even number
/// below it.
pub fn line(square: u64, e: u64, weight: u64) -> (u64, u64) {
    let (x, over) = root(square & !1);
    let factor = over.wrapping_mul(1u64.wrapping_sub(2 * e)).wrapping_mul(weight);
    (factor, e.wrapping_mul(weight).wrapping_sub(factor.wrapping_mul(x)))
}

/// Adds x times y, lane by lane.
#[inline(always)]
fn add_products(to: &mut [u64], x: &[u64], y: &[u64]) {
    for i in 0..to.len() {
        to[i] = to[i].wrapping_add(x[i].wrapping_mul(y[i]));
    }
}

/// Adds weight times the lifted bits to a vector of points. rho holds the points of the drawn values and squares the
/// replies. With the reply e of a kept place under rho, the bit is e + rho mod 2, and else rho mod 2. Test if a square
/// is odd.
pub fn add(
    to: &mut [u64],
    rho: &[u64],
    squares: &[u64],
    kept: Option<&[u64]>,
    weight: u64,
) -> Result<(), Abort> {
    let (count, mut odd) = (squares.len(), 0);
    assert!(to.len() == rho.len() && rho.len().is_multiple_of(count));
    let (mut factors, mut shifts) = (vec![0u64; count], vec![0u64; count]);
    for i in 0..count {
        odd |= squares[i] & 1;
        (factors[i], shifts[i]) = line(squares[i], bit(kept, i), weight);
    }
    if odd == 1 {
        return Err(Abort::Test);
    }
    for c in 0..rho.len() / count {
        add_products(&mut to[c * count..][..count], &rho[c * count..][..count], &factors);
    }
    for i in 0..count {
        to[i] = to[i].wrapping_add(shifts[i]);
    }
    Ok(())
}

/// As add, but an odd square counts as the even number below it. The check of a firm batch reads the reply as it came.
#[cfg(feature = "firm")]
pub fn add_even(to: &mut [u64], rho: &[u64], squares: &[u64], kept: Option<&[u64]>, weight: u64) {
    let mut even = squares.to_vec();
    for i in 0..even.len() {
        even[i] &= !1;
    }
    assert!(add(to, rho, &even, kept, weight).is_ok());
}

/// The low n bits of each entry.
pub fn cut(v: &mut [u64], n: usize) {
    for i in 0..v.len() {
        v[i] &= gr::mask(n);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_lifted_value_is_its_bit() {
        for n in [1, 2, 13, 17, 41] {
            let rho: Vec<u64> =
                (0..200u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 7 & gr::mask(n)).collect();
            let squares: Vec<u64> = rho.iter().map(|x| x.wrapping_mul(x + 1) & gr::mask(n)).collect();
            let (mut plain, mut flipped, e) = (vec![0; 200], vec![0; 200], [0x5555, 0, u64::MAX, 3]);
            add(&mut plain, &rho, &squares, None, 1).unwrap();
            add(&mut flipped, &rho, &squares, Some(&e), 3).unwrap();
            for i in 0..200 {
                assert_eq!(plain[i] & gr::mask(n), rho[i] & 1);
                assert_eq!(
                    flipped[i] & gr::mask(n),
                    (3 * ((rho[i] ^ (e[i / 64] >> (i % 64))) & 1)) & gr::mask(n)
                );
            }
        }
        assert_eq!(add(&mut [0], &[0], &[1], None, 1), Err(Abort::Test));
    }
}
