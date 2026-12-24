//! The Galois ring over E in which values modulo 2^n have their points. An element has m coordinates on the powers of
//! z, for the modulus of E read over the integers. All arithmetic runs modulo 2^64, and only the low n bits count. A
//! vector of count points has m planes: coordinate c of lane i stands at c count + i.
use crate::Set;
use crate::small::Small;

/// An element, with zeros from coordinate m on.
pub type Element = [u64; 8];

/// One.
pub const ONE: Element = [1, 0, 0, 0, 0, 0, 0, 0];

/// The low n bits.
pub fn mask(n: usize) -> u64 {
    (1 << n) - 1
}

/// The element whose coordinates are the bits of a.
pub fn lift(a: u8) -> Element {
    let mut out = [0; 8];
    for c in 0..8 {
        out[c] = (a as u64 >> c) & 1;
    }
    out
}

/// a - b.
pub fn sub(a: &Element, b: &Element) -> Element {
    let mut out = [0; 8];
    for c in 0..8 {
        out[c] = a[c].wrapping_sub(b[c]);
    }
    out
}

/// z a.
pub fn double(e: Small, a: &Element) -> Element {
    let mut out = [0u64; 8];
    for c in 0..e.m {
        let below = if c > 0 { a[c - 1] } else { 0 };
        out[c] = below.wrapping_sub(a[e.m - 1].wrapping_mul((e.low as u64 >> c) & 1));
    }
    out
}

/// Subtracts top times the low terms of the modulus.
#[inline(always)]
fn sub_low(e: Small, wide: &mut [u64], top: u64) {
    for c in 0..e.m {
        wide[c] = wide[c].wrapping_sub(top.wrapping_mul((e.low as u64 >> c) & 1));
    }
}

/// a b.
pub fn mul(e: Small, a: &Element, b: &Element) -> Element {
    let mut wide = [0u64; 15];
    for c in 0..e.m {
        for d in 0..e.m {
            wide[c + d] = wide[c + d].wrapping_add(a[c].wrapping_mul(b[d]));
        }
    }
    for k in 0..e.m - 1 {
        let top = wide[2 * e.m - 2 - k];
        sub_low(e, &mut wide[e.m - 2 - k..], top);
    }
    let mut out = [0; 8];
    out[..e.m].copy_from_slice(&wide[..e.m]);
    out
}

/// 1 / a for a public unit a, by six steps of Newton's rule from the inverse in E.
pub fn inverse(e: Small, a: &Element) -> Element {
    let mut low = 0;
    for c in 0..e.m {
        low |= ((a[c] & 1) as u8) << c;
    }
    let (mut out, mut two) = (lift(e.inverse(low)), ONE);
    two[0] = 2;
    for _ in 0..6 {
        out = mul(e, &out, &sub(&two, &mul(e, a, &out)));
    }
    out
}

/// The value at the point x of the polynomial with zeros at the points of the set and the value 1 at the point a.
pub fn phi(e: Small, set: Set, x: u8, a: u8) -> Element {
    let (mut over, mut under) = (ONE, ONE);
    for u in 0..32 {
        if (set >> u) & 1 == 1 {
            over = mul(e, &over, &sub(&lift(x), &lift(u as u8 + 1)));
            under = mul(e, &under, &sub(&lift(a), &lift(u as u8 + 1)));
        }
    }
    mul(e, &over, &inverse(e, &under))
}

/// The weight of holder j in interpolation at the point a from the points of the panel.
pub fn lagrange(e: Small, panel: Set, j: usize, a: u8) -> Element {
    phi(e, panel & !(1 << j), a, j as u8 + 1)
}

/// The columns of the product with a: entry d is a z^d.
pub fn columns(e: Small, a: &Element) -> [Element; 8] {
    let (mut out, mut column) = ([[0; 8]; 8], *a);
    for d in 0..e.m {
        out[d] = column;
        column = double(e, &column);
    }
    out
}

/// Lanes that a product takes at a time.
const RUN: usize = 128;

/// Adds x times a factor modulo 2^32.
#[inline(always)]
fn add_narrow(into: &mut [u64], x: &[u64], factor: u64) {
    let factor = factor as u32 as u64;
    for i in 0..into.len() {
        into[i] = into[i].wrapping_add((x[i] as u32 as u64).wrapping_mul(factor));
    }
}

/// Adds x times a factor.
#[inline(always)]
fn add_full(into: &mut [u64], x: &[u64], factor: u64) {
    for i in 0..into.len() {
        into[i] = into[i].wrapping_add(x[i].wrapping_mul(factor));
    }
}

/// Adds x times a factor modulo 2^n.
#[inline(always)]
fn add_times(into: &mut [u64], x: &[u64], factor: u64, n: usize) {
    if n <= 32 { add_narrow(into, x, factor) } else { add_full(into, x, factor) }
}

/// Adds coordinate c of a x to a run of lanes, where x starts at the first lane of the run.
#[inline(always)]
fn add_run(m: usize, into: &mut [u64], x: &[u64], count: usize, by: &[Element; 8], c: usize, n: usize) {
    let len = into.len();
    for d in 0..m {
        add_times(into, &x[d * count..][..len], by[d][c], n);
    }
}

/// Adds a x to out modulo 2^n, for vectors of points and a public a.
pub fn add_scaled(e: Small, out: &mut [u64], x: &[u64], a: &Element, n: usize) {
    let (count, by, mut at) = (out.len() / e.m, columns(e, a), 0);
    while at < count {
        let len = if count - at < RUN { count - at } else { RUN };
        for c in 0..e.m {
            add_run(e.m, &mut out[c * count + at..][..len], &x[at..], count, &by, c, n);
        }
        at += len;
    }
}

/// Coordinate 0 of a x, lane by lane, for a public a.
pub fn first(e: Small, x: &[u64], a: &Element) -> Vec<u64> {
    let (count, by) = (x.len() / e.m, columns(e, a));
    let mut out = vec![0u64; count];
    for d in 0..e.m {
        add_full(&mut out, &x[d * count..][..count], by[d][0]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weights_interpolate() {
        for (n, panel, a) in [(3, 0b111, 0), (13, 0b1_0110_0000_1101, 15), (31, 0x4001_8421u32, 40)] {
            let (e, members) = (Small::of(n), crate::program::members(panel));
            let p = |x: &Element| sub(&mul(e, x, x), &[7, 9, 0, 0, 0, 0, 0, 0]);
            let mut sum = [0; 8];
            for &j in &members {
                let term = mul(e, &lagrange(e, panel, j, a), &p(&lift(j as u8 + 1)));
                sum = sub(&sum, &sub(&[0; 8], &term));
                let low = lagrange(e, panel, j, a).iter().rev().fold(0, |s, x| 2 * s + (x & 1));
                assert_eq!(low as u8, e.lagrange_at(panel, j, a));
            }
            assert_eq!(sum, p(&lift(a)));
        }
    }
}
