//! A uniform direction in 257 dimensions from roots and quotients. The squared radii of the 129 pairs of a uniform point
//! on the sphere in 258 dimensions are the gaps between 128 sorted uniform values, and the angles are uniform. No branch,
//! index or division depends on a secret, apart from the verdicts of second draws, which are opened.
use crate::params::DIM;
use crate::wide;
use crate::wide::Wide;
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fixed;
use zeroize::Zeroizing;

/// Pairs of coordinates.
const PAIRS: usize = DIM.div_ceil(2);
/// A number of 192 bits, from the lowest word.
type Long = [u64; 3];

/// a - b modulo 2^192, and all ones if a is below b.
#[inline(always)]
fn minus(a: &Long, b: &Long) -> (Long, u64) {
    let (mut out, mut borrow) = ([0; 3], 0u64);
    for w in 0..3 {
        let t = (a[w] as u128).wrapping_sub(b[w] as u128 + borrow as u128);
        (out[w], borrow) = (t as u64, (t >> 127) as u64);
    }
    (out, black_box(borrow).wrapping_neg())
}

/// Puts the smaller of two values at the place i and the larger at j.
#[inline(always)]
fn order(s: &mut [Long; PAIRS - 1], i: usize, j: usize) {
    let (mut x, mut y) = (s[i], s[j]);
    let swap = minus(&y, &x).1;
    for w in 0..3 {
        let t = swap & (x[w] ^ y[w]);
        x[w] ^= t;
        y[w] ^= t;
    }
    s[i] = x;
    s[j] = y;
}

/// Sorts by Batcher's network of merges by odd and even places.
fn sort(s: &mut [Long; PAIRS - 1]) {
    let n = s.len();
    let mut p = 1;
    while p < n {
        let mut k = p;
        while k >= 1 {
            for j in (k % p..n - k).step_by(2 * k) {
                for i in j..j + k {
                    if i / (2 * p) == (i + k) / (2 * p) {
                        order(s, i, i + k);
                    }
                }
            }
            k /= 2;
        }
        p *= 2;
    }
}

/// All ones in 128 bits if a - b borrows, for a and b below 2^127.
#[inline(always)]
fn short(a: u128, b: u128) -> u128 {
    black_box((a.wrapping_sub(b) >> 127) as u64).wrapping_neg() as i64 as i128 as u128
}

/// The integer roots of two values below 4^steps, for steps up to 120. Two at a time keep the processor busy.
fn roots(x: [Wide; 2], steps: u32) -> [u128; 2] {
    let mut rest = [x[0].up(256 - 2 * steps).halves(), x[1].up(256 - 2 * steps).halves()];
    let (mut left, mut root) = ([0u128; 2], [0u128; 2]);
    for _ in 0..steps {
        for l in 0..2 {
            let (hi, lo) = rest[l];
            let (r, trial) = ((left[l] << 2) | (hi >> 126), (root[l] << 2) | 1);
            let less = short(r, trial);
            rest[l] = ((hi << 2) | (lo >> 126), lo << 2);
            left[l] = r.wrapping_sub(trial).wrapping_add(trial & less);
            root[l] = (root[l] << 1) | (less.wrapping_add(1));
        }
    }
    root
}

/// The quotients of two values by d, rounded down, for d below 2^126 and quotients below 2^steps, steps up to 127.
fn quotients(x: [Wide; 2], d: u128, steps: u32) -> [u128; 2] {
    let mut left = [x[0].down(steps) as u128, x[1].down(steps) as u128];
    let mut out = [x[0].halves().1 << (128 - steps), x[1].halves().1 << (128 - steps)];
    for _ in 0..steps {
        for l in 0..2 {
            // out gives up a bit of the value at its top and takes a bit of the quotient at its end.
            let r = (left[l] << 1) | (out[l] >> 127);
            let less = short(r, d);
            left[l] = r.wrapping_sub(d).wrapping_add(d & less);
            out[l] = (out[l] << 1) | (less.wrapping_add(1));
        }
    }
    out
}

/// x^2 + y^2, and whether it lies from 2^204 + 2^106 to 2^208 - 2^106.
fn ring(x: i128, y: i128) -> (Wide, bool) {
    let square = Wide::product(x, x).plus(Wide::product(y, y));
    let (low, high) = (Wide::of((1 << 98) + 1).up(106), Wide::of((1 << 102) - 1).up(106));
    let outside = black_box(square.minus(low).halves().0 | high.minus(square).halves().0);
    (square, outside >> 127 == 0)
}

/// The unit vector, with 80 bits after the point, for sorted values whose largest is at least 2^191 and for points in
/// the ring.
fn of_coins(s: &[Long; PAIRS - 1], points: &[[i128; 2]; PAIRS]) -> Vec<i128> {
    let mut z = Zeroizing::new([0i128; 2 * PAIRS]);
    for j in 0..PAIRS {
        let (from, to) = (if j > 0 { s[j - 1] } else { [0; 3] }, if j + 1 < PAIRS { s[j] } else { [0; 3] });
        let gap = minus(&to, &from).0;
        let gap = Wide::of(gap[2] as i128)
            .up(64)
            .plus(Wide::of(gap[1] as i128))
            .up(64)
            .plus(Wide::of(gap[0] as i128));
        let [r, n] = roots([gap, ring(points[j][0], points[j][1]).0], 104);
        // A quotient of a negative value rounds away from zero.
        let (n, mut sizes, mut signs) = (n << 16, [Wide::ZERO; 2], [0; 2]);
        for l in 0..2 {
            signs[l] = wide::negative(points[j][l]);
            let size = wide::pick(signs[l], points[j][l].wrapping_neg(), points[j][l]);
            sizes[l] = Wide::product(size, r as i128).plus(Wide::of(wide::pick(
                signs[l],
                n.wrapping_sub(1) as i128,
                0,
            )));
        }
        let q = quotients(sizes, n, 81);
        for l in 0..2 {
            z[2 * j + l] = wide::pick(signs[l], (q[l] as i128).wrapping_neg(), q[l] as i128);
        }
    }
    let mut square = Wide::ZERO;
    for t in 0..DIM {
        square = square.plus(Wide::product(z[t], z[t]));
    }
    let inverse = fixed::wide_div(1 << 64, 0, square.up(32).root() as u128) as i128;
    let mut out = Vec::with_capacity(DIM);
    for t in 0..DIM {
        out.push(Wide::product(z[t], inverse).down(96));
    }
    out
}

/// 105 bits of 14 bytes, less 2^104.
fn coordinate(d: &mut Draw) -> i128 {
    let mut b = Zeroizing::new([0u8; 16]);
    d.fill(&mut b[..14]);
    ((u128::from_le_bytes(*b) & ((1 << 105) - 1)) as i128).wrapping_sub(1 << 104)
}

/// Draws 128 values of 24 bytes, again while all lie below 2^191, then for each pair two coordinates of 14 bytes, again
/// until they lie in the ring.
pub fn draw(d: &mut Draw) -> Vec<i128> {
    let mut s = Zeroizing::new([[0u64; 3]; PAIRS - 1]);
    loop {
        for j in 0..PAIRS - 1 {
            s[j] = [d.u64(), d.u64(), d.u64()];
        }
        sort(&mut s);
        if ct::open(s[PAIRS - 2][2] >> 63 == 1) {
            break;
        }
    }
    let mut points = Zeroizing::new([[0i128; 2]; PAIRS]);
    for j in 0..PAIRS {
        loop {
            points[j] = [coordinate(d), coordinate(d)];
            if ct::open(ring(points[j][0], points[j][1]).1) {
                break;
            }
        }
    }
    of_coins(&s, &points)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::latent::tests::{Steps, lines};

    #[test]
    fn the_network_sorts() {
        let mut d = Draw::new("pingo/test", &[b"sort"]);
        for round in 0..300 {
            // Few different words give ties in each place.
            let mut word = || if round % 2 == 0 { d.u64() } else { d.below(3).wrapping_sub(1) };
            let mut s: [Long; 128] = core::array::from_fn(|_| [word(), word(), word()]);
            let mut want = s;
            want.sort_by_key(|x| [x[2], x[1], x[0]]);
            sort(&mut s);
            assert_eq!(s, want);
        }
    }

    #[test]
    fn the_ring_has_its_ends() {
        // (2^102 + 8)^2 is 2^204 + 2^106 + 64, and (2^104 - 2)^2 is 2^208 - 2^106 + 4.
        assert!(ring((1 << 102) + 8, 0).1 && !ring((1 << 102) + 7, 0).1 && ring(0, -(1 << 102) - 8).1);
        assert!(ring((1 << 104) - 3, 0).1 && !ring((1 << 104) - 2, 0).1 && !ring(-(1 << 104), -(1 << 104)).1);
        assert!(ring(1 << 102, 1 << 53).1 && !ring(1 << 102, (1 << 53) - 1).1 && !ring(0, 0).1);
    }

    #[test]
    fn vector_directions() {
        let all = lines("a");
        assert_eq!(all.len(), 8);
        for w in all {
            let (mut steps, cut) = (Steps(w[0] as u64), w[1] as u32);
            // All values but the last are cut short, which gives small and equal gaps.
            let mut s: [Long; 128] =
                core::array::from_fn(|_| [steps.next() >> cut, steps.next() >> cut, steps.next() >> cut]);
            s[0][2] |= 1 << 63;
            sort(&mut s);
            let points = core::array::from_fn(|_| {
                loop {
                    let p = [0; 2].map(|_| (steps.wide() >> 23) as i128 - (1 << 104));
                    if ring(p[0], p[1]).1 {
                        break p;
                    }
                }
            });
            let got = of_coins(&s, &points);
            let sum = (0..DIM).fold(0i128, |h, t| (h * 1_000_003 + got[t]).rem_euclid(1 << 100));
            assert_eq!([got[0], got[1], got[255], got[256], sum], w[2..]);
        }
    }
}
