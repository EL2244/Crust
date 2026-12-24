//! Number-theoretic transforms of Z[Z]/(Z^d + 1) modulo a prime p below 2^61 with p = 1 mod 2N, for each
//! power of two d from 4 to N. The butterflies are Harvey's, with Shoup's quotients for the fixed roots, and
//! products of values use Montgomery's reduction. No step branches on a value or indexes by one.
use super::N;

/// A prime of the transform, with its roots.
pub struct Ntt {
    pub prime: u64,
    /// The inverse of the prime mod 2^64.
    inverse: u64,
    /// At place k the power brv(k) of a root psi of order 2N, where brv reverses log2 N bits. The first d
    /// places serve degree d.
    roots: [u64; N],
    /// The quotient floor(2^64 w/p) of each root w.
    quotients: [u64; N],
}

/// x less m if x is at least m, for x - m between -2^63 and 2^63.
#[inline(always)]
pub const fn less(x: u64, m: u64) -> u64 {
    let y = x.wrapping_sub(m);
    y.wrapping_add(m & ((y as i64) >> 63) as u64)
}

/// x mod p, in [0, p), for x below 8p.
#[inline(always)]
const fn least(x: u64, p: u64) -> u64 {
    less(less(less(x, 4 * p), 2 * p), p)
}

/// The high word of a product.
#[inline(always)]
const fn high(a: u64, b: u64) -> u64 {
    ((a as u128).wrapping_mul(b as u128) >> 64) as u64
}

/// a w mod p or that plus p, for any a and a fixed w below p with its quotient.
#[inline(always)]
const fn times(a: u64, w: u64, quotient: u64, p: u64) -> u64 {
    a.wrapping_mul(w).wrapping_sub(high(a, quotient).wrapping_mul(p))
}

/// The quotient of a public factor below p.
const fn quotient(w: u64, p: u64) -> u64 {
    (((w as u128) << 64) / p as u128) as u64
}

/// log2 N.
const LOG_N: u32 = 14;

/// The reversal of the low log2 N bits.
pub const fn reversed(k: usize) -> usize {
    let (mut reversed, mut rest, mut i) = (0, k, 0);
    while i < LOG_N {
        reversed = 2 * reversed + rest % 2;
        rest /= 2;
        i += 1;
    }
    reversed
}

/// Two forward layers on four values below 8p, which stay below 8p: a block splits by its root, and its
/// halves by theirs. The three roots come with their quotients.
#[inline(always)]
fn split(x: [u64; 4], w: &[u64; 6], p: u64) -> [u64; 4] {
    let (x0, x1) = (less(x[0], 4 * p), less(x[1], 4 * p));
    let (t2, t3) = (times(x[2], w[0], w[1], p), times(x[3], w[0], w[1], p));
    let (y0, y2) = (x0.wrapping_add(t2), x0.wrapping_add(2 * p).wrapping_sub(t2));
    let (y1, y3) = (x1.wrapping_add(t3), x1.wrapping_add(2 * p).wrapping_sub(t3));
    let (t1, t3) = (times(y1, w[2], w[3], p), times(y3, w[4], w[5], p));
    let (z1, z3) = (y0.wrapping_add(2 * p).wrapping_sub(t1), y2.wrapping_add(2 * p).wrapping_sub(t3));
    [y0.wrapping_add(t1), z1, y2.wrapping_add(t3), z3]
}

/// Two backward layers on four values below 2p, which stay below 2p. Each root is minus the inverse of the
/// forward one, so each difference is taken the other way round.
#[inline(always)]
fn join(x: [u64; 4], w: &[u64; 6], p: u64) -> [u64; 4] {
    let (y0, y2) = (x[0].wrapping_add(x[1]), x[2].wrapping_add(x[3]));
    let y1 = times(x[1].wrapping_add(2 * p).wrapping_sub(x[0]), w[2], w[3], p);
    let y3 = times(x[3].wrapping_add(2 * p).wrapping_sub(x[2]), w[4], w[5], p);
    let (z0, z1) = (less(less(y0.wrapping_add(y2), 4 * p), 2 * p), less(y1.wrapping_add(y3), 2 * p));
    let z2 = times(y2.wrapping_add(4 * p).wrapping_sub(y0), w[0], w[1], p);
    [z0, z1, z2, times(y3.wrapping_add(2 * p).wrapping_sub(y1), w[0], w[1], p)]
}

/// split on the four quarters of a block, place by place.
fn split_block(block: &mut [u64], w: &[u64; 6], p: u64) {
    let quarter = block.len() / 4;
    let (low, high) = block.split_at_mut(2 * quarter);
    let ((x0, x1), (x2, x3)) = (low.split_at_mut(quarter), high[..2 * quarter].split_at_mut(quarter));
    for i in 0..quarter {
        [x0[i], x1[i], x2[i], x3[i]] = split([x0[i], x1[i], x2[i], x3[i]], w, p);
    }
}

/// join on the four quarters of a block, place by place.
fn join_block(block: &mut [u64], w: &[u64; 6], p: u64) {
    let quarter = block.len() / 4;
    let (low, high) = block.split_at_mut(2 * quarter);
    let ((x0, x1), (x2, x3)) = (low.split_at_mut(quarter), high[..2 * quarter].split_at_mut(quarter));
    for i in 0..quarter {
        [x0[i], x1[i], x2[i], x3[i]] = join([x0[i], x1[i], x2[i], x3[i]], w, p);
    }
}

impl Ntt {
    /// The tables of a prime and a root psi of order 2N.
    pub const fn new(prime: u64, psi: u64) -> Self {
        assert!(
            prime < 1 << 61 && prime % (2 * N as u64) == 1,
            "the prime fits the butterflies and splits the ring"
        );
        let (mut roots, mut quotients, mut power, mut e) = ([0; N], [0; N], 1, 0);
        while e < N {
            roots[reversed(e)] = power;
            quotients[reversed(e)] = quotient(power, prime);
            power = (power as u128 * psi as u128 % prime as u128) as u64;
            e += 1;
        }
        assert!(power == prime - 1, "psi has order 2N");
        let (mut inverse, mut i) = (prime, 0);
        while i < 5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(prime.wrapping_mul(inverse)));
            i += 1;
        }
        Self { prime, inverse, roots, quotients }
    }

    /// The roots at three places, each with its quotient.
    #[inline(always)]
    fn three(&self, k: usize, k0: usize, k1: usize) -> [u64; 6] {
        let (w, q) = (&self.roots, &self.quotients);
        [w[k], q[k], w[k0], q[k0], w[k1], q[k1]]
    }

    /// x/2^64 mod p, in [0, p), for x below 2^65 p.
    #[inline(always)]
    pub fn reduce(&self, x: u128) -> u64 {
        let (p, m) = (self.prime, (x as u64).wrapping_mul(self.inverse));
        let t = ((x >> 64) as u64).wrapping_add(p).wrapping_sub(high(m, p));
        less(less(t, 2 * p), p)
    }

    /// a + b mod p, for a and b below p.
    #[inline(always)]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        less(a.wrapping_add(b), self.prime)
    }

    /// Multiplies values below 2^64 by a public factor below p.
    pub fn scale(&self, a: &mut [u64], factor: u64) {
        let (p, q) = (self.prime, quotient(factor, self.prime));
        for i in 0..a.len() {
            a[i] = less(times(a[i], factor, q, p), p);
        }
    }

    /// Transforms an element in place. Its coefficients, below 4p, stand in d rows of equal width, and each
    /// column is an element of degree d. Row j gets the values, below p, at psi_d^(2 brv_d(j) + 1), for the
    /// root psi_d of order 2d and the reversal of log2 d bits.
    pub fn forward(&self, a: &mut [u64], d: usize) {
        let (len, p, mut blocks) = (a.len(), self.prime, 1);
        assert!(d.is_power_of_two() && d >= 4 && d <= N && len % d == 0, "d is a power of two from 4 to N");
        if d.ilog2() % 2 == 1 {
            let (low, high) = a.split_at_mut(len / 2);
            for i in 0..low.len() {
                let t = times(high[i], self.roots[1], self.quotients[1], p);
                high[i] = low[i].wrapping_add(2 * p).wrapping_sub(t);
                low[i] = low[i].wrapping_add(t);
            }
            blocks = 2;
        }
        while blocks < d && 4 * blocks < len {
            let size = len / blocks;
            for b in 0..blocks {
                let k = blocks + b;
                split_block(&mut a[size * b..size * (b + 1)], &self.three(k, 2 * k, 2 * k + 1), p);
            }
            blocks *= 4;
        }
        // Blocks of four values take a loop of their own, since they are many and short.
        if blocks < d {
            for b in 0..blocks {
                let (k, x) = (blocks + b, &mut a[4 * b..4 * b + 4]);
                let z = split([x[0], x[1], x[2], x[3]], &self.three(k, 2 * k, 2 * k + 1), p);
                x.copy_from_slice(&[least(z[0], p), least(z[1], p), least(z[2], p), least(z[3], p)]);
            }
        } else {
            for i in 0..len {
                a[i] = least(a[i], p);
            }
        }
    }

    /// Undoes forward on one column but for a factor d: it takes values below 2p to d times the coefficients,
    /// below 2p.
    pub fn backward(&self, a: &mut [u64]) {
        let (d, p) = (a.len(), self.prime);
        assert!(d.is_power_of_two() && d >= 4 && d <= N, "d is a power of two from 4 to N");
        // The inverse of the root at place m + i, for m blocks, is minus the root at place 2m - 1 - i.
        let mut blocks = d / 4;
        for b in 0..blocks {
            let (k, x) = (2 * blocks - 1 - b, &mut a[4 * b..4 * b + 4]);
            let z = join([x[0], x[1], x[2], x[3]], &self.three(k, 2 * k + 1, 2 * k), p);
            x.copy_from_slice(&z);
        }
        blocks /= 4;
        while blocks >= 1 {
            let size = d / blocks;
            for b in 0..blocks {
                let k = 2 * blocks - 1 - b;
                join_block(&mut a[size * b..size * (b + 1)], &self.three(k, 2 * k + 1, 2 * k), p);
            }
            blocks /= 4;
        }
        if d.ilog2() % 2 == 1 {
            let (low, high) = a.split_at_mut(d / 2);
            for i in 0..low.len() {
                let t = high[i].wrapping_add(2 * p).wrapping_sub(low[i]);
                low[i] = less(low[i].wrapping_add(high[i]), 2 * p);
                high[i] = times(t, self.roots[1], self.quotients[1], p);
            }
        }
    }
}
