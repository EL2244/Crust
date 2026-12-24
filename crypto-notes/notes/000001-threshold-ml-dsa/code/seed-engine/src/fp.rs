//! Residues modulo p = 1021, and their check ring F_p[X] / (X^26 - X - 9).
use crate::Abort;
use crate::Set;
use crate::wire;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// p.
pub const MOD: u32 = 1021;
/// The degree of the check ring.
pub const DEGREE: usize = 26;

/// x mod p. The product with 2^41 / p, rounded down, gives the quotient or one less.
#[inline(always)]
pub fn reduce(x: u32) -> u32 {
    once(x.wrapping_sub((((x as u64).wrapping_mul(2153793590) >> 41) as u32).wrapping_mul(MOD)))
}

/// x mod p, for any word. 2^32 is 108 modulo p.
#[inline(always)]
pub fn reduce_word(x: u64) -> u32 {
    reduce(reduce((x >> 32) as u32).wrapping_mul(108).wrapping_add(reduce(x as u32)))
}

#[inline(always)]
fn once(x: u32) -> u32 {
    let y = x.wrapping_sub(MOD);
    y.wrapping_add(MOD & (y >> 31).wrapping_neg())
}

/// a + b.
#[inline(always)]
pub fn add(a: u32, b: u32) -> u32 {
    once(a.wrapping_add(b))
}

/// a - b.
#[inline(always)]
pub fn sub(a: u32, b: u32) -> u32 {
    once(a.wrapping_add(MOD).wrapping_sub(b))
}

/// a b.
#[inline(always)]
pub fn mul(a: u32, b: u32) -> u32 {
    reduce(a.wrapping_mul(b))
}

/// 1 / x for a public x, and 0 for 0.
pub fn inverse(x: u32) -> u32 {
    let (mut out, mut base) = (1, x);
    for i in 0..10 {
        if ((MOD - 2) >> i) & 1 == 1 {
            out = mul(out, base);
        }
        base = mul(base, base);
    }
    out
}

/// phi_U(j) modulo p, with the value 1 at slot s, which is the point -s. Holder j has the point j + 1.
pub fn phi_at(set: Set, j: usize, s: usize) -> u32 {
    let (mut above, mut below) = (1, 1);
    for u in 0..32 {
        if (set >> u) & 1 == 1 {
            above = mul(above, sub(u + 1, j as u32 + 1));
            below = mul(below, u + 1 + s as u32);
        }
    }
    mul(above, inverse(below))
}

/// L_j modulo p over the panel, in interpolation at slot s.
pub fn lagrange_at(panel: Set, j: usize, s: usize) -> u32 {
    inverse(phi_at(panel & !(1 << j), j, s))
}

/// Fills out by BelowP, which keeps the low ten bits of two bytes if they lie under p. Time shows which strings
/// were refused.
pub fn residues(s: &mut Stream, out: &mut [u32]) {
    let (mut bytes, mut at) = ([0u8; 272], 0);
    while at < out.len() {
        let count = if out.len() - at < 136 { out.len() - at } else { 136 };
        s.squeeze(&mut bytes[..2 * count]);
        for i in 0..count {
            let x = bytes[2 * i] as u32 | (bytes[2 * i + 1] as u32 & 3) << 8;
            out[at] = x;
            at += ct::open(x.wrapping_sub(MOD) >> 31) as usize;
        }
    }
    bytes.zeroize();
}

/// count public residues of ten bits, from exactly their bytes.
pub fn take(b: &[u8], count: usize) -> Result<Vec<u32>, Abort> {
    let (out, mut over) = (wire::take_values(b, count, 10)?, false);
    for i in 0..count {
        over |= out[i] >= MOD;
    }
    if over { Err(Abort::Malformed) } else { Ok(out) }
}

/// Elements from their coefficients, 26 to an element.
pub fn elements(values: &[u32]) -> Vec<P> {
    let mut out = vec![P::ZERO; values.len() / DEGREE];
    for i in 0..out.len() {
        out[i].0.copy_from_slice(&values[DEGREE * i..DEGREE * (i + 1)]);
    }
    out
}

/// An element of the check ring, by its coefficients under p, lowest first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct P(pub [u32; DEGREE]);

impl zeroize::DefaultIsZeroes for P {}

/// The products that a sum holds. Each adds less than 2^25 to a word.
pub const TERMS: usize = 128;
const _: () = assert!((TERMS * DEGREE) as u64 * 1023 * 1023 < 1 << 32);

/// Products of residues that a word holds beside a residue. Unit tests take fewer, so that they reach the reductions.
pub(crate) const ROOM: usize = if cfg!(test) { 3 } else { MOST_ROOM };
const MOST_ROOM: usize = 4000;
const _: () = assert!(MOST_ROOM as u64 * 1020 * 1020 + 1020 < 1 << 32);

/// A sum of products before its reduction.
#[derive(Clone, Copy)]
pub struct Sum([u32; 56]);

/// The coefficients of an element between seven zeros on each side, the form that products read.
#[derive(Clone, Copy)]
pub struct Padded([u32; 40]);

impl Default for Padded {
    fn default() -> Padded {
        Padded([0; 40])
    }
}

impl zeroize::DefaultIsZeroes for Padded {}

impl Default for Sum {
    fn default() -> Sum {
        Sum([0; 56])
    }
}

impl zeroize::DefaultIsZeroes for Sum {}

impl Sum {
    /// Adds a X^i b, for i under 26.
    #[inline(always)]
    pub fn add_shifted(&mut self, a: u32, i: usize, b: &P) {
        let to = &mut self.0[i..i + DEGREE];
        for k in 0..DEGREE {
            to[k] = to[k].wrapping_add((a & 1023).wrapping_mul(b.0[k] & 1023));
        }
    }

    /// Adds the terms a_i X^i b for i from FROM up to TO to the eight words from 8 V on. The masks change nothing, and
    /// let the compiler take short products.
    #[inline(always)]
    fn add_run<const V: usize, const FROM: usize, const TO: usize>(&mut self, a: &P, b: &Padded) {
        let mut sum = [0u32; 8];
        for i in FROM..TO {
            let (x, from) = (a.0[i] & 1023, &b.0[8 * V + 7 - i..8 * V + 15 - i]);
            for l in 0..8 {
                sum[l] = sum[l].wrapping_add(x.wrapping_mul(from[l] & 1023));
            }
        }
        for l in 0..8 {
            self.0[8 * V + l] = self.0[8 * V + l].wrapping_add(sum[l]);
        }
    }

    /// Adds a b.
    #[inline(always)]
    pub fn add_product(&mut self, a: &P, b: &Padded) {
        self.add_run::<0, 0, 8>(a, b);
        self.add_run::<1, 0, 16>(a, b);
        self.add_run::<2, 0, 24>(a, b);
        self.add_run::<3, 0, 26>(a, b);
        self.add_run::<4, 7, 26>(a, b);
        self.add_run::<5, 15, 26>(a, b);
        self.add_run::<6, 23, 26>(a, b);
    }

    /// The element. X^(26 + i) is X^(i + 1) + 9 X^i, and i is at most 24.
    #[inline(always)]
    pub fn reduce(&self) -> P {
        let mut w = reduced(&self.0);
        let top = w[DEGREE];
        w[DEGREE] = 0;
        let mut out = high(&w);
        w[DEGREE] = top;
        add_low(&mut out, &w);
        P(out)
    }
}

/// The words modulo p, after one zero.
#[inline(always)]
fn reduced(sum: &[u32; 56]) -> [u32; 2 * DEGREE + 1] {
    let mut w = [0; 2 * DEGREE + 1];
    for i in 0..2 * DEGREE {
        w[i + 1] = reduce(sum[i]);
    }
    w
}

/// What the words from number 26 on add to each coefficient.
#[inline(always)]
fn high(w: &[u32; 2 * DEGREE + 1]) -> [u32; DEGREE] {
    let mut out = [0; DEGREE];
    for i in 0..DEGREE {
        out[i] = w[DEGREE + 1 + i].wrapping_mul(9).wrapping_add(w[DEGREE + i]);
    }
    out
}

/// Adds the words below number 27, and reduces.
#[inline(always)]
fn add_low(out: &mut [u32; DEGREE], w: &[u32; 2 * DEGREE + 1]) {
    for i in 0..DEGREE {
        out[i] = reduce(out[i].wrapping_add(w[i + 1]));
    }
}

impl P {
    /// Zero.
    pub const ZERO: P = P([0; DEGREE]);

    /// A residue as an element. The node m is the residue m.
    pub fn embed(a: u32) -> P {
        let mut out = P::ZERO;
        out.0[0] = a;
        out
    }

    /// The sum.
    #[inline(always)]
    pub fn plus(&self, b: &P) -> P {
        let mut out = [0; DEGREE];
        for i in 0..DEGREE {
            out[i] = add(self.0[i], b.0[i]);
        }
        P(out)
    }

    /// The difference.
    #[inline(always)]
    pub fn minus(&self, b: &P) -> P {
        let mut out = [0; DEGREE];
        for i in 0..DEGREE {
            out[i] = sub(self.0[i], b.0[i]);
        }
        P(out)
    }

    /// The product with a residue.
    pub fn scale(&self, a: u32) -> P {
        let mut out = [0; DEGREE];
        for i in 0..DEGREE {
            out[i] = mul(self.0[i], a);
        }
        P(out)
    }

    /// The form that products read.
    #[inline(always)]
    pub fn padded(&self) -> Padded {
        let mut out = Padded::default();
        out.0[7..7 + DEGREE].copy_from_slice(&self.0);
        out
    }

    /// The product.
    pub fn times(&self, b: &P) -> P {
        let mut sum = Sum::default();
        sum.add_product(self, &b.padded());
        sum.reduce()
    }

    /// The inner product of two vectors of one length.
    pub fn dot(a: &[P], b: &[P]) -> P {
        let (mut out, mut sum, mut right) = (P::ZERO, Sum::default(), [Padded::default(); 16]);
        for run in 0..a.len().div_ceil(16) {
            let here = if a.len() - 16 * run < 16 { a.len() - 16 * run } else { 16 };
            for i in 0..here {
                right[i] = b[16 * run + i].padded();
            }
            for i in 0..here {
                sum.add_product(&a[16 * run + i], &right[i]);
            }
            if (run + 1) % (TERMS / 16) == 0 {
                out = out.plus(&sum.reduce());
                sum = Sum::default();
            }
        }
        right[..if a.len() < 16 { a.len() } else { 16 }].zeroize();
        out.plus(&sum.reduce())
    }

    /// 26 values by BelowP.
    pub fn draw(s: &mut Stream) -> P {
        let mut out = P::ZERO;
        residues(s, &mut out.0);
        out
    }

    /// Whether a public element is one of the nodes 0 to 14.
    pub fn is_node(&self) -> bool {
        self.0[0] < 15 && *self == P::embed(self.0[0])
    }

    /// The weights of the nodes 0 to n - 1 at a public element.
    pub fn basis(n: usize, at: &P) -> Vec<P> {
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let (mut above, mut below) = (P::embed(1), 1);
            for m in 0..n {
                if m != i {
                    above = above.times(&at.minus(&P::embed(m as u32)));
                    below = mul(below, sub(i as u32, m as u32));
                }
            }
            out.push(above.scale(inverse(below)));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash;

    /// x^(p^n), by n powers to the p.
    fn frobenius(x: &P, n: usize) -> P {
        let square =
            |out: P, i: u32| if MOD >> i & 1 == 1 { out.times(&out).times(x) } else { out.times(&out) };
        if n == 0 { *x } else { frobenius(&(0..10).rev().fold(P::embed(1), square), n - 1) }
    }

    /// The degree of the greatest common divisor of a and the modulus.
    fn common(a: &P) -> usize {
        let (mut a, mut b) = (a.0.to_vec(), vec![0; DEGREE + 1]);
        (b[0], b[1], b[DEGREE]) = (MOD - 9, MOD - 1, 1);
        loop {
            while a.last() == Some(&0) {
                a.pop();
            }
            if a.is_empty() {
                return b.len() - 1;
            }
            while b.len() >= a.len() {
                let (factor, from) = (mul(b[b.len() - 1], inverse(a[a.len() - 1])), b.len() - a.len());
                (0..a.len()).for_each(|i| b[from + i] = sub(b[from + i], mul(factor, a[i])));
                b.pop();
            }
            core::mem::swap(&mut a, &mut b);
        }
    }

    fn plain(a: &P, b: &P) -> P {
        let mut w = [0; 2 * DEGREE];
        (0..DEGREE * DEGREE).for_each(|k| w[k / DEGREE + k % DEGREE] += a.0[k / DEGREE] * b.0[k % DEGREE]);
        for i in (DEGREE..2 * DEGREE).rev() {
            (w[i - DEGREE], w[i - DEGREE + 1]) =
                (w[i - DEGREE] + 9 * (w[i] % MOD), w[i - DEGREE + 1] + w[i] % MOD);
        }
        P(core::array::from_fn(|i| w[i] % MOD))
    }

    /// Rabin's test: X^(p^26) = X, and X^(p^13) - X and X^(p^2) - X are prime to the modulus.
    #[test]
    fn the_modulus_is_irreducible() {
        let mut x = P::ZERO;
        x.0[1] = 1;
        assert!((2..32).all(|d| !MOD.is_multiple_of(d)) && frobenius(&x, 26) == x);
        assert_eq!([13, 2, 26].map(|n| common(&frobenius(&x, n).minus(&x))), [0, 0, 26]);
    }

    #[test]
    fn numbers_reduce() {
        let edges = (0..4 * MOD).flat_map(|i| [i, u32::MAX - i, (1 << 31) + i, (1 << 31) - i]);
        assert!(edges.chain((0..u32::MAX).step_by(9973)).all(|x| reduce(x) == x % MOD));
        for x in [0, 1 << 32, u64::MAX, u64::MAX - 1021] {
            assert_eq!(reduce_word(x) as u64, x % MOD as u64);
        }
        assert!((1..MOD).all(|a| mul(a, inverse(a)) == 1 && add(a, sub(0, a)) == 0));
        assert!(
            take(&[252, 3], 1) == Ok(vec![1020]) && take(&[253, 3], 1).is_err() && take(&[0, 4], 1).is_err()
        );
    }

    #[test]
    fn products_match_the_plain_rule() {
        let mut s = hash::oracle("seed-engine/test", &[]);
        let mut a = vec![P::ZERO, P::embed(1), P([MOD - 1; DEGREE])];
        a.extend((0..30).map(|_| P::draw(&mut s)));
        assert!(a.iter().all(|x| a.iter().all(|y| x.times(y) == plain(x, y))));
        let most = vec![a[2]; 1000];
        assert_eq!(P::dot(&most, &most), plain(&a[2], &a[2]).scale(1000));
        let nodes: Vec<P> = (0..15).map(P::embed).collect();
        assert_eq!(P::dot(&P::basis(15, &a[5]), &nodes), a[5]);
        assert!(nodes[14].is_node() && !P::embed(15).is_node() && !a[5].is_node());
    }

    #[test]
    fn weights_interpolate_at_each_slot() {
        for s in 0..9 {
            let value = |j: usize| mul(lagrange_at(0b1011010, j, s), reduce(7 + (j as u32 + 1).pow(3)));
            assert_eq!([1, 3, 4, 6].iter().fold(0, |sum, &j| add(sum, value(j))), sub(7, (s * s * s) as u32));
        }
    }

    #[test]
    fn strings_from_p_on_are_refused() {
        let (mut bytes, mut got) = (vec![0; 8000], vec![0; 3000]);
        hash::oracle("seed-engine/test", &[]).squeeze(&mut bytes);
        residues(&mut hash::oracle("seed-engine/test", &[]), &mut got);
        let all: Vec<u32> = bytes.chunks(2).map(|b| (b[0] as u32 + 256 * b[1] as u32) % 1024).collect();
        assert!(all[..3000].iter().any(|&x| x >= MOD));
        assert_eq!(got, all.into_iter().filter(|&x| x < MOD).take(3000).collect::<Vec<_>>());
    }
}
