//! Eight elements of F or of F' side by side, one coordinate to a Words value, with F and F' as in
//! moraine-flat.md, section 2. The eq tables and products serve the sums over slots and coefficients of
//! section 5, steps 4 and 5. Values between steps are small but need not be reduced, and each function states its bounds.
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::words::LOW;
use crate::words::Words;
use alloc::vec::Vec;
use core::array::from_fn;

const Q: u64 = fq::Q as u64;

/// For a below 2^54, returns a congruent value below 3 q.
#[inline(always)]
fn loose_q<W: Words>(a: W) -> W {
    // The quotient comes from the top bits and is at most two too low, so the remainder stays below 3 q.
    let quotient = W::splat(0).mac_high(a.shr(2), W::splat((1 << 54) / Q));
    a.mac_low(quotient, W::splat((1 << 52) - Q)).and(W::splat(LOW))
}
/// For any a, returns a congruent value below 3 q.
#[inline(always)]
fn loose_q_wide<W: Words>(a: W) -> W {
    // The bits from 46 up, times 2^46 mod q, add less than 2^41, so the sum stays below 2^54.
    loose_q(a.and(W::splat((1 << 46) - 1)).mac(a.shr(46), W::splat((1 << 46) % Q)))
}
/// Takes m from each value that is at least m.
#[inline(always)]
fn less<W: Words>(a: W, m: u64) -> W {
    // Below m the difference wraps to a large value, so the minimum keeps a.
    a.min(a.sub(W::splat(m)))
}

/// Eight elements of F, or sums of products over F.
#[derive(Clone, Copy)]
pub struct F8<W>(
    /// Coordinate t of the eight elements, one lane each.
    pub [W; fq::DEGREE],
);
/// The factors by which the coordinates of a multiply w: coordinate t of X^k w is entry t + DEGREE - 1 - k.
pub type TimesF = [u64; 2 * fq::DEGREE - 1];
/// Lists the factors of w, with the wrapped coordinates taken times the constant of the field and not reduced.
pub fn times_f(w: F) -> TimesF {
    const TOP: usize = fq::DEGREE - 1;
    from_fn(|x| if x < TOP { fq::NONRESIDUE as u64 * w.0[x + 1] as u64 } else { w.0[x - TOP] as u64 })
}
impl<W: Words> F8<W> {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> Self {
        Self([W::splat(0); fq::DEGREE])
    }
    /// Lane k takes f(k).
    pub fn new(f: impl Fn(usize) -> F) -> Self {
        let v: [F; 8] = from_fn(f);
        Self(from_fn(|t| W::load(&v.map(|x| x.0[t] as u64))))
    }
    /// The sum of the values as integers.
    #[inline(always)]
    pub fn plus(self, o: Self) -> Self {
        Self(from_fn(|t| self.0[t].add(o.0[t])))
    }
    /// self + a b, not reduced, for values below 3 q. One product adds less than 2^54 to a coordinate: DEGREE terms
    /// below 18 q^2 with X^9 - 2, and below 9 q^2 with a larger constant, whose multiples are first reduced.
    #[inline(always)]
    pub fn add_product(mut self, a: &Self, b: &Self) -> Self {
        const TERM: u128 = if fq::NONRESIDUE == 2 { 18 } else { 9 };
        const { assert!(TERM * fq::DEGREE as u128 * (Q as u128 * Q as u128) < 1 << 54) }
        // With X^DEGREE = 2 a wrapped factor is below 6 q. A larger constant would break the bound, so its multiples
        // are first brought below 3 q.
        let wrapped = if fq::NONRESIDUE == 2 {
            b.plus(*b)
        } else {
            let c = W::splat(fq::NONRESIDUE.into());
            Self(b.0.map(|x| loose_q(W::splat(0).mac(x, c))))
        };
        for (k, a) in a.0.iter().enumerate() {
            for (t, sum) in self.0.iter_mut().enumerate() {
                *sum = sum.mac(*a, if t >= k { b.0[t - k] } else { wrapped.0[t + fq::DEGREE - k] })
            }
        }
        self
    }
    /// self + a w, not reduced, for a below 3 q. It adds less than (3 (DEGREE - 1) NONRESIDUE + 3) q^2 to a
    /// coordinate, which is below 2^51.7 with X^9 - 2 and below 2^52.8 with X^6 - 7.
    #[inline(always)]
    pub fn add_scaled(mut self, a: &Self, w: &TimesF) -> Self {
        const MOST: u128 =
            (3 * (fq::DEGREE as u128 - 1) * fq::NONRESIDUE as u128 + 3) * (Q as u128 * Q as u128);
        const { assert!(MOST < 1 << 53) }
        for (k, a) in a.0.iter().enumerate() {
            for (t, sum) in self.0.iter_mut().enumerate() {
                *sum = sum.mac(*a, W::splat(w[t + fq::DEGREE - 1 - k]))
            }
        }
        self
    }
    /// The product of values below 3 q, below 3 q.
    #[inline]
    pub fn mul(&self, b: &Self) -> Self {
        Self(Self::zero().add_product(self, b).0.map(loose_q))
    }
    /// Any sums, brought below 3 q.
    #[inline(always)]
    pub fn loose(self) -> Self {
        Self(self.0.map(loose_q_wide))
    }
    /// Values below 3 q, reduced.
    #[inline(always)]
    pub fn reduced(self) -> Self {
        Self(self.0.map(|a| less(less(a, Q), Q)))
    }
    /// self w, reduced, for values below 3 q. The sum stays below 2^54, which loose_q takes.
    #[inline]
    pub fn scaled(&self, w: &TimesF) -> Self {
        Self(Self::zero().add_scaled(self, w).0.map(loose_q)).reduced()
    }
    /// The elements of reduced values.
    pub fn elements(&self) -> [F; 8] {
        let w = self.0.map(W::words);
        from_fn(|k| F(from_fn(|t| w[t][k] as u32)))
    }
    /// The sum of the eight lanes of any sums.
    pub fn total(self) -> F {
        F(self.loose().0.map(|a| (a.words().iter().sum::<u64>() % Q) as u32))
    }
    /// The first 8 n entries of the table of eq(p, x), reduced, with entry x in lane x mod 8 of value x / 8.
    /// The point p has at least three coordinates.
    pub fn eq_table(p: &[F], n: usize) -> Vec<Self> {
        let low = fq::eq_table(&p[..3]);
        let mut t = Vec::with_capacity(n);
        t.push(Self::new(|k| low[k]));
        for v in &p[3..] {
            let (v, half) = (times_f(*v), t.len());
            for i in 0..half {
                // The entry splits into its part at bit 1, times v, and its part at bit 0, times 1 - v.
                let high = t[i].scaled(&v);
                t[i] = Self(from_fn(|c| less(t[i].0[c].add(W::splat(Q)).sub(high.0[c]), Q)));
                if half + i < n {
                    t.push(high)
                }
            }
        }
        t
    }
}

/// Eight elements of F'.
#[derive(Clone, Copy)]
pub struct Fp8<W>(
    /// Coordinate t of the eight elements, one lane each.
    pub [W; fp::DEGREE],
);
/// Sums of products over F', in long lanes.
#[derive(Clone, Copy)]
pub struct SumFp8<W: Words>([W::Long; fp::DEGREE]);
/// The factors by which the coordinates of a multiply w: coordinate t of X^k w is entry t + DEGREE - 1 - k.
pub type TimesFp = [u64; 2 * fp::DEGREE - 1];
/// Lists the factors of w, with the wrapped coordinates taken times the constant of the field, reduced.
pub fn times_fp(w: Fp) -> TimesFp {
    const TOP: usize = fp::DEGREE - 1;
    from_fn(|x| if x < TOP { fp::mulp(fp::NONRESIDUE, w.0[x + 1]) } else { w.0[x - TOP] })
}
/// 2^52 mod p. The bounds below rest on its size.
const TOP: u64 = fp::GAP << (52 - fp::BITS);
const _: () = assert!(fp::BITS == 41 && 9 * (TOP as u128) * (TOP as u128) < 1 << 66);
/// Replaces 2^41 by GAP: a value below 2^64 falls below 2^44, and one below 2^44 falls below 2 p.
#[inline(always)]
fn fold_p<W: Words>(a: W) -> W {
    a.and(W::splat((1 << fp::BITS) - 1)).mac(a.shr(fp::BITS as usize), W::splat(fp::GAP))
}
/// A value below 2^44 that is congruent to low + 2^52 high, under the bounds of SumFp8::loose.
#[inline(always)]
fn join_p<W: Words>([low, high]: [W; 2]) -> W {
    // The product of high and TOP splits at bit 52, and its upper part is taken times TOP again.
    let top = W::splat(TOP);
    fold_p(low.mac_low(high, top).mac(W::splat(0).mac_high(high, top), top))
}
impl<W: Words> SumFp8<W> {
    /// Eight zero sums.
    #[inline(always)]
    pub fn zero() -> Self {
        Fp8::zero().sum()
    }
    /// self + X^k a w for values a of F' below 2^44. It adds less than 2^85 to a coordinate, or 2^82 if a is
    /// below 2^41.
    #[inline(always)]
    pub fn add_term(&mut self, k: usize, a: W, w: &TimesFp) {
        for (t, sum) in self.0.iter_mut().enumerate() {
            W::long_mac(sum, a, w[t + fp::DEGREE - 1 - k])
        }
    }
    /// self + a w, as DEGREE terms of add_term.
    #[inline(always)]
    pub fn add_scaled(mut self, a: &Fp8<W>, w: &TimesFp) -> Self {
        for (k, a) in a.0.iter().enumerate() {
            self.add_term(k, *a, w)
        }
        self
    }
    /// Congruent values below 2^44, for sums of fewer than 4,094 terms that stay below 2^93 + 2^90.
    #[inline(always)]
    pub fn loose(self) -> Fp8<W> {
        Fp8(from_fn(|t| join_p(W::long_parts(self.0[t]))))
    }
}
impl<W: Words> Fp8<W> {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> Self {
        Self([W::splat(0); fp::DEGREE])
    }
    /// Lane k takes f(k).
    pub fn new(f: impl Fn(usize) -> Fp) -> Self {
        let v: [Fp; 8] = from_fn(f);
        Self(from_fn(|t| W::load(&v.map(|x| x.0[t]))))
    }
    /// The values as a sum, to which products can be added.
    #[inline(always)]
    pub fn sum(self) -> SumFp8<W> {
        SumFp8(from_fn(|t| W::long(self.0[t])))
    }
    /// Values below 2^44, reduced.
    #[inline(always)]
    pub fn reduced(self) -> Self {
        Self(self.0.map(|a| less(fold_p(a), fp::P)))
    }
    /// self w, reduced, for values below 2^44.
    #[inline]
    pub fn scaled(&self, w: &TimesFp) -> Self {
        SumFp8::zero().add_scaled(self, w).loose().reduced()
    }
    /// The sum of the values as integers.
    #[inline(always)]
    pub fn plus(self, o: Self) -> Self {
        Self(from_fn(|t| self.0[t].add(o.0[t])))
    }
    /// The product of values below 2^44, below 2^44. A coordinate sums DEGREE products below NONRESIDUE 2^88,
    /// which is 2^91.4 at most for the two fields.
    #[inline]
    pub fn mul(&self, b: &Self) -> Self {
        const { assert!(fp::NONRESIDUE * (fp::DEGREE as u64 - 1) + 1 < 32) }
        // The wrapped factor is NONRESIDUE b, formed by additions and not reduced.
        let mut wrapped = *b;
        for _ in 1..fp::NONRESIDUE {
            wrapped = wrapped.plus(*b)
        }
        Self(from_fn(|t| {
            let mut sum = [W::splat(0); 2];
            for (k, a) in self.0.iter().enumerate() {
                let b = if t >= k { b.0[t - k] } else { wrapped.0[t + fp::DEGREE - k] };
                sum = [sum[0].mac_low(*a, b), sum[1].mac_high(*a, b)]
            }
            join_p(sum)
        }))
    }
    /// The sum of the eight lanes, for values below 2^61.
    pub fn total(self) -> Fp {
        Fp(self.0.map(|a| a.words().iter().sum::<u64>() % fp::P))
    }
    /// The elements of reduced values.
    pub fn elements(&self) -> [Fp; 8] {
        let w = self.0.map(W::words);
        from_fn(|k| Fp(from_fn(|t| w[t][k])))
    }
    /// The first 8 n entries of the table of eq(p, x), reduced, with entry x in lane x mod 8 of value x / 8.
    /// The point p has at least three coordinates.
    pub fn eq_table(p: &[Fp], n: usize) -> Vec<Self> {
        let low = fp::eq_table(&p[..3]);
        let mut t = Vec::with_capacity(n);
        t.push(Self::new(|k| low[k]));
        for v in &p[3..] {
            let (v, half) = (times_fp(*v), t.len());
            for i in 0..half {
                // The entry splits into its part at bit 1, times v, and its part at bit 0, times 1 - v.
                let high = t[i].scaled(&v);
                t[i] = Self(from_fn(|c| less(t[i].0[c].add(W::splat(fp::P)).sub(high.0[c]), fp::P)));
                if half + i < n {
                    t.push(high)
                }
            }
        }
        t
    }
}
