//! Gaussian rounding to a grid. One string of twelve bytes picks one of the points around a secret centre, each with
//! the chance that its weight names, or fails with the chance that is left.
use crate::fixed::ONE;
use crate::fixed::choose;
use crate::fixed::exp_both;
use crate::fixed::exp_down;
use crate::fixed::mask;
use crate::fixed::mul;
use crate::params::Row;

/// The public values of a grid.
pub(crate) struct Grid {
    /// N, D, e and h.
    points: u64,
    step: u64,
    unit: u64,
    side: u64,
    kap: u128,
    shift: u32,
    /// 2^70 / D, rounded up, which divides a centre below 2^41 by D exactly.
    inverse: u128,
    gam: u128,
    lam: u128,
    gam_lam: u128,
    c0: u128,
}

/// 2^141 / d, rounded down, for d above 2^13 and below 2^32.
fn power_over(d: u64) -> u128 {
    let (d, top) = (u128::from(d), 1u128 << 77);
    ((top / d) << 64) + ((top % d) << 64) / d
}
/// 1 if a < b, for values below 2^63.
#[inline(always)]
fn below(a: u64, b: u64) -> u64 {
    a.wrapping_sub(b) >> 63
}
/// 1 if a = b, for values below 2^63.
#[inline(always)]
fn equal(a: u64, b: u64) -> u64 {
    (a ^ b).wrapping_sub(1) >> 63
}
/// a if the bit is 1, and b if it is 0.
#[inline(always)]
fn pick(bit: u64, a: u64, b: u64) -> u64 {
    choose(mask(bit), u128::from(a), u128::from(b)) as u64
}
/// The size of x, and 1 if x is negative.
#[inline(always)]
fn size(x: i64) -> (u64, u64) {
    let sign = x >> 63;
    ((x ^ sign).wrapping_sub(sign) as u64, (sign & 1) as u64)
}

/// The multipliers at the long gap: Tm, g1 and g2.
struct Gap {
    down: u128,
    into: u128,
    past: u128,
}
/// The sum of the weights so far, and the number of sums that do not pass the coin.
struct Count {
    sum: u128,
    passed: u64,
}

impl Grid {
    fn new(points: u64, step: u64, unit: u64, side: usize, c: u64, kap: u128, shift: u32) -> Self {
        let inverse = (1u128 << 70) / u128::from(step) + 1;
        let side = side as u64;
        let mut g = Self { points, step, unit, side, kap, shift, inverse, gam: 0, lam: 0, gam_lam: 0, c0: 0 };
        g.gam = exp_down(g.scale(step * step) >> 4, 5, 7);
        g.lam = exp_down(g.scale(2 * unit * step), 0, 7);
        g.gam_lam = mul(g.gam, g.lam);
        g.c0 = mul(u128::from(c) << 63, exp_down(g.scale(step * step) >> 6, 4, 7));
        g
    }
    /// The coarse grid of a row.
    pub(crate) fn coarse(row: &Row) -> Self {
        let (points, step) = (16 * u64::from(row.l), u64::from(row.coarse_step()));
        Self::new(points, step, 1, row.ha, row.ca, u128::from(row.ba) << 113, 27)
    }
    /// The fine grid of a row, in units of 1 / bB.
    pub(crate) fn fine(row: &Row) -> Self {
        let (points, step) = (16 * u64::from(row.l * row.ratio), row.bb * u64::from(row.fine_step()));
        Self::new(points, step, row.bb, row.hb, row.cb, power_over(row.bb - row.ba), 55)
    }
    /// x KAP >> sh, where the result lies below 2^128.
    #[inline(always)]
    fn scale(&self, x: u64) -> u128 {
        let high = u128::from(x).wrapping_mul(self.kap >> 64);
        let low = u128::from(x).wrapping_mul(self.kap & 0xffff_ffff_ffff_ffff);
        (high << (64 - self.shift)).wrapping_add(low >> self.shift)
    }
    /// Signed: exp(y) and exp(-y) for y = 2^(s - r) kappa x.
    #[inline(always)]
    fn signed(&self, x: i64, r: u32, s: u32, n: usize) -> (u128, u128) {
        let (x, negative) = size(x);
        let (up, down) = exp_both(self.scale(x) >> r, s, n);
        let swap = mask(negative) & (up ^ down);
        (up ^ swap, down ^ swap)
    }
    /// Side, with the comparison of line 6: adds the weights of h points, of which point cx lies beyond the long gap.
    #[inline(always)]
    fn side(&self, w: u128, a: u128, cx: u64, gap: &Gap, coin: u128, count: &mut Count) {
        let (first, second) = (mask(equal(cx, 0)), mask(equal(cx, 1)));
        let mut w = mul(w, choose(first, gap.down, ONE));
        let mut a = mul(a, choose(first, self.lam, choose(second, gap.down, ONE)));
        for i in 0..self.side {
            count.sum = count.sum.wrapping_add(w >> 31);
            count.passed = count.passed.wrapping_add((coin.wrapping_sub(count.sum) >> 127) as u64 ^ 1);
            w = mul(w, a);
            let next = choose(mask(equal(cx, i + 1)), gap.past, self.gam);
            a = mul(a, choose(mask(equal(cx, i + 2)), gap.into, next));
        }
    }
    /// Round: the number of a point near the centre, and 1 if the draw fails. The centre lies below N D + e, and the
    /// coin below 2^96.
    #[inline(always)]
    pub(crate) fn round(&self, centre: u64, coin: u128) -> (i32, u64) {
        let (d, h) = (self.step, self.side);
        let whole = (u128::from(centre).wrapping_mul(self.inverse) >> 70) as u64;
        let k0 = whole.wrapping_sub(equal(whole, self.points));
        let s = centre.wrapping_sub(k0.wrapping_mul(d));
        let t = (s << 1).wrapping_sub(d) as i64;
        let (p, m) = self.signed(t.wrapping_mul(d as i64), 5, 4, 5);
        let w = mul(self.c0, exp_down(self.scale(t.wrapping_mul(t) as u64) >> 6, 4, 4));
        let (above, under) = ((self.points - 1).wrapping_sub(k0), k0.wrapping_add(1));
        let up = below(above, h);
        let (cu, cd) = (pick(up, above, h), pick(below(under, h), under, h));
        let y =
            pick(up, d.wrapping_sub(s).wrapping_add(cu.wrapping_mul(d)), s.wrapping_add(cd.wrapping_mul(d)));
        let z = y.wrapping_mul(2).wrapping_add(self.unit).wrapping_mul(self.unit) as i64;
        let (tp, tm) = self.signed(z, 0, 0, 3);
        let gap = Gap { down: tm, into: mul(self.gam, tm), past: mul(self.gam_lam, tp) };
        let mut count = Count { sum: 0, passed: 0 };
        self.side(mul(w, m), mul(mul(self.gam, m), m), cd, &gap, coin, &mut count);
        self.side(mul(w, p), mul(mul(self.gam, p), p), cu, &gap, coin, &mut count);
        let x = count.passed;
        let k = pick(below(x, h), k0.wrapping_sub(x), k0.wrapping_add(1).wrapping_add(x).wrapping_sub(h));
        (k as i32, equal(x, 2 * h))
    }
}

/// The point k step + k // points on the integers, for k from -points on and below 2 points.
#[inline(always)]
pub(crate) fn point(k: i32, step: u32, points: u32) -> i32 {
    let over = (points as i32 - 1).wrapping_sub(k) >> 31;
    k.wrapping_mul(step as i32).wrapping_add(k >> 31).wrapping_sub(over)
}

#[cfg(feature = "trial-rows")]
pub mod units;
