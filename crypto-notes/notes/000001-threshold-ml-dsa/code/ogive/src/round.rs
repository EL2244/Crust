//! Gaussian rounding to the grid of images. One string of fourteen bytes picks one of the points around a secret
//! centre, each with the chance that its weight names, or fails with the chance that is left.
use crate::fixed::ONE;
use crate::fixed::choose;
use crate::fixed::exp_both;
use crate::fixed::exp_down;
use crate::fixed::mask;
use crate::fixed::mul;
use crate::params::CELL;
use crate::params::Row;

/// V and c of the rows on a grid, where c / 2^64 is the weight of a point at the centre.
const HEIGHT: [[u64; 2]; 4] = [
    [133_300_000, 10_431_884_462_742_158_593],
    [126_800_000, 10_695_208_508_771_563_893],
    [222_800_000, 11_728_001_769_879_543_431],
    [210_000_000, 11_079_237_579_241_571_114],
];

/// The public values of a grid.
pub(crate) struct Grid {
    /// N = 16 L, the step D, and the number h of points on each side.
    points: u64,
    step: u64,
    side: u64,
    kap: u128,
    /// 2^70 / D, rounded up, which divides a centre by D exactly.
    inverse: u128,
    gam: u128,
    lam: u128,
    gam_lam: u128,
    c0: u128,
}

/// 2^155 / d, rounded down, for d above 2^27 and below 2^32.
fn power_over(d: u64) -> u128 {
    let (d, top) = (u128::from(d), 1u128 << 91);
    ((top / d) << 64) + ((top % d) << 64) / d
}
/// The constant c for a variance, or 0, under which each draw fails.
fn height(v: u64) -> u64 {
    let mut c = 0;
    for a in 0..HEIGHT.len() {
        if HEIGHT[a][0] == v {
            c = HEIGHT[a][1];
        }
    }
    c
}
/// The least h at which h steps reach twelve deviations.
fn reach(step: u64, v: u64) -> u64 {
    let mut h = 1;
    while h * h * step * step < 144 * v {
        h += 1;
    }
    h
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
    /// The grid of a row with L above 0.
    pub(crate) fn new(row: &Row) -> Self {
        let (points, step) = (16 * u64::from(row.grid), u64::from(CELL / row.grid));
        let (side, kap, inverse) =
            (reach(step, row.v), power_over(2 * row.v), (1u128 << 70) / u128::from(step) + 1);
        let mut g = Self { points, step, side, kap, inverse, gam: 0, lam: 0, gam_lam: 0, c0: 0 };
        g.gam = exp_down(g.scale(step * step) >> 4, 5, 7);
        g.lam = exp_down(g.scale(2 * step), 0, 7);
        g.gam_lam = mul(g.gam, g.lam);
        g.c0 = mul(u128::from(height(row.v)) << 63, exp_down(g.scale(step * step) >> 6, 4, 7));
        g
    }
    /// x KAP >> 28, where the result lies below 2^128.
    #[inline(always)]
    fn scale(&self, x: u64) -> u128 {
        let high = u128::from(x).wrapping_mul(self.kap >> 64);
        let low = u128::from(x).wrapping_mul(self.kap & 0xffff_ffff_ffff_ffff);
        (high << 36).wrapping_add(low >> 28)
    }
    /// Signed: exp(y) and exp(-y) for y = x / (4 V).
    #[inline(always)]
    fn signed(&self, x: i64) -> (u128, u128) {
        let (x, negative) = size(x);
        let (up, down) = exp_both(self.scale(x) >> 5, 4, 5);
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
            count.sum = count.sum.wrapping_add(w >> 15);
            count.passed = count.passed.wrapping_add((coin.wrapping_sub(count.sum) >> 127) as u64 ^ 1);
            w = mul(w, a);
            let next = choose(mask(equal(cx, i + 1)), gap.past, self.gam);
            a = mul(a, choose(mask(equal(cx, i + 2)), gap.into, next));
        }
    }
    /// Round: the number of a point near the centre, which is not reduced, and 1 if the draw fails. The centre lies
    /// below q, and the coin below 2^112.
    #[inline(always)]
    pub(crate) fn round(&self, centre: u64, coin: u128) -> (i32, u64) {
        let (d, h) = (self.step, self.side);
        let whole = (u128::from(centre).wrapping_mul(self.inverse) >> 70) as u64;
        let k0 = whole.wrapping_sub(equal(whole, self.points));
        let s = centre.wrapping_sub(k0.wrapping_mul(d));
        let t = (s << 1).wrapping_sub(d) as i64;
        let (p, m) = self.signed(t.wrapping_mul(d as i64));
        let w = mul(self.c0, exp_down(self.scale(t.wrapping_mul(t) as u64) >> 6, 4, 4));
        let (above, under) = ((self.points - 1).wrapping_sub(k0), k0.wrapping_add(1));
        let up = below(above, h);
        let (cu, cd) = (pick(up, above, h), pick(below(under, h), under, h));
        let y =
            pick(up, d.wrapping_sub(s).wrapping_add(cu.wrapping_mul(d)), s.wrapping_add(cd.wrapping_mul(d)));
        let (tp, tm) = exp_both(self.scale(y.wrapping_mul(2).wrapping_add(1)), 0, 3);
        let gap = Gap { down: tm, into: mul(self.gam, tm), past: mul(self.gam_lam, tp) };
        let mut count = Count { sum: 0, passed: 0 };
        self.side(mul(w, m), mul(mul(self.gam, m), m), cd, &gap, coin, &mut count);
        self.side(mul(w, p), mul(mul(self.gam, p), p), cu, &gap, coin, &mut count);
        let x = count.passed;
        let k = pick(below(x, h), k0.wrapping_sub(x), k0.wrapping_add(1).wrapping_add(x).wrapping_sub(h));
        (k as i32, equal(x, 2 * h))
    }
    /// The point k D + k // N on the integers, and k mod N, for k from -N on and below 2 N.
    #[inline(always)]
    pub(crate) fn point(&self, k: i32) -> (i32, u32) {
        let n = self.points as i32;
        let (under, over) = (k >> 31, (n - 1).wrapping_sub(k) >> 31);
        let at = k.wrapping_mul(self.step as i32).wrapping_add(under).wrapping_sub(over);
        (at, k.wrapping_add(under & n).wrapping_sub(over & n) as u32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use harness::vectors::Vectors;

    /// The least coin from which a test holds, or 2^112.
    fn least(holds: impl Fn(u128) -> bool) -> u128 {
        let (mut lo, mut hi) = (0, 1u128 << 112);
        while lo < hi {
            let mid = (lo + hi) / 2;
            if holds(mid) { hi = mid } else { lo = mid + 1 }
        }
        lo
    }
    /// The sums of the first 1 to 2 h weights at a centre.
    fn sums(g: &Grid, centre: u64) -> Vec<u128> {
        let (k0, h) = ((centre / g.step).min(g.points - 1) as i32, g.side as i32);
        let passed = |coin| match g.round(centre, coin) {
            (_, 1) => 2 * h,
            (k, _) if k <= k0 => k0 - k,
            (k, _) => k - k0 - 1 + h,
        };
        (0..2 * h).map(|i| least(|coin| passed(coin) > i)).collect()
    }
    fn centres(d: u64) -> [u64; 10] {
        let q = u64::from(mldsa::Q);
        [0, 1, d - 1, 2 * d + d / 3, q / 3 + 17, q / 2, q - 3 * d, q - d - 1, q - 2, q - 1]
    }

    #[test]
    fn round_meets_its_vectors() {
        let head = "The sums of the weights of Round at ten centres, in 14 bytes each, as SHAKE256 digests.";
        let mut v = Vectors::open(format!("{}/vectors/round.txt", env!("CARGO_MANIFEST_DIR")), head);
        for number in [7, 10, 15, 16] {
            let g = Grid::new(&Row::find(number).unwrap());
            for centre in centres(g.step) {
                let all: Vec<u8> =
                    sums(&g, centre).iter().flat_map(|x| x.to_le_bytes()[..14].to_vec()).collect();
                v.digest(&format!("row {number} centre {centre}"), &all);
            }
        }
        v.finish();
    }

    #[test]
    fn weights_follow_the_density_and_leave_room_to_fail() {
        for number in (7..13).chain(15..17) {
            let row = Row::find(number).unwrap();
            let g = Grid::new(&row);
            assert!(height(row.v) != 0 && 2 * g.side < g.points);
            for centre in centres(g.step) {
                let (s, k0, h) =
                    (sums(&g, centre), (centre / g.step).min(g.points - 1) as i32, g.side as i32);
                assert!(s[s.len() - 1] < (1 << 112) - (1 << 91));
                for i in 0..2 * h {
                    let k = if i < h { k0 - i } else { k0 + 1 + i - h };
                    let x = f64::from(g.point(k).0 - centre as i32);
                    let exact = height(row.v) as f64 * 2f64.powi(48) * (-x * x / (2.0 * row.v as f64)).exp();
                    let got = (s[i as usize] - if i == 0 { 0 } else { s[i as usize - 1] }) as f64;
                    assert!((got - exact).abs() <= exact * 1e-12 + 1.0, "{number} {centre} {i}");
                }
            }
        }
    }

    #[test]
    fn points_wrap_around_q() {
        let g = Grid::new(&Row::find(15).unwrap());
        let (n, d, q) = (g.points as i32, g.step as i32, mldsa::Q as i32);
        for k in -n..2 * n {
            let (at, index) = g.point(k);
            assert!(index as i32 == k.rem_euclid(n) && at.rem_euclid(q) == index as i32 * d);
        }
    }
}
