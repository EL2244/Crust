//! The key check of three signers, which bounds the shift of a share under each challenge that the filter admits.
use crate::params::Row;
use crate::wipe::Wiped;
use mldsa::SignedPoly;
use rime::parts::Vector;

/// V0, the part of V that the check holds in reserve, and the bound of the filter.
const RESERVE: u64 = 1183 * 1183;
const FILTER: i128 = 1250;

/// The product of x with the slice of 256 values from place at on. It stays inside 32 bits for values under 2^11.
fn lagged(x: &SignedPoly, turned: &[i32; 512], at: usize) -> i64 {
    let mut s = 0i32;
    for j in 0..256 {
        s = s.wrapping_add(x[j].wrapping_mul(turned[at + j]));
    }
    i64::from(s)
}
/// Adds weight times coefficients 0 to 127 of x conj(x) to a.
fn add_correlation(weight: i64, x: &SignedPoly, a: &mut [i64; 128]) {
    let mut turned = Wiped::new([0i32; 512]);
    for j in 0..256 {
        turned.0[j] = x[j].wrapping_neg();
        turned.0[256 + j] = x[j];
    }
    for d in 0..128 {
        a[d] = a[d].wrapping_add(weight.wrapping_mul(lagged(x, &turned.0, 256 - d)));
    }
}

/// The check on an integer share 3 x_G with values under 2^11 in size. Only the result may show. If room is not
/// negative, a_0 lies under 2^23 and bounds each a_d, so that both sides of the second test stay under 2^120.
#[inline(never)]
pub(crate) fn passes(row: &Row, x: &Vector) -> bool {
    let mut a = Wiped::new([0i64; 128]);
    for l in 0..x.one().len() {
        add_correlation(1, &x.one()[l], &mut a.0);
    }
    for l in 0..x.two().len() {
        add_correlation(32, &x.two()[l], &mut a.0);
    }
    let mut spread = 0i128;
    for d in 1..128 {
        spread = spread.wrapping_add(i128::from(a.0[d]).wrapping_mul(i128::from(a.0[d])));
    }
    let most = i128::from(288 * row.bnd * row.bnd * (row.v - RESERVE));
    let room = most.wrapping_sub(i128::from(a.0[0]).wrapping_mul(4_900_000_000));
    let left = room.wrapping_mul(room).wrapping_sub(spread.wrapping_mul(4 * FILTER * 10_000_000_000_000_000));
    ((room | left) >> 127) == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn share(part: usize, values: &[i32]) -> Vector {
        let mut x = Vector::zero(65);
        let (one, two) = x.parts();
        let p = if part == 0 { &mut one[0] } else { &mut two[0] };
        p[..values.len()].copy_from_slice(values);
        x
    }

    #[test]
    fn the_check_needs_room_for_the_mean_and_for_the_spread() {
        let row = Row::find(1).unwrap();
        let most = f64::from(288 * 781 * 781) * (129_600_000.0 - 1183.0 * 1183.0) / 1e8;
        // One value x has a_0 = x^2, or 32 x^2 in the second part, and no spread.
        let x = (most / 49.0).sqrt() as i32;
        assert!(passes(&row, &share(0, &[x])) && !passes(&row, &share(0, &[x + 1])));
        let x = (most / 49.0 / 32.0).sqrt() as i32;
        assert!(passes(&row, &share(1, &[-x])) && !passes(&row, &share(1, &[-x - 1])));
        // Two values x have a_0 = 2 x^2 and a_1 = x^2, so the bound is (98 + 2 sqrt(1250)) x^2.
        let x = (most / (98.0 + 2.0 * 1250f64.sqrt())).sqrt() as i32;
        assert!(passes(&row, &share(0, &[x, x])) && !passes(&row, &share(0, &[x + 1, x + 1])));
        assert!(passes(&row, &share(0, &[x, -x])) && !passes(&row, &share(0, &[x + 1, -x - 1])));
    }

    /// Values of size t at (polynomial, place, sign), with a_0 = mean t^2 and the sum of the a_d^2 = spread t^4, both
    /// worked out by hand. The check must turn where (49 mean + 2 sqrt(1250 spread)) t^2 passes its bound.
    fn turns(at: &[(usize, usize, i32)], mean: f64, spread: f64) {
        for (number, bnd, v) in [(3, 877.0, 129.6e6), (10, 558.0, 126.8e6)] {
            let most = 288.0 * bnd * bnd * (v - 1183.0 * 1183.0) / 1e8;
            let t = (most / (49.0 * mean + 2.0 * (1250.0 * spread).sqrt())).sqrt() as i32;
            let share = |t: i32| {
                let mut x = Vector::zero(65);
                let (one, two) = x.parts();
                let mut all: Vec<_> = one.iter_mut().chain(two).collect();
                at.iter().for_each(|&(l, i, sign)| all[l][i] = sign * t);
                x
            };
            let row = Row::find(number).unwrap();
            assert!(passes(&row, &share(t)) && !passes(&row, &share(t + 1)), "{at:?}");
        }
    }

    #[test]
    fn the_check_reads_each_polynomial_each_lag_and_the_sign_of_the_wrap() {
        for l in 0..11 {
            let w = if l < 5 { 1.0 } else { 32.0 };
            turns(&[(l, 255, 1)], w, 0.0);
            turns(&[(l, 0, 1), (l, 127, -1)], 2.0 * w, w * w);
        }
        for lag in 1..128 {
            turns(&[(4, 100, 1), (4, 100 + lag, 1)], 2.0, 1.0);
            turns(&[(10, 0, 1), (10, 256 - lag, 1)], 64.0, 1024.0);
        }
        // Places 128 apart give no spread. At 0, 1 and 255 the wrap cancels lag 1 or doubles it, and lag 2 stays.
        turns(&[(0, 0, 1), (0, 128, 1)], 2.0, 0.0);
        turns(&[(0, 0, 1), (0, 1, 1), (0, 255, 1)], 3.0, 1.0);
        turns(&[(0, 0, 1), (0, 1, 1), (0, 255, -1)], 3.0, 5.0);
        // Lags add over polynomials before they are squared.
        turns(&[(0, 0, 1), (0, 1, 1), (4, 7, 1), (4, 8, -1)], 4.0, 0.0);
        turns(&[(0, 0, 1), (0, 1, 1), (10, 7, 1), (10, 8, -1)], 66.0, 961.0);
    }

    #[test]
    fn the_longest_shares_fail_on_each_row() {
        for number in 1..13 {
            let mut x = Vector::zero(65);
            let (one, two) = x.parts();
            one.iter_mut().chain(two).for_each(|p| p.fill(2047));
            assert!(!passes(&Row::find(number).unwrap(), &x));
            assert!(passes(&Row::find(number).unwrap(), &Vector::zero(65)));
        }
    }

    #[test]
    fn the_bound_is_that_of_the_filter_of_steering() {
        let mut near = [0; 2];
        for m in 0..4000u32 {
            let c = mldsa::sample::sample_in_ball(&m.to_le_bytes(), 49);
            let mut a = [0; 128];
            let signed = mldsa::ring::centred(&c);
            add_correlation(1, &signed, &mut a);
            let sum: i128 = a[1..].iter().map(|&x| i128::from(x * x)).sum();
            assert_eq!(all_live::parts::admissible(&c), sum <= FILTER);
            near[usize::from(sum > FILTER)] += usize::from((sum - FILTER).abs() <= 2);
        }
        assert!(near[0] > 0 && near[1] > 0);
    }
}
