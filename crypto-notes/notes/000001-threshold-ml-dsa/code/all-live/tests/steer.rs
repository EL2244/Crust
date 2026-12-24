//! The filter on challenges against a schoolbook autocorrelation.
use all_live::parts::admissible;
use harness::seed::fixed;
use mldsa::{Poly, Q, Set};

/// The sum of the squares of coefficients 1 to 127 of c conj(c), by the definition: coefficient m is the sum of
/// c_(j+m) c_j over j, with the sign that X^256 = -1 gives when j + m passes 255.
fn schoolbook(c: &Poly) -> i64 {
    let v: Vec<i64> = c.iter().map(|&x| if x > Q / 2 { x as i64 - Q as i64 } else { x as i64 }).collect();
    let mut s = 0;
    for m in 1..128 {
        let mut a = 0;
        for j in 0..256 {
            a += if j + m < 256 { v[j + m] * v[j] } else { -v[j + m - 256] * v[j] };
        }
        s += a * a;
    }
    s
}

#[test]
fn the_filter_is_the_sum_of_squares_of_the_autocorrelation() {
    let (mut near_below, mut near_above) = (0, 0);
    for k in 0..3000 {
        let c = mldsa::sample::challenge(Set::MlDsa65, &fixed::<48>("filter", k));
        let s = schoolbook(&c);
        assert_eq!(admissible(&c), s <= 1250, "{k}: {s}");
        near_below += usize::from((1150..=1250).contains(&s));
        near_above += usize::from((1251..=1350).contains(&s));
    }
    // The control: challenges lie close to the bound on both sides.
    assert!(near_below > 20 && near_above > 20, "{near_below} {near_above}");
}
