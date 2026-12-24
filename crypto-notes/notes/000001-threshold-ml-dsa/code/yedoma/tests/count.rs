//! The public tests after the message, on all values or on all edges, against FIPS 204.
use mldsa::Set::MlDsa65;
use mldsa::round::{decompose, make_hint};
use mldsa::{Q, ring};
use yedoma::count::{Count, band, count, hints, table};
use yedoma::profile::{BETA, G, GAMMA1};

const P: i32 = 1021;
const B: i32 = BETA as i32;

/// The verdict that the table of the reply v gives on the number n.
fn marks(v: u32) -> Vec<bool> {
    let t = table(v);
    assert!(t.rows.len() <= 3 && t.rows.iter().all(|&(h, _)| t.full >> h & 1 == 0));
    let row = |h| t.rows.iter().find(|r| r.0 == h).map_or(0, |r| r.1);
    (0..34 * 32).map(|n| t.full >> (n / 32) & 1 == 1 || row(n / 32) >> (n % 32) & 1 == 1).collect()
}

/// For each mask zeta and both names of n, the mark is the test on integers.
#[test]
fn a_mark_is_the_test_on_the_distance() {
    let all: Vec<_> = (0..P as u32).map(marks).collect();
    for (a, e) in (-512..=512).flat_map(|a| (-B..=B).map(move |e| (a, e))) {
        for zeta in [0, 1, 507, (a * 7 + e).rem_euclid(P), P - 1] {
            let (n, v) = ((a - zeta).rem_euclid(P) as usize, (zeta + e).rem_euclid(P) as usize);
            assert_eq!(all[v][n], (a + e).abs() <= B);
            assert!(n + P as usize >= 1088 || all[v][n + P as usize] == all[v][n]);
        }
    }
}

/// Under any lie d the refused values of a zone number 393 for each shift. The control takes all near values.
#[test]
fn a_lie_does_not_read_the_shift() {
    let fail = marks(0);
    let refused = |zone: &std::ops::RangeInclusive<i32>, shift: i32| {
        zone.clone().filter(|a| fail[(a + shift).rem_euclid(P) as usize]).count()
    };
    let even = |zone| (0..P).all(|d| [-B, -40, 0, 40, B].iter().all(|e| refused(&zone, e + d) == 393));
    assert!(even(-509..=511) && even(-508..=512));
    assert!(!even(-512..=511) && !even(-392..=392));
}

/// kappa for a coefficient of w, with -1 at the lone point, and the high bits that the parties hold.
fn low_part(w: u32) -> (i32, u32) {
    let x = ring::sub((Q - 1) / 2, ring::mul(16, w));
    if x == Q - 1 { (-1, 15) } else { (x as i32 / 16, x % 16) }
}

/// Both norm tests of FIPS 204 fail exactly if |a + e| is at most beta, or at the lone point.
#[test]
fn the_norm_tests_read_the_distance() {
    let (g, mut lone) = (G as i32, 0);
    for w in (0..16).flat_map(|cell| (-600..600).map(move |d| ring::from_signed(cell * g + g / 2 + d))) {
        let (kappa, w1) = low_part(w);
        let a = if kappa < g / 2 { kappa } else { kappa - g };
        lone += (kappa == -1) as usize;
        assert!(kappa == -1 || decompose(MlDsa65, w) == (w1, g / 2 - kappa));
        for e in -B..=B {
            let refused = decompose(MlDsa65, ring::sub(w, ring::from_signed(e))).1.abs() >= g / 2 - B;
            assert_eq!(refused, kappa == -1 || (a + e).abs() <= B);
        }
    }
    assert_eq!(lone, 1);
    let top = GAMMA1 as i32;
    for y in (1 - top..600 - top).chain(top - 600..=top) {
        let a = if y < 0 { y + top } else { y - top };
        assert!((-B..=B).all(|e| ((y + e).abs() >= top - B) == ((a + e).abs() <= B)));
    }
}

/// Whether one place passes the count at a bound of no hint, with Band if it is in doubt.
fn passes(u: u32, m: u32, e: i32, w1: u32, range: u32) -> bool {
    let view = (&[u + m][..], &[e][..], &[w1][..]);
    match count(view.0, view.1, view.2, range, 0) {
        Count::Closed => false,
        Count::Decided => true,
        Count::Band(sure, doubt) => band(view, (sure, &doubt), &[m], range, 0),
    }
}

#[test]
fn the_count_is_that_of_make_hint() {
    let (g, mut seen) = (G as i32, [0; 2]);
    for range in [2 * 1023, 9 * 1023] {
        for e in [-200704, -16500, -199, -198, -197, -196, -1, 0, 1, 197, 198, 199, 16500, 200704] {
            let cut = if e > 0 { e } else { g + e };
            for (u, w1) in (cut - range - 3..cut + range + 3).flat_map(|u| [0, 1, 15].map(|w1| (u, w1))) {
                let u = u.clamp(B + 1, g - B - 1);
                let r = ring::from_signed(w1 * g + g / 2 - u);
                let hint = make_hint(MlDsa65, ring::from_signed(e), r);
                assert_eq!(hints(u as u32, e, w1 as u32), hint);
                seen[(hint != hints(u as u32, e, 1)) as usize] += 1;
                for m in [0, 1, range / 2, range] {
                    assert_eq!(passes(u as u32, m as u32, e, w1 as u32, range as u32), !hint);
                }
            }
        }
    }
    assert!(seen[1] > 0, "cell 0 has one value more");
}

#[test]
fn replies_out_of_range_close() {
    let (range, top) = (2 * 1023, G - BETA - 1);
    let one = |v| count(&[v], &[0], &[3], range, 55);
    assert!(one(BETA + 1) == Count::Decided && one(top + range) == Count::Decided);
    assert!(
        one(BETA) == Count::Closed && one(top + range + 1) == Count::Closed && one(Q - 1) == Count::Closed
    );
    let view = (&[3000][..], &[2000][..], &[3][..]);
    assert_eq!(count(view.0, view.1, view.2, range, 0), Count::Band(0, vec![0]));
    assert!(band(view, (0, &[0]), &[1000], range, 0) && !band(view, (0, &[0]), &[1001], range, 0));
    assert!(band(view, (0, &[0]), &[range], range, 1) && !band(view, (0, &[0]), &[range + 1], range, 1));
    let (v, e, w1) = (vec![300; 56], vec![5000; 56], vec![3; 56]);
    assert!(
        count(&v, &e, &w1, range, 55) == Count::Closed && count(&v, &e, &w1, range, 56) == Count::Decided
    );
}

/// Each mask of Band is tested, also at the places before the last.
#[test]
fn a_mask_out_of_range_closes_at_each_place() {
    let range = 2 * 1023;
    for at in 0..3 {
        for (v, most) in [(3000, range), (300, 300)] {
            let (view, mut m) = ((&[v; 3][..], &[2000; 3][..], &[3; 3][..]), [100; 3]);
            m[at] = most;
            assert!(band(view, (0, &[0, 1, 2]), &m, range, 3));
            m[at] = most + 1;
            assert!(!band(view, (0, &[0, 1, 2]), &m, range, 3));
        }
    }
}
