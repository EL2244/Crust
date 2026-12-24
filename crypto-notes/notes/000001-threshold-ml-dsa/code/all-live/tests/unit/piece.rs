//! The kinds of pieces, and the test that bounds their shifts.
use super::*;
use crate::accept::weighed;
use crate::steer::admissible;
use harness::seed::fixed;
use mldsa::Set;

fn limit(row: &Row) -> f64 {
    32.0 * (row.bound as f64 / 1e4).powi(2) * (row.variance - RESERVE) as f64
}

#[test]
fn most_draws_pass_and_their_shifts_keep_the_bound() {
    for (kind, t, n) in [(Pieces::Narrow, 7, 10), (Pieces::Narrow, 17, 25), (Pieces::Stock, 5, 9)] {
        let row = Row::find(kind, t, n).unwrap();
        let (mut passed, mut most) = (0, 0.0f64);
        for count in 0..500 {
            let x = draw(&row, &fixed("pieces", 0), 1 + count % n, count);
            if passes(&row, &x.0) {
                passed += 1;
                let c = mldsa::sample::challenge(Set::MlDsa65, &fixed::<48>("challenge", count.into()));
                let v = shift(&c, &x.0);
                if admissible(&c) {
                    most = most.max(weighed(&v.0, &v.0) as f64 / limit(&row));
                }
            }
        }
        assert!(passed >= 490 && most > 0.6 && most < 1.0, "{passed} {most}");
    }
}

/// A piece whose polynomials are all size times a challenge, so that this challenge shifts it far.
fn aligned(c: &Poly, size: i32) -> Wiped<Pair> {
    let mut x = zero();
    x.0.one.fill(ring::centred(c).map(|v| size * v));
    x.0.two.fill(ring::centred(c).map(|v| size * v));
    x
}

#[test]
fn long_aligned_and_wide_pieces_fail() {
    let row = Row::find(Pieces::Narrow, 5, 9).unwrap();
    let fresh = || draw(&row, &fixed("twin", 0), 1, 0);
    assert!(passes(&row, &fresh().0));
    // All coefficients of the second part set: twice the energy.
    let mut long = fresh();
    long.0.two.iter_mut().flatten().for_each(|x| *x = if *x == 0 { 1 } else { *x });
    assert!(!passes(&row, &long.0));
    // All coefficients at the ends of their ranges: the length alone passes the bound, by more than the spread.
    let (large, mut full) = (Row::find(Pieces::Narrow, 17, 25).unwrap(), fresh());
    let signs: [u8; 2816] = fixed("signs", 0);
    for (x, b) in full.0.one.iter_mut().flatten().zip(signs) {
        *x = if b & 1 == 1 { 4 } else { -4 };
    }
    for (x, b) in full.0.two.iter_mut().flatten().zip(signs) {
        *x = if b & 2 == 2 { 1 } else { -1 };
    }
    assert!(!passes(&large, &full.0) && passes(&large, &draw(&large, &fixed("twin", 0), 1, 0).0));
    // One coefficient out of range, in each part and on each side.
    for (part, value) in [(1, 5), (1, -5), (2, 2), (2, -2)] {
        let mut wide = fresh();
        *(if part == 1 { &mut wide.0.one[4][255] } else { &mut wide.0.two[0][0] }) = value;
        assert!(!passes(&row, &wide.0));
    }
    // A piece that is shorter than a fresh one, but whose shift under one admissible challenge passes the bound.
    let row = Row::find(Pieces::Stock, 5, 9).unwrap();
    let energy = |c: &Poly| weighed(&shift(c, &aligned(c, 4).0).0, &shift(c, &aligned(c, 4).0).0);
    let challenges = (0..20).map(|k| mldsa::sample::challenge(Set::MlDsa65, &fixed::<48>("aligned", k)));
    let c = challenges.filter(admissible).max_by_key(energy).unwrap();
    let (x, fresh) = (aligned(&c, 4), draw(&row, &fixed("twin", 0), 1, 0));
    assert!(weighed(&x.0, &x.0) < weighed(&fresh.0, &fresh.0) && passes(&row, &fresh.0));
    assert!(!passes(&row, &x.0) && energy(&c) as f64 > limit(&row));
    assert!(passes(&row, &aligned(&c, 3).0));
}

#[test]
fn the_first_part_alone_can_fail_a_piece() {
    let row = Row::find(Pieces::Narrow, 17, 25).unwrap();
    let mut x = zero();
    x.0.one.fill([4; 256]);
    assert!(!passes(&row, &x.0));
    x.0.one.fill([1; 256]);
    assert!(passes(&row, &x.0));
}

#[test]
fn any_hiding_set_holds_a_whole_stock_secret() {
    for (t, n) in [(3, 5), (4, 7), (5, 9), (7, 10)] {
        let row = Row::find(Pieces::Stock, t, n).unwrap();
        let covers = |set: u32| {
            (0..256 * (L + K)).all(|p| (1..=n).any(|i| set >> (i - 1) & 1 == 1 && draws(&row, i, p)))
        };
        let sets = |size: u16| (0u32..1 << n).filter(move |s| s.count_ones() == u32::from(size));
        assert!(sets(n - t + 1).all(covers));
        // The control: some set of one party fewer misses a coefficient.
        assert!(!sets(n - t).all(covers));
    }
}

#[test]
fn the_kinds_have_their_variances() {
    let variance = |v: &[SignedPoly]| {
        v.iter().flatten().map(|&x| f64::from(x * x)).sum::<f64>() / (256 * v.len()) as f64
    };
    for (kind, t, n, one, two) in [
        (Pieces::Narrow, 7, 10, 13.5, 0.5),
        (Pieces::Narrow, 17, 25, 5.5, 0.234375),
        (Pieces::Stock, 5, 9, 100.0 / 27.0, 100.0 / 27.0),
    ] {
        let row = Row::find(kind, t, n).unwrap();
        let (mut a, mut b) = (0.0, 0.0);
        for count in 0..100 {
            let x = draw(&row, &fixed("kinds", 0), 1 + count % n, count);
            (a, b) = (a + variance(&x.0.one) / 100.0, b + variance(&x.0.two) / 100.0);
            let mut packed = vec![0; crate::params::PIECE];
            put(&x.0, &mut packed);
            let back = take(&packed);
            assert!(back.0.one == x.0.one && back.0.two == x.0.two);
        }
        assert!((a / one - 1.0).abs() < 0.02 && (b / two - 1.0).abs() < 0.02, "{a} {b}");
    }
}
