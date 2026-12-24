//! Tests of the shift, the exponent, its reduction, the range test and Accept.
#![allow(missing_docs)]
use super::*;
use crate::frame::{COIN, bytes, h};
use crate::group::Group;
use crate::units::{Keyed, OnRow, challenge, places, stream, values};

pub(crate) fn long(x: &[SignedPoly]) -> Vec<Long> {
    x.iter().map(|p| p.map(i64::from)).collect()
}
/// b at a place of the second part.
fn weight(row: &Row, set: &Places, p: usize) -> u64 {
    let inside = (0..set.at.len()).any(|i| set.place(i) == p);
    if p < 256 {
        row.bw
    } else if inside {
        row.bb
    } else {
        row.ba
    }
}
/// E, place by place.
pub(crate) fn energy(row: &Row, w: &[Long], set: &Places) -> u128 {
    let b = |p: usize| if p < 256 * row.l1() { row.b1 } else { weight(row, set, p - 256 * row.l1()) };
    let square = |p: usize| u128::from(w[p / 256][p % 256].unsigned_abs()).pow(2);
    (0..256 * w.len()).map(|p| u128::from(b(p)) * square(p)).sum()
}

fn the_shift_is_the_product_over_the_integers(row: Row) {
    let (c, x) = (challenge(&row, 0), values(row.both(), 7, 1 << 20));
    let wide: Vec<Long> = long(&x).iter().map(|p| p.map(|v| v << 30)).collect();
    let (w, far) = (shift(&c, &long(&x)), shift(&c, &wide));
    for l in 0..row.both() {
        let want = mldsa::ring::challenge_times(&c, &x[l]).map(i64::from);
        assert!(w.0[l] == want && far.0[l] == want.map(|v| v << 30));
    }
}

fn the_exponent_is_the_logarithm_of_the_ratio_of_densities(row: Row) {
    let (l1, den) = (row.l1(), row.den());
    let (y, n) = (values(l1, 3, 90_001), values(row.k2(), 5, 30_001));
    let w: Vec<Long> =
        long(&values(row.both(), 7, 60_001)).iter().map(|p| p.map(|v| v * den as i64 + 1)).collect();
    let (set, mut want) = (places(&row, 1), row.lm as f64 / 65536.0);
    for p in 0..256 * row.both() {
        let (l, j) = (p / 256, p % 256);
        let b = if l < l1 { row.b1 } else { weight(&row, &set, p - 256 * l1) };
        let nonce = f64::from(if l < l1 { y[l][j] } else { n[l - l1][j] });
        let v = w[l][j] as f64 / (1024 * den) as f64;
        want += ((nonce + v).powi(2) - nonce.powi(2)) * b as f64 / 2f64.powi(41);
    }
    let got = power(&row, &y, &n, &w, &set) as f64 / 2f64.powi(61) / (den * den) as f64;
    assert!((got - want).abs() < 1e-9, "{got} {want}");
    let zero = (vec![[0; 256]; l1], vec![[0; 256]; row.k2()]);
    let fixed = (i128::from(row.lm) << 45) * i128::from(den * den);
    assert_eq!(power(&row, &zero.0, &zero.1, &w, &set), energy(&row, &w, &set) as i128 + fixed);
}

fn the_reduction_rounds_up_and_drops_the_negative_side(row: Row) {
    let square = i128::from(row.den() * row.den());
    let drawn = stream(b"e", 16 * 2000);
    let drawn = drawn
        .chunks(16)
        .enumerate()
        .map(|(i, b)| u128::from_le_bytes(b.try_into().unwrap()) >> (23 + i % 100));
    for k in drawn.map(|x| x as i128 % (((1 << 126) / square).min(1 << 105))).chain([1, 2, 1 << 67]) {
        let k = k.max(1);
        for (e, want) in [(k * square, k), (k * square + 1, k + 1), ((k - 1) * square + 1, k), (-k, 0)] {
            assert_eq!(reduced(&row, e), want << 20);
        }
    }
    assert!(reduced(&row, 0) == 0 && reduced(&row, i128::MIN) == 0);
}

fn den_follows_the_kind_of_key(row: Row) {
    let g = row.n - row.t + 1;
    let lcm = (1u64..).find(|x| (1..=g as u64).all(|d| x % d == 0)).unwrap();
    let want = match row.kind {
        crate::Kind::Fixed => 1,
        crate::Kind::Pieces => lcm >> lcm.trailing_zeros() << 12,
        crate::Kind::Groups => lcm,
    };
    assert_eq!(row.den(), want);
}

fn the_range_ends_at_twenty_deviations(row: Row) {
    for (from, to, r) in [(0, row.l1(), row.x1), (row.l1(), row.both(), row.x2)] {
        let edge = (20.0 * (r as f64).sqrt()).ceil() as i64 * row.den() as i64;
        for (l, j) in [(from, 0), (to - 1, 255)] {
            for (v, fits) in
                [(edge, true), (-edge, true), (edge + 1, false), (-edge - 1, false), (1 << 61, false)]
            {
                let mut x = vec![[0; 256]; row.both()];
                x[l][j] = v;
                assert_eq!(in_range(&row, &x), fits);
            }
        }
    }
    assert!(reach(&row, 4) == 40 * row.den() as i64 && reach(&row, 5) == 45 * row.den() as i64);
}

fn accept_takes_coins_under_the_exponential(_row: Row) {
    let coin = |x: u128| x.to_le_bytes()[..12].to_vec();
    let top = (1 << 96) - 1;
    assert!(accept(0, &coin(top)) && accept(-5, &coin(top)) && !accept(1 << 20, &coin(top)));
    assert!(!accept(1 << 87, &coin(0)) && !accept(1 << 93, &coin(0)) && !accept(i128::MAX, &coin(0)));
    for theta in [0.001f64, 0.3, 2.0, 20.0] {
        let (e, edge) = ((theta * 2f64.powi(81)) as i128, (-theta).exp() * 2f64.powi(96));
        assert!(
            accept(e, &coin((edge * 0.999_999) as u128)) && !accept(e, &coin((edge * 1.000_001) as u128))
        );
    }
    // The margin of 2^-72 is taken off.
    assert!(accept(1, &coin(top - (1 << 25))) && !accept(1, &coin(top - (1 << 24) + 1)));
}

/// Noises have the three widths. For a rest that lies in one part alone, the accepted noise plus the tested shift
/// does not lean along the shift, and with no test it leans by the size of the shift.
fn accepted_noise_does_not_lean_along_the_shift(g: &mut Group, _stored: &[u8]) {
    g.row.lm = 3 << 15;
    let (row, c, set, l1) = (&g.row, challenge(&g.row, 0), places(&g.row, 0), g.row.l1());
    let (all, runs) = (row.places(), 1500);
    let b: Vec<f64> = (0..all).map(|p| weight(row, &set, p) as f64 / 2f64.powi(40)).collect();
    let nu = |x: &[Long]| (energy(row, &shift(&c, x).0, &set) as f64 / 2f64.powi(60)).sqrt();
    let rests = [l1, row.both() - 1].map(|l| {
        let of = |scale: f64| {
            let mut x = vec![[0; 256]; row.both()];
            x[l] = values(1, 7919, 20_000)[0].map(|v| (f64::from(v) * scale) as i64);
            x
        };
        of(0.45 / nu(&of(1.0)))
    });
    let shifts = [0, 1].map(|a| shift(&c, &rests[a]));
    let (mut squares, mut sums, mut kept, mut refined) = (vec![0.0; all], [0.0; 2], [(0.0, 0f64); 2], 0f64);
    for n in 0..runs {
        let tk = h(b"test").part(&u32::to_le_bytes(n)).public();
        let mut x = crate::nonce::draw(g, &tk, 0).unwrap();
        if !crate::nonce::finer(g, &tk, 0, &mut x, &set).1 {
            continue;
        }
        refined += 1.0;
        let noise = |p: usize| f64::from(x.n.0[p / 256][p % 256]);
        (0..all).for_each(|p| squares[p] += noise(p).powi(2) * b[p]);
        for a in 0..2 {
            let v = |p: usize| shifts[a].0[l1 + p / 256][p % 256] as f64 / 1024.0;
            let lean = (0..all).map(|p| b[p] * (noise(p) + v(p)) * v(p)).sum::<f64>() / nu(&rests[a]);
            let e = exponent(row, &rests[a], &c, &x.y.0, &x.n.0, &set);
            sums[a] += lean;
            if accept(e, &bytes(&tk, COIN, a as u16, 0, 0, 12).0) {
                kept[a] = (kept[a].0 + lean, kept[a].1 + 1.0);
            }
        }
    }
    assert!(refined > 0.9 * f64::from(runs));
    for wanted in [row.bw, row.ba, row.bb] {
        let at: Vec<usize> = (0..all).filter(|&p| weight(row, &set, p) == wanted).collect();
        let mean = at.iter().map(|&p| squares[p]).sum::<f64>() / (refined * at.len() as f64);
        assert!((mean - 1.0).abs() < 0.012, "{mean}");
    }
    for a in 0..2 {
        let (nu, count) = (nu(&rests[a]), kept[a].1);
        assert!((0.4..0.5).contains(&nu) && (sums[a] / refined - nu).abs() < 0.11, "{nu} {}", sums[a]);
        assert!(
            (count / refined - 0.223).abs() < 0.045 && (kept[a].0 / count).abs() < 0.22,
            "{count} {}",
            kept[a].0
        );
    }
}

pub const ALL: &[(&str, OnRow)] = &[
    ("the_shift_is_the_product_over_the_integers", the_shift_is_the_product_over_the_integers),
    (
        "the_exponent_is_the_logarithm_of_the_ratio_of_densities",
        the_exponent_is_the_logarithm_of_the_ratio_of_densities,
    ),
    (
        "the_reduction_rounds_up_and_drops_the_negative_side",
        the_reduction_rounds_up_and_drops_the_negative_side,
    ),
    ("den_follows_the_kind_of_key", den_follows_the_kind_of_key),
    ("the_range_ends_at_twenty_deviations", the_range_ends_at_twenty_deviations),
    ("accept_takes_coins_under_the_exponential", accept_takes_coins_under_the_exponential),
];

pub const KEYED: &[(&str, Keyed)] =
    &[("accepted_noise_does_not_lean_along_the_shift", accepted_noise_does_not_lean_along_the_shift)];
