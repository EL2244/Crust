//! A leaked pair key on replicated pieces. After the test a response has the mean c' (Z - X), for the answering share Z
//! and the rest X. Masks show only the sum of these means over the honest signers, and the leak shows each.
#[path = "common/earned_responses_base.rs"]
mod base;
#[path = "common/earned.rs"]
mod common;
#[path = "common/earned_responses_fractions.rs"]
mod fractions;
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::{report, source};
use base::table::*;
use fractions::along;

/// A row on ML-DSA-65: T, N, b1, X1, gam, and for each size of group k, v and the weights.
struct Row(usize, usize, f64, f64, f64, &'static [(usize, f64, &'static [f64])]);
const SMALL: Row = Row(3, 5, 477., 28_296_000., 932., &[(2, 1059., &[1392., 521.])]);
const FIVE: Row = Row(
    7,
    10,
    477.,
    28_296_000.,
    1286.,
    &[(1, 5141., &[556.]), (2, 3872., &[492., 123.]), (3, 4996., &[321., 20., 26.])],
);
const TERMS: f64 = 48.;

/// The deviation of the hidden piece after n releases, in a linear Gaussian model. The unknowns are the piece and the
/// noises of the groups of holders. Under masks the releases spread evenly over the sets of honest signers. With the
/// key of holders 0 and 1 they go to this pair and to each of the two alone, in the shares that are best for large n.
fn left(row: &Row, n: f64, leak: bool) -> f64 {
    let g = row.1 - row.0 + 1;
    let groups: Vec<(u32, _)> = (1..1u32 << g)
        .filter_map(|s| Some((s, row.5.iter().find(|x| x.0 == s.count_ones() as usize)?)))
        .collect();
    let unit = row.3 / (1 << 28) as f64;
    let prior: Vec<f64> = [row.4 * unit].into_iter().chain(groups.iter().map(|x| x.1.1 * unit)).collect();
    let mean = |i: u32, set: u32| {
        let mut out = vec![f64::from(set.trailing_zeros() == i) - 1. / f64::from(set.count_ones())];
        let w = |x: &(u32, &(usize, f64, &[f64]))| x.1.2[(x.0 & set).count_ones() as usize - 1] / 4096.;
        out.extend(groups.iter().map(|x| if x.0 >> i & 1 == 1 { w(x) } else { 0. }));
        out[0] += out[1..].iter().sum::<f64>();
        out
    };
    let sets: Vec<u32> = (1..1u32 << g).filter(|s| s.count_ones() as usize <= row.0).collect();
    let root = 2f64.sqrt();
    let share = |set: u32| match (leak, set) {
        (false, _) => 1. / sets.len() as f64,
        (true, 1 | 2) => 1. / (2. + root),
        (true, 3) => root / (2. + root),
        _ => 0.,
    };
    let (size, noise) = (prior.len(), (1u64 << 40) as f64 / row.2 / TERMS / n);
    let mut m: Vec<Vec<f64>> =
        (0..size).map(|a| (0..size).map(|b| f64::from(a == b) / prior[a]).collect()).collect();
    for &set in &sets {
        let each: Vec<_> = (0..g as u32).filter(|i| set >> i & 1 == 1).map(|i| mean(i, set)).collect();
        let sum = (0..size).map(|a| each.iter().map(|x| x[a]).sum()).collect();
        let seen = if leak && set == 3 { each } else { vec![sum] };
        let spread = noise / share(set) * f64::from(set.count_ones()) / seen.len() as f64;
        seen.iter().for_each(|x| {
            (0..size * size).for_each(|p| m[p / size][p % size] += x[p / size] * x[p % size] / spread)
        });
    }
    for a in (1..size).rev() {
        let pivot = m[a].clone();
        m[..a].iter_mut().for_each(|r| (0..a).for_each(|b| r[b] -= r[a] * pivot[b] / pivot[a]));
    }
    m[0][0].powf(-0.5)
}
#[test]
fn in_the_model_the_leak_takes_the_floor_away() {
    for (name, row, expected) in [
        (
            "3 of 5",
            &SMALL,
            "masked 9.91 7.69 5.52 5.22 5.20 5.20; leaked 9.91 6.83 3.70 1.37 0.36 0.09; under 5.19 at 2^21.9, under 0.125 at 2^35.1",
        ),
        (
            "7 of 10",
            &FIVE,
            "masked 11.64 8.27 5.59 5.23 5.20 5.20; leaked 11.64 7.32 3.97 1.39 0.36 0.09; under 5.19 at 2^22.3, under 0.125 at 2^35.1",
        ),
    ] {
        let at =
            |leak| [0, 20, 24, 28, 32, 36].map(|e| format!("{:.2}", left(row, 2f64.powi(e), leak))).join(" ");
        let under =
            |x| (0..).map(|e| f64::from(e) / 10.).find(|&e| left(row, e.exp2(), true) < x).expect("a count");
        let ends = format!("under 5.19 at 2^{:.1}, under 0.125 at 2^{:.1}", under(5.19), under(0.125));
        let line = format!("masked {}; leaked {}; {ends}", at(false), at(true));
        let head = format!("{name}, after 2^0, 2^20 and on by 2^4 to 2^36 releases");
        report(format!("{head}: {line}"), &format!("{head}: {expected}"));
    }
}

type Real = Vec<f64>;
fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}
fn plus(a: &[f64], k: f64, b: &[f64]) -> Real {
    a.iter().zip(b).map(|(a, b)| a + k * b).collect()
}
fn size(x: &[f64]) -> f64 {
    (dot(x, x) / x.len() as f64).sqrt()
}
/// The part of x that no combination of the vectors reaches.
fn apart(x: &[f64], from: &[Real]) -> Real {
    let mut basis: Vec<Real> = Vec::new();
    let off = |basis: &[Real], v: &[f64]| {
        basis.iter().fold(v.to_vec(), |v, b| plus(&v, -dot(&v, b) / dot(b, b), b))
    };
    for v in from {
        let w = off(&basis, v);
        basis.extend((size(&w) > 1e-6).then_some(w));
    }
    off(&basis, x)
}
/// A rest is kept as 2^10 den times its value.
const SCALE: f64 = (3 << 22) as f64;
/// The answering share and the rest of party i for a set, on the first part.
fn parts(s: &rime_earned::Signer, set: u64) -> (Real, Real) {
    let (x, z) = base::formed(s, set);
    (
        z.as_flattened().iter().map(|&v| f64::from(v)).collect(),
        x.as_flattened()[..1280].iter().map(|&v| v as f64).collect(),
    )
}
/// For the judge, and as the limit of many releases: Z - X.
fn mean(key: &base::Key, i: usize, set: u64) -> Real {
    let (z, x) = parts(&key.signer(i), set);
    plus(&z, -1. / SCALE, &x)
}
/// The weights of a piece with u signers and of a noise with j signers in a rest on row 203.
const PIECE: [f64; 4] = [0., 3936., 405., 970.];
const NOISE: [f64; 3] = [0., -4176., -1563.];
/// The pieces and noises of cheaters 0 and 1 by their sets, in steps of 2^-10, from their rests on small sets.
fn held(key: &base::Key) -> Vec<(u64, Real)> {
    let mut out: Vec<(u64, Real)> = Vec::new();
    for i in 0..2 {
        let (s, own) = (key.signer(i), 1 << i);
        let rest = |set: u64| parts(&s, own | set).1;
        let sets = |k: u32| (0..32u64).filter(move |x| x & own != 0 && x.count_ones() == k);
        let piece = |set: u64| {
            let [a, b] = [0, 1].map(|k| 1 << ids(set ^ own)[k]);
            let sum = plus(&plus(&plus(&rest(set), -1., &rest(a)), -1., &rest(b)), 1., &rest(0));
            (set, sum.iter().map(|v| v / (PIECE[3] - 2. * PIECE[2] + PIECE[1])).collect())
        };
        let pieces: Vec<(u64, Real)> = sets(3).map(piece).collect();
        for set in sets(2) {
            let over = pieces.iter().filter(|x| x.0 & set == set);
            let gap = over.fold(plus(&rest(set), -1., &rest(0)), |v, x| plus(&v, PIECE[1] - PIECE[2], &x.1));
            out.push((set, gap.iter().map(|v| v / (NOISE[2] - NOISE[1])).collect()));
        }
        out.extend(pieces);
    }
    out.sort_by_key(|x| x.0);
    out.dedup_by_key(|x| x.0);
    out
}
/// The mean of party i on a set, less the part that follows from the held vectors.
fn hidden(held: &[(u64, Real)], mean: &[f64], i: usize, set: u64) -> Real {
    held.iter().filter(|x| x.0 >> i & 1 == 1).fold(mean.to_vec(), |v, (of, x)| {
        let (inside, piece) = ((of & set).count_ones() as usize, of.count_ones() == 3);
        let v = plus(&v, if piece { PIECE[inside] } else { NOISE[inside] } / SCALE, x);
        let whole: Real = x.iter().map(|p| ((p + 512.) / 1024.).floor()).collect();
        if piece && (of & set).trailing_zeros() == i as u32 { plus(&v, -1., &whole) } else { v }
    })
}
/// The means come from the stores, as many releases would give them. The noise is a sum of twelve uniform values at the
/// size of the law, and the piece follows by plain rounding.
#[test]
fn on_the_crate_the_means_of_a_pair_give_the_hidden_piece() {
    let (key, pair) = (base::Key::new(203, 0), 0b01101);
    let (own, t) = (held(&key), Table::seated(&key, "limit", 0, 0b11));
    let of = |i: usize, set: u64| hidden(&own, &mean(&key, i, set), i, set);
    let truth = parts(&key.signer(4), 0b10011).0;
    let sets = (1..8u64).map(|x| x << 2 | [0, 0b11, 0b1, 0][x.count_ones() as usize]);
    let sum = |set: u64| ids(set & !3).into_iter().fold(vec![0.; 1280], |v, i| plus(&v, 1., &of(i, set)));
    let mut seen: Vec<Real> = sets.map(sum).collect();
    let masked = size(&apart(&truth, &seen));
    seen.push(of(2, pair));
    let line = format!(
        "best fit on all sums misses by {masked:.2}, with one mean of the pair by {:.2}",
        size(&apart(&truth, &seen))
    );
    report(line, "best fit on all sums misses by 5.23, with one mean of the pair by 0.00");
    let exact =
        plus(&plus(&plus(&of(2, pair), -1., &of(3, pair)), -1., &of(2, 0b00111)), 1., &of(3, 0b01011));
    for (e, expected) in [
        (32, "2^32 releases: error 0.36, forges false"),
        (34, "2^34 releases: error 0.18, forges false"),
        (36, "2^36 releases: error 0.09, forges true"),
    ] {
        let dev = (2. + 2f64.sqrt()) * ((1u64 << 40) as f64 / SMALL.2 / TERMS / 2f64.powi(e)).sqrt();
        let normal = |p: usize| {
            let b: [u8; 24] = source("noise", p, e as u64);
            b.chunks(2).map(|x| f64::from(u16::from_le_bytes([x[0], x[1]])) / 65536.).sum::<f64>() - 6.
        };
        let piece = (0..5).map(|l| {
            std::array::from_fn(|j| (exact[256 * l + j] + dev * normal(256 * l + j)).round() as i64)
        });
        let forges = t.forges(&t.with_cheaters(piece.collect(), 0b10011));
        report(format!("2^{e} releases: error {dev:.2}, forges {forges}"), expected);
    }
}

/// Row 203 with K = 8 and D = 2, so that a session gives up to four releases. Parties 0 and 1 cheat, 2 and 3 answer.
#[test]
#[ignore = "time"]
fn unmasked_responses_show_their_means() {
    let key = base::Key { sized: Some((8, 2, 16, 27_846)), ..base::Key::new(203, 0) };
    let (set, pair) = (0b01101, rime_earned::plays::pair(&key.signer(2), 4));
    let runs = spread(16, |n| {
        let mut t = Table::seated(&key, &format!("pieces {n}"), 0b01100, 0b00011);
        let (mut sums, mut count) = (vec![[0.; 256]; 15], 0);
        t.meet(set);
        while count < 600 {
            let f = t.session().expect("flags");
            let picks: Vec<_> = (0..8).filter_map(|j| t.pick(&f, j)).take(4).collect();
            for x in picks {
                let (mut a, mut b) =
                    (t.bare(&f, 2, &x).expect("a response"), t.bare(&f, 3, &x).expect("a response"));
                let mut other = a.clone();
                t.unmask(&mut other, &x, 2, 3, &[1; 32]);
                t.unmask(&mut a, &x, 2, 3, &pair);
                t.unmask(&mut b, &x, 3, 2, &pair);
                for (sum, z) in sums.iter_mut().zip(centred(&[a, b, other].concat(), 1 << 20)) {
                    sum.iter_mut().zip(along(&x.c(), &z.map(|v| v as f64))).for_each(|(s, v)| *s += v);
                }
                count += 1;
            }
            t.expire(set, &f.handles);
            t.heard.clear();
        }
        (sums.concat(), count)
    });
    // The judge: the true difference of the means, its part that the cheaters do not hold, and its part of the rests.
    let (a, b, own) = (mean(&key, 2, set), mean(&key, 3, set), held(&key));
    let (gap, new) = (plus(&a, -1., &b), plus(&hidden(&own, &a, 2, set), -1., &hidden(&own, &b, 3, set)));
    let ((z, x), (w, y)) = (parts(&key.signer(2), set), parts(&key.signer(3), set));
    let rests: Real = plus(&y, -1., &x).iter().map(|v| v / SCALE).collect();
    let rests = apart(&rests, &[plus(&z, -1., &w)]);
    for (first, expected) in [
        (
            1,
            "602 releases: error 397, law 399; slope on the rests -0.10 +- 1.36, on the hidden part 0.08 +- 1.01; a false key 1726, uniform values 1781",
        ),
        (
            4,
            "2403 releases: error 195, law 200; slope on the rests 0.25 +- 0.68, on the hidden part 0.90 +- 0.51; a false key 852, uniform values 891",
        ),
        (
            16,
            "9613 releases: error 102, law 100; slope on the rests 0.86 +- 0.34, on the hidden part 0.96 +- 0.25; a false key 440, uniform values 446",
        ),
    ] {
        let n: usize = runs[..first].iter().map(|x| x.1).sum();
        let at = |p: usize| runs[..first].iter().map(|x| x.0[p]).sum::<f64>() / (TERMS * n as f64);
        let [one, two, other] = [0, 1, 2].map(|k| (1280 * k..1280 * (k + 1)).map(at).collect::<Real>());
        let law = |variance: f64| ((1u64 << 40) as f64 * variance / TERMS / n as f64).sqrt();
        let (open, flat, law) = (plus(&one, -1., &two), law(1. / 12.), law(2. / SMALL.2));
        let slope =
            |x: &[f64], y: &[f64]| format!("{:.2} +- {:.2}", dot(x, y) / dot(y, y), law / dot(y, y).sqrt());
        let (error, less) = (size(&plus(&open, -1., &gap)), plus(&plus(&open, -1., &gap), 1., &new));
        let line = format!(
            "{n} releases: error {error:.0}, law {law:.0}; slope on the rests {}",
            slope(&open, &rests)
        );
        let more = format!(
            "on the hidden part {}; a false key {:.0}, uniform values {flat:.0}",
            slope(&less, &new),
            size(&other)
        );
        report(format!("{line}, {more}"), expected);
    }
}
