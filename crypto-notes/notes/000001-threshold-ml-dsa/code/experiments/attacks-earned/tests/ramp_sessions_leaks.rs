//! Slow leaks in plain sessions of Rime on a ramp at 7 of 10: accept bits of a copy, sums over a reused nonce, and a
//! build that reads another challenge. The judge compares what the adversary reads with values from the stores.
#![allow(clippy::result_large_err)]
extern crate self as rime_wider;
include!("common/ramp_source.rs");
#[path = "common/judge.rs"]
mod judge;
#[path = "common/ramp_sessions.rs"]
mod play;
#[allow(dead_code)]
#[path = "../../../rime-wider/examples/bound.rs"]
mod runs;

use attacks_earned::algebra::{inverse, minus};
use attacks_earned::{report, source};
use mldsa::{Poly, Q, ring};
use play::{PLAIN, SET, Waiting, add, all, at, key_from, lying, name, nonce, ones, spread, uniform};
use runs::demo;

const MESSAGE: &[u8] = b"the one approved message";
const V: f64 = 66_500_000.0;
/// The variance that the cell of 2^13 values adds for each signer.
const CELL: f64 = 67_108_864.0 / 12.0;

type Real = [f64; 256];

fn bytes(i: Party, draw: u64) -> [u8; 48] {
    source("leaks/bytes", i.into(), draw)
}

fn committed(i: Party, draw: u64) -> Waiting<Committed> {
    let ask = Session::ask(&PLAIN.0, &name("leaks/name", draw));
    (i, at(&PLAIN.1, i).on_commit(&ask, &bytes(i, draw)).unwrap())
}

fn real(p: &Poly) -> Real {
    p.map(|v| f64::from(ring::centre(v)))
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// The inner products of u with X^t v for t = 0 to 255, added to out.
fn add_products(out: &mut Real, u: &Real, v: &Real) {
    for j in (0..256).filter(|&j| v[j] != 0.0) {
        for t in 0..256 - j {
            out[t] += v[j] * u[j + t];
        }
        for t in 256 - j..256 {
            out[t] -= v[j] * u[j + t - 256];
        }
    }
}

/// The sum of the rests of these parties among parties 1 to 7. For the judge.
fn rests(parties: &[Party]) -> Vec<Real> {
    let mut out = vec![[0.0; 256]; 11];
    for &i in parties {
        let (_, rest, d) = parts::share(at(&PLAIN.1, i), SET).unwrap();
        (0..2816).for_each(|n| out[n / 256][n % 256] += rest[n / 256][n % 256] as f64 / d as f64);
    }
    out
}

#[test]
fn a_snapshot_answers_flag_in_each_set_with_no_co_signer() {
    let sets = at(&PLAIN.1, 4).sets();
    let answers = |n: u64| {
        lying(&PLAIN, sets[n as usize], vec![committed(4, 0)], MESSAGE, n, &uniform("sets", n)).is_ok()
    };
    let count = spread(sets.len() as u64, answers).into_iter().filter(|x| *x).count();
    report(
        format!("one snapshot after Commit answers Flag in {count} of {} sets", sets.len()),
        "one snapshot after Commit answers Flag in 84 of 84 sets",
    );
}

/// Party 4 is resumed after Commit, or draws new bytes, and the coordinator makes up all other values. For each of the
/// six nonces the adversary sums the challenges, weighed by the accept bits less their mean. The judge correlates this
/// sum with the 256 products of nonce and rest. With pass rate p the rule is (m / (m + m0))^(1/2) after m resumptions,
/// for m0 = 256 (1 - p) / (p b) and b = 49 wt(r, r) / (32 V).
fn accept_bits(copied: bool, sizes: &[u64]) -> Vec<String> {
    let (p, rest) = (at(&PLAIN.1, 4), rests(&[4]));
    let weight = |l: usize| if l < 5 { 1.0 } else { 32.0 };
    let truth = |k: usize| {
        let (y, mut out) = (nonce(&PLAIN.0, 4, &at(&p.keys, 4).0, &bytes(4, 0), k), [0.0; 256]);
        (0..11).for_each(|l| add_products(&mut out, &y[l].map(|v| weight(l) * f64::from(v)), &rest[l]));
        out
    };
    let truth: Vec<Real> = (0..6).map(truth).collect();
    let b = 49.0 * (0..11).map(|l| weight(l) * dot(&rest[l], &rest[l])).sum::<f64>() / (32.0 * V);
    let hundred = |block: u64| {
        let (mut chosen, mut every, mut counts) = ([[0.0; 256]; 6], [[0.0; 256]; 6], [0.0; 2]);
        for n in 100 * block + 1..100 * block + 101 {
            let state = committed(4, if copied { 0 } else { n });
            let open = lying(&PLAIN, SET, vec![state], MESSAGE, n, &uniform("bits", n)).unwrap();
            for k in (0..6).filter(|&k| open.picks[k].is_some()) {
                let (c, bit) = (real(&open.c(k)), (open.flagged >> k & 1) as f64);
                counts = [counts[0] + bit, counts[1] + 1.0];
                (0..256).for_each(|t| {
                    (chosen[k][t], every[k][t]) = (chosen[k][t] + bit * c[t], every[k][t] + c[t])
                });
            }
        }
        (chosen, every, counts)
    };
    let blocks = spread(sizes[sizes.len() - 1] / 100, hundred);
    let line = |&m: &u64| {
        let part = &blocks[..m as usize / 100];
        let rate = part.iter().map(|x| x.2[0]).sum::<f64>() / part.iter().map(|x| x.2[1]).sum::<f64>();
        let correlation = |k: usize| {
            let read: Real = std::array::from_fn(|t| part.iter().map(|x| rate * x.1[k][t] - x.0[k][t]).sum());
            dot(&read, &truth[k]) / (dot(&read, &read) * dot(&truth[k], &truth[k])).sqrt()
        };
        let all: Vec<f64> = (0..6).map(correlation).collect();
        let (low, high) = (all.iter().copied().fold(1.0, f64::min), all.iter().copied().fold(-1.0, f64::max));
        let m0 = 256.0 * (1.0 - rate) / (rate * b);
        let rule = if copied { (m as f64 / (m as f64 + m0)).sqrt() } else { 0.0 };
        let (what, mean) =
            (if copied { "resumptions" } else { "runs on new bytes" }, all.iter().sum::<f64>() / 6.0);
        format!(
            "{m} {what}: correlations {low:.2} to {high:.2}, mean {mean:.2}, rule {rule:.2} (m0 = 2^{:.1})",
            m0.log2()
        )
    };
    sizes.iter().map(line).collect()
}

#[test]
fn accept_bits_of_a_snapshot_read_nonce_times_rest() {
    report(
        &accept_bits(true, &[3000])[0],
        "3000 resumptions: correlations 0.06 to 0.27, mean 0.20, rule 0.21 (m0 = 2^16.0)",
    );
    report(
        &accept_bits(false, &[1500])[0],
        "1500 runs on new bytes: correlations -0.10 to 0.05, mean -0.03, rule 0.00 (m0 = 2^16.1)",
    );
}

#[test]
#[ignore = "time"]
fn accept_bits_at_length() {
    let (copied, new) = (accept_bits(true, &[2500, 10_000, 40_000]), accept_bits(false, &[10_000]));
    report(&copied[0], "2500 resumptions: correlations 0.03 to 0.24, mean 0.18, rule 0.19 (m0 = 2^16.1)");
    report(&copied[1], "10000 resumptions: correlations 0.27 to 0.44, mean 0.37, rule 0.36 (m0 = 2^16.0)");
    report(&copied[2], "40000 resumptions: correlations 0.57 to 0.72, mean 0.63, rule 0.61 (m0 = 2^16.0)");
    report(
        &new[0],
        "10000 runs on new bytes: correlations -0.02 to 0.03, mean 0.01, rule 0.00 (m0 = 2^16.0)",
    );
}

/// Sums over releases: the products of a release with the turns of its challenge, and for each attempt the count, the
/// sum of the challenges and the sum of the releases.
struct Sums {
    products: Vec<Real>,
    each: Vec<(f64, Real, Vec<Real>)>,
}

/// Among parties 1 to 7, those in reused repeat their bytes, those in good draw anew, and the others are corrupt and add
/// no nonce. A release shows the sum of the nonces plus c s, in the first part by the responses and in the second by
/// the commitments. The adversary reads it by least squares on c, with a constant for each attempt. The judge fits the
/// reading by three vectors: s less all honest rests, which the estimates predict, the rests of the good signers, and
/// those of the signers in reused. The weights should be 1, 0 and 1. After n releases the rule for the error in the
/// second part is (h (V + CELL) / (49 n))^(1/2), for h good signers. A rest has a deviation of 0.75 there, so these
/// runs are too short to read it.
fn reused_nonces(reused: &[Party], good: &[Party], sizes: &[u64]) -> Vec<String> {
    let (g, honest) = (&PLAIN.0, [reused, good].concat());
    let corrupt: Vec<&Signer> = PLAIN.1[..7].iter().filter(|p| !honest.contains(&p.party())).collect();
    let known = key_from(g, &corrupt, SET, vec![[0; 256]; 5]);
    let low: Vec<Poly> = g.low.iter().map(ring::lifted).collect();
    let hundred = |block: u64| {
        let zero = || vec![[0.0; 256]; 11];
        let mut out = Sums { products: zero(), each: vec![(0.0, [0.0; 256], zero()); 6] };
        for n in 100 * block + 1..100 * block + 101 {
            let states =
                honest.iter().map(|&i| committed(i, if reused.contains(&i) { 0 } else { n })).collect();
            let open = lying(&PLAIN, SET, states, MESSAGE, n, &vec![[0; 256]; 36]).unwrap();
            let wanted: Vec<usize> = ones(open.flagged).into_iter().take(2).collect();
            let seen: Vec<_> =
                wanted.iter().map(|&k| (k, open.c(k), open.sums[6 * k..6 * k + 6].to_vec())).collect();
            if wanted.is_empty() {
                continue;
            }
            for ((k, c, w), mut z) in seen.into_iter().zip(open.release(&all(&PLAIN.1), &corrupt, &wanted)) {
                add(&mut z, &known.iter().map(|x| ring::multiply(&c, x)).collect::<Vec<_>>());
                let mut image = [[0; 256]; 8];
                g.key.estimate_for(&c, &z, &mut image);
                let second = |l: usize| minus(&w[l], &minus(&image[l], &ring::multiply(&c, &low[l])));
                let (u, c): (Vec<Real>, _) =
                    (z.iter().copied().chain((0..6).map(second)).map(|p| real(&p)).collect(), real(&c));
                let each = &mut out.each[k];
                each.0 += 1.0;
                (0..256).for_each(|t| each.1[t] += c[t]);
                for l in 0..11 {
                    add_products(&mut out.products[l], &u[l], &c);
                    (0..256).for_each(|t| each.2[l][t] += u[l][t]);
                }
            }
        }
        out
    };
    let blocks = spread(sizes[sizes.len() - 1] / 100, hundred);
    let mut key = vec![[0i64; 256]; 11];
    for p in &PLAIN.1[..7] {
        let x = parts::share(p, SET).unwrap().0;
        (0..2816).for_each(|n| key[n / 256][n % 256] += x[n / 256][n % 256]);
    }
    let (tested, h, size) = (rests(&honest), good.len() as f64, 2 + usize::from(!reused.is_empty()));
    let predicted = |l: usize| std::array::from_fn(|t| key[l][t].div_euclid(12 << 10) as f64 - tested[l][t]);
    let columns = [(0..11).map(predicted).collect(), rests(good), rests(reused)];
    let line = |&m: &u64| {
        let part = &blocks[..m as usize / 100];
        let count: f64 = part.iter().flat_map(|x| x.each.iter().map(|e| e.0)).sum();
        let (mut rows, mut error) = (vec![vec![0.0; 2 * size + 1]; size], 0.0);
        for l in 0..11 {
            let mut read: Real = std::array::from_fn(|t| part.iter().map(|x| x.products[l][t]).sum());
            for k in 0..6 {
                let n: f64 = part.iter().map(|x| x.each[k].0).sum();
                let c: Real = std::array::from_fn(|t| part.iter().map(|x| x.each[k].1[t]).sum());
                let u: Real =
                    std::array::from_fn(|t| -part.iter().map(|x| x.each[k].2[l][t]).sum::<f64>() / n);
                add_products(&mut read, &u, &c);
            }
            let (read, variance) =
                (read.map(|v| v / (49.0 * count)), if l < 5 { 32.0 * V } else { V + CELL });
            for a in 0..size {
                (0..size).for_each(|b| rows[a][b] += dot(&columns[a][l], &columns[b][l]) / variance);
                rows[a][2 * size] += dot(&columns[a][l], &read) / variance;
            }
            let off = |t: usize| (read[t] - columns[0][l][t] - columns[2][l][t]).powi(2);
            error += if l < 5 { 0.0 } else { (0..256).map(off).sum::<f64>() / 1536.0 };
        }
        (0..size).for_each(|a| rows[a][size + a] = 1.0);
        for a in 0..size {
            let pivot: Vec<f64> = rows[a].iter().map(|v| v / rows[a][a]).collect();
            for (b, row) in rows.iter_mut().enumerate() {
                let by = row[a];
                row.iter_mut().zip(&pivot).for_each(|(v, p)| *v = if a == b { *p } else { *v - by * p });
            }
        }
        let weight = |a: usize| {
            format!("{:.2} +- {:.2}", rows[a][2 * size], (h * rows[a][size + a] / (49.0 * count)).sqrt())
        };
        let (weights, rule) =
            ((0..size).map(weight).collect::<Vec<_>>().join(", "), h * (V + CELL) / (49.0 * count));
        format!(
            "{} reused, {count} releases: weights {weights}; error {:.1}, rule {:.1}",
            reused.len(),
            error.sqrt(),
            rule.sqrt()
        )
    };
    sizes.iter().map(line).collect()
}

#[test]
#[ignore = "time"]
fn three_reused_nonces_leave_their_rests_in_the_sums() {
    let lines = reused_nonces(&[4, 5, 6], &[7], &[6000, 24_000]);
    report(
        &lines[0],
        "3 reused, 9974 releases: weights 1.03 +- 0.03, 0.69 +- 0.32, 1.06 +- 0.16; error 12.2, rule 12.1",
    );
    report(
        &lines[1],
        "3 reused, 39654 releases: weights 0.99 +- 0.02, 0.11 +- 0.16, 1.01 +- 0.08; error 6.1, rule 6.1",
    );
}

#[test]
#[ignore = "time"]
fn one_reused_nonce_leaves_its_rest_in_the_sums() {
    let lines = reused_nonces(&[4], &[5, 6, 7], &[8000, 32_000]);
    report(
        &lines[0],
        "1 reused, 13198 releases: weights 0.98 +- 0.05, 0.20 +- 0.25, 1.41 +- 0.48; error 17.9, rule 18.3",
    );
    report(
        &lines[1],
        "1 reused, 52905 releases: weights 1.02 +- 0.02, -0.01 +- 0.12, 1.06 +- 0.24; error 8.8, rule 9.1",
    );
}

#[test]
#[ignore = "time"]
fn new_nonces_leave_no_rest() {
    let lines = reused_nonces(&[], &[4, 5, 6, 7], &[8000, 32_000]);
    report(&lines[0], "0 reused, 13307 releases: weights 0.93 +- 0.05, 0.68 +- 0.23; error 21.1, rule 21.0");
    report(&lines[1], "0 reused, 52949 releases: weights 0.98 +- 0.03, 0.27 +- 0.11; error 10.4, rule 10.5");
}

/// One good signer beside six corrupt ones. A sum holds one nonce, so the weights are read more closely.
#[test]
#[ignore = "time"]
fn one_new_nonce_leaves_no_rest() {
    let lines = reused_nonces(&[], &[4], &[25_000, 100_000]);
    report(&lines[0], "0 reused, 49949 releases: weights 1.01 +- 0.01, -0.23 +- 0.14; error 5.3, rule 5.4");
    report(&lines[1], "0 reused, 199751 releases: weights 1.01 +- 0.01, 0.02 +- 0.07; error 2.7, rule 2.7");
}

/// x mod m, in the range from -m / 2 to m / 2.
fn centred(x: f64, m: f64) -> f64 {
    x - m * (x / m).round()
}

/// Parties 1 to 3 are corrupt. The adversary takes the build of party 4 to leave out the last term of each challenge.
/// Then a release, divided by this term, is short but for the share of party 4, whose fraction shows, since q is 1
/// modulo the scale of shares. It reads four releases in each set that lacks up to three of parties 5 to 10 and else
/// corrupt parties, and takes off the pieces that the corrupt parties hold. A hidden piece weighs 1/4, 1/3, 1/2 or 1 as
/// 0 to 3 of its holders are absent, so a third difference over eight sets is a quarter of one piece, modulo 1.
#[test]
fn a_build_with_another_challenge_shows_pieces() {
    let (g, corrupt): (_, Vec<&Signer>) = (&PLAIN.0, PLAIN.1[..3].iter().collect());
    let absent: Vec<Parties> = (0..64u64).filter(|a| a.count_ones() <= 3).map(|a| a << 4).collect();
    let read = |n: u64| {
        let away = absent[n as usize];
        let set = 0b11_1111_1111 & !away & !((1 << (3 - away.count_ones())) - 1);
        let known = key_from(g, &corrupt, set, vec![[0; 256]; 5]);
        let mut found: Vec<Vec<f64>> = Vec::new();
        for turn in (1000 * n + 1..).take(40) {
            let states = sets::members(set & !0b111).into_iter().map(|i| committed(i, turn)).collect();
            let open = lying(&PLAIN, set, states, MESSAGE, turn, &vec![[0; 256]; 36]).unwrap();
            let wanted: Vec<usize> = ones(open.flagged).into_iter().take(2.min(4 - found.len())).collect();
            let c: Vec<Poly> = wanted.iter().map(|&k| open.c(k)).collect();
            if wanted.is_empty() {
                continue;
            }
            for (c, mut z) in c.iter().zip(open.release(&all(&PLAIN.1), &corrupt, &wanted)) {
                add(&mut z, &known.iter().map(|x| ring::multiply(c, x)).collect::<Vec<_>>());
                let (last, mut term) = (c.iter().rposition(|v| *v != 0).unwrap(), [0; 256]);
                term[last] = c[last];
                let over = inverse(&term).unwrap();
                found.push(
                    z.iter()
                        .flat_map(|p| ring::multiply(p, &over))
                        .map(|v| f64::from(v) / f64::from(Q))
                        .collect(),
                );
            }
            if found.len() == 4 {
                break;
            }
        }
        let mean = |t: usize| {
            found[0][t] + found.iter().map(|x| centred(x[t] - found[0][t], 1.0)).sum::<f64>() / 4.0
        };
        let mut out: Vec<f64> = (0..1280).map(mean).collect();
        for (m, &holders) in g.holders.iter().enumerate().filter(|x| x.1 & 0b1000 != 0 && x.1 & 0b111 != 0) {
            let p = corrupt.iter().find(|p| sets::has(holders, p.party())).unwrap();
            let place = g.holders[..m].iter().filter(|u| sets::has(**u, p.party())).count();
            let weight = 1024.0 * f64::from((holders & set).count_ones());
            (0..1280).for_each(|t| out[t] -= f64::from(p.pieces.0[2816 * place + t]) / weight);
        }
        out
    };
    let shares = spread(absent.len() as u64, read);
    let (p, mut error, mut count) = (at(&PLAIN.1, 4), 0.0, 0.0);
    for (place, holders) in p.held.iter().enumerate().filter(|x| x.1 & 0b111 == 0) {
        let others = holders & !0b1000;
        for t in 0..1280 {
            let sign = |a: Parties| if a.count_ones() % 2 == 1 { 4.0 } else { -4.0 };
            let inside = absent.iter().zip(&shares).filter(|x| x.0 & !others == 0);
            let piece: f64 = inside.map(|(a, x)| sign(*a) * x[t]).sum();
            error += centred(piece - f64::from(p.pieces.0[2816 * place + t]) / 1024.0, 4.0).powi(2);
            count += 1.0;
        }
    }
    let (pieces, error) = (count / 1280.0, (error / count).sqrt());
    report(
        format!(
            "the first parts of {pieces} hidden pieces, modulo 4: error {error:.2}, where a guess has 1.15"
        ),
        "the first parts of 20 hidden pieces, modulo 4: error 1.15, where a guess has 1.15",
    );
}
