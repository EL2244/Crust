//! The test on one number hides s_1, and each twin shows what a rule left out gives away.
mod common;

use common::World;
use common::hand::*;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use seed_engine::keys::Long;
use seed_engine::prime::{self, P};
use seed_engine::{hash, wire};
use serac::answer::Statistic;
use serac::coordinator::{Turn, Want};
use serac::items::Kit;
use serac::order::Name;
use serac::profile::Profile;
use serac::view::Limits;
use serac::{Abort, key, kits, rule};
use std::sync::OnceLock;

const SLOTS: (usize, usize, usize) = (3, 4, 1);
const ALL: (usize, usize, usize) = (3, 3, 1);
/// Delta and the circle L at the scale 480.
const STEP: f64 = 480.0 * Q as f64 / 131072.0;
const CIRCLE: f64 = 131072.0 / (9.0 * STEP);

fn empty((t, n, f): (usize, usize, usize), stages: usize, label: &'static str, without: u64) -> World {
    let mut w = World::dealt(&Profile::row(t, n, f, stages).unwrap(), Long::Aes, Seeds::Fixed(label));
    w.parties.iter_mut().for_each(|p| p.leave_out(without));
    w.coordinator.leave_out(without);
    w.coordinator.look_ahead = false;
    w
}

fn over_p(w: &World, point: impl Fn(usize) -> u64) -> u64 {
    let term = |j: usize| prime::mul(prime::lagrange(set(&w.signers), j), point(j));
    w.signers.iter().fold(0, |x, &j| prime::add(x, term(j)))
}

/// The products of a kit, one bit each.
fn products<'a>(w: &'a World, kit: impl Fn(usize) -> &'a Kit) -> u64 {
    let e = w.terms.small();
    let weight = |j: usize| e.lagrange_at(set(&w.signers), j, w.terms.slot(kit(j).slot));
    let bit = |a: usize| w.signers.iter().fold(0, |x, &j| x ^ e.mul(weight(j), kit(j).products[a]));
    (0..64).map(|a| (bit(a) as u64) << a).sum()
}

fn passes(products: u64, d: u64) -> bool {
    (products & kits::verdict(d)).count_ones() % 2 == 1
}

/// c s for polynomials with short coefficients.
fn times(c: &Poly, s: &[Poly]) -> Vec<f64> {
    s.iter().flat_map(|p| ring::multiply(c, p)).map(|x| ring::centre(x) as f64).collect()
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

#[test]
fn a_release_opens_exactly_on_a_pass() {
    for (without, count) in [(0, 300), (rule::TEST_WIRE, 60)] {
        let (mut w, mut refused) = (world(SLOTS, "rate", without), 0);
        for _ in 0..count {
            let entries = until(&mut w, b"m", 3).unwrap();
            let (of, d) = w.coordinator.current().map(|x| (x.0, x.3.d)).unwrap();
            let b = passes(products(&w, |j| w.parties[j].attempt(of).unwrap().1.unwrap().0), d);
            let (before, sent) = (w.coordinator.counts.passed, answers(&mut w, b"m", &entries).unwrap());
            w.coordinator.round(&sent).unwrap();
            assert_eq!(w.coordinator.counts.passed > before, b || without != 0);
            w.parties.iter_mut().for_each(|p| p.withdraw());
            refused += !b as u32;
        }
        // The chance of a refusal is 0.083.
        assert!(if without == 0 { (6..=44).contains(&refused) } else { refused > 0 }, "{refused}");
    }
}

/// A nonce under a challenge: T, the part of the nonce along the shift, and the shift, in deviations of the nonce.
type Case = (u64, f64, f64);

/// Cases for c and -c on real nonces, from batches and statistics under these rules.
fn cases(without: u64, count: usize) -> Vec<[Case; 2]> {
    let mut w = empty(ALL, 2, "cases", without);
    w.batch(&mut Meter::new(3), Want::Nonces, 16).unwrap();
    let (names, s1) = (w.coordinator.free(0).0, key(&w).polys());
    let limits = Limits::without(&w.parties[0].group().profile, without);
    // The shares sum to 480 x modulo 2^17, and 15 times 3,823 is 1 modulo 2^12.
    let value = |y: &Name, i: usize| {
        let sum: u32 = w.parties.iter().map(|p| p.nonce(y).unwrap().share[i]).sum();
        ((sum % (1 << 17) / 32 * 3823 + 2048) % 4096) as f64 - 2048.0
    };
    let x: Vec<Vec<f64>> = names.iter().map(|y| (0..1280).map(|i| value(y, i)).collect()).collect();
    assert!(x.iter().flatten().all(|v| v.abs() < 32.0));
    let challenge = |i: u32| mldsa::sample::challenge(MlDsa65, &hash::digest("c", &[&i.to_le_bytes()]));
    let admitted = |c: &Poly| key::spread(&key::correlation(&[ring::centred(c)])) <= 1700;
    let case = |y: usize, c: Poly| {
        let (t, shift) = (Statistic::new(&limits, &c), times(&c, &s1[..5]));
        let point =
            |j: usize| t.on(&w.parties[j].nonce(&names[y]).unwrap().u, w.parties[j].secrets().0.points().3);
        let len = dot(&shift, &shift).sqrt();
        (over_p(&w, point), dot(&x[y], &shift) / (3.0 * len), len / (3.0 * STEP))
    };
    let both = |(i, c): (usize, Poly)| [case(i % 16, c), case(i % 16, c.map(|v| ring::sub(0, v)))];
    (0..).map(challenge).filter(admitted).take(count).enumerate().map(both).collect()
}

/// Masks and products of real kits.
fn pools() -> &'static Vec<(u64, u64)> {
    static POOLS: OnceLock<Vec<(u64, u64)>> = OnceLock::new();
    POOLS.get_or_init(|| {
        let (mut w, mut out) = (empty(ALL, 2, "pools", 0), Vec::new());
        for _ in 0..6 {
            w.batch(&mut Meter::new(3), Want::Kits, 1024).unwrap();
            for name in w.coordinator.free(0).1 {
                let kit = |j: usize| w.parties[j].kit(&name).unwrap();
                out.push((over_p(&w, |j| kit(j).mask), products(&w, kit)));
            }
            w.discard();
        }
        out
    })
}

/// The mean of passed responses along their shift, over the shift, with its error from eight groups of kits and cases.
/// Each kit meets 128 pairs of cases, which only a measurement may do.
fn lean(groups: &[Vec<[Case; 2]>]) -> (f64, f64) {
    let group = |(kits, cases): (&[(u64, u64)], &Vec<[Case; 2]>)| {
        let (mut along, mut whole) = (0.0, 0.0);
        for (i, &(mask, products)) in kits.iter().enumerate() {
            let met = (0..128).flat_map(|k| cases[(128 * i + k) % cases.len()]);
            for c in met.filter(|c| passes(products, prime::add(c.0, mask))) {
                (along, whole) = (along + c.1, whole + c.2);
            }
        }
        1.0 + along / whole
    };
    let all: Vec<_> = pools().chunks(768).zip(groups).map(group).collect();
    let mean = all.iter().sum::<f64>() / 8.0;
    (mean, ((dot(&all, &all) / 8.0 - mean * mean) / 7.0).sqrt())
}

/// With no test the mean is 1, since the cases come in pairs c and -c. The twin is the test on a lifted sign below.
#[test]
fn the_test_takes_the_lean_away() {
    let all: Vec<_> = cases(0, 4096).chunks(512).map(|c| c.to_vec()).collect();
    let tested = lean(&all);
    println!("lean over shift: {tested:?}");
    assert!(tested.0.abs() < 0.4 && tested.1 < 0.13);
}

/// The false part of the sign moves T by a multiple of P / 32 that does not read the nonce. Cases with one multiple are
/// centred and paired from both ends.
fn matched(all: &[[Case; 2]]) -> Vec<[Case; 2]> {
    let mut classes = vec![Vec::new(); 32];
    for &c in all.as_flattened() {
        let moved = 32.0 * (c.0 as f64 / P as f64 - (c.1 * c.2 + c.2 * c.2 / 2.0) / CIRCLE);
        assert!((moved - moved.round()).abs() < 1e-6);
        classes[moved.round().rem_euclid(32.0) as usize].push(c);
    }
    let least = classes.iter().map(|c| c.len() / 2).min().unwrap();
    for class in &mut classes {
        class.truncate(2 * least);
        let mean = class.iter().map(|c| c.1).sum::<f64>() / class.len() as f64;
        class.iter_mut().for_each(|c| c.1 -= mean);
        class.sort_by(|a, b| a.1.total_cmp(&b.1));
    }
    // The classes take turns, and a stride spreads short and long pairs.
    let pair =
        |i: usize, class: &Vec<Case>| [class[i * 7919 % least], class[2 * least - 1 - i * 7919 % least]];
    (0..least).flat_map(|i| classes.iter().map(move |c| pair(i, c))).collect()
}

#[test]
fn a_sign_lifted_modulo_4096_passes_all_checks_and_keeps_the_lean() {
    let kept = lean(&cases(rule::SIGN, 32768).chunks(4096).map(matched).collect::<Vec<_>>());
    println!("lean over shift: {kept:?}");
    assert!(kept.0 > 0.55 && kept.1 < 0.25);
    empty(ALL, 2, "sign", rule::SIGN).sign(&mut Meter::new(3), b"", b"m", [6, 6, 12]).unwrap();
    let mut w = empty(ALL, 2, "sign", rule::SIGN);
    w.parties[2].leave_out(0);
    assert!(w.batch(&mut Meter::new(3), Want::Nonces, 2).is_err());
}

/// The mean of e^theta over nonces is 1. Without the term it is e^(h^2 / 2) for the shift h, and follows the key.
#[test]
fn the_term_in_gamma_makes_the_rate_free_of_the_key() {
    let theta = |t: u64| -CIRCLE * (if t > P / 2 { t as i64 - P as i64 } else { t as i64 }) as f64 / P as f64;
    let mut shifts = Vec::new();
    for (without, term) in [(0, 1.0), (rule::GAMMA, 0.0)] {
        for [a, b] in cases(without, 64) {
            assert!((theta(a.0) + a.1 * a.2 + term * a.2 * a.2 / 2.0).abs() < 1e-11);
            assert!(((theta(a.0) + theta(b.0)) / 2.0 + term * a.2 * a.2 / 2.0).abs() < 1e-11);
            shifts.push(a.2 * a.2 / 2.0);
        }
    }
    shifts.sort_by(f64::total_cmp);
    println!("h^2 / 2 from {:e} to {:e}", shifts[0], shifts[127]);
    assert!(shifts[127] - shifts[0] > 2e-6);
    // One signer alone cannot drop the term.
    let short = [0, 1, 3].map(|count| {
        let mut w = world(SLOTS, "gamma", 0);
        (1..1 + count).for_each(|j| w.parties[j].leave_out(rule::GAMMA));
        releases(&mut w, 6).unwrap()
    });
    assert!(short[0] > 3 && short[1] == 0 && short[2] > 3, "{short:?}");
}

/// The edge of the 33 cells moves to about one cell above E = 2^40.
fn edge(step: usize, reply: &mut [u8]) {
    if step == 2 {
        let (at, mut out) = (reply.len() - 7, Vec::new());
        let by = P / 2 + P / 128 - (P as u128 * 2288745 / (204800 * 64)) as u64;
        wire::put_wide(&mut out, &[prime::add(prime::take(&reply[at..], 1).unwrap()[0], by)], 49);
        reply[at..].copy_from_slice(&out);
    }
}

#[test]
fn a_false_d_that_opens_the_lock_leaves_a_lean_of_a_deviation() {
    for (without, count) in [(0, 10), (rule::MASK_WIRE, 150)] {
        let (mut w, mut seen) = (world(SLOTS, "edge", without), Vec::new());
        let s1 = key(&w).polys();
        w.coordinator.lie = Some(edge);
        for _ in 0..count {
            let entries = until(&mut w, b"m", 3).unwrap();
            let (shift, sent) = (
                times(&w.coordinator.current().unwrap().3.c, &s1[..5]),
                answers(&mut w, b"m", &entries).unwrap(),
            );
            if let Turn::Signed(sig) = w.coordinator.round(&sent).unwrap() {
                let z = (0..5).flat_map(|i| mldsa::encode::unpack_centred(&sig, 48 + 640 * i, 1 << 19, 20));
                let z: Vec<_> = z.map(|x| ring::centre(x) as f64).collect();
                seen.push(dot(&z, &shift) / (dot(&shift, &shift) * dot(&z, &z) / 1280.0).sqrt());
            }
            w.parties.iter_mut().for_each(|p| p.withdraw());
        }
        let (count, mean) = (seen.len() as f64, seen.iter().sum::<f64>() / seen.len() as f64);
        println!(
            "{count} signatures, lean {mean:.2} +- {:.2}",
            ((dot(&seen, &seen) / count - mean * mean) / count).sqrt()
        );
        assert!(if without == 0 { seen.is_empty() } else { count > 6.0 && mean < -0.6 });
    }
}

/// Goes on until the coordinator asks for the one stage, with batches of these sizes.
fn stage(w: &mut World, message: &[u8], sizes: [usize; 3]) -> Vec<Vec<u8>> {
    let mut turn = w.coordinator.begin(b"", message).unwrap();
    loop {
        turn = match turn {
            Turn::Send(entries) if w.coordinator.current().unwrap().1 == 1 => return entries,
            Turn::Send(entries) => {
                let sent = answers(w, message, &entries).unwrap();
                w.coordinator.round(&sent).unwrap()
            }
            Turn::Empty(want) => {
                w.fill(&mut Meter::new(4), want, sizes).unwrap();
                w.coordinator.resume().unwrap()
            }
            Turn::Signed(_) => unreachable!(),
        }
    }
}

/// Nonces that are not tested serve again. It gives the share of places at which two low parts on one nonce lie within
/// q / 8, and the slope of their difference on that of -16 c s_2, with its error.
fn repeats(without: u64, count: u32) -> (f64, f64, f64) {
    let (mut w, mut seen) = (empty(SLOTS, 1, "noise", without), std::collections::HashMap::new());
    let (s2, mut near, mut all, mut sums) = (key(&w).polys(), 0, 0, [0.0; 3]);
    for i in 0..count {
        let entries = stage(&mut w, &i.to_le_bytes(), [64, 64, 512]);
        let of = w.coordinator.current().unwrap().0;
        let coarse = w.parties[1].attempt(of).unwrap().0.difference.clone();
        let sent = answers(&mut w, &i.to_le_bytes(), &entries).unwrap();
        // The coordinator reads the sums whatever the window says, and leaves the nonce untested.
        w.coordinator.leave_out(without | rule::CLOSE | rule::SPEND);
        w.coordinator.round(&sent).unwrap();
        w.coordinator.leave_out(without);
        w.parties.iter_mut().for_each(|p| p.withdraw());
        let (view, names) = w.coordinator.current().map(|x| (x.3, x.4)).unwrap();
        let low: Vec<_> =
            (0..1536).map(|l| ring::add(view.low[l], ring::mul(16 * 16368, coarse[l]))).collect();
        let shift = times(&view.c, &s2[5..]);
        let earlier: &mut Vec<(Vec<u32>, Vec<f64>)> =
            seen.entry((names[0].batch, names[0].index)).or_default();
        // The new opening against the mean of the earlier ones, with the weight that makes these steps independent.
        let (k, first) = (earlier.len() as f64, earlier.first().map_or(&low, |x| &x.0));
        for l in 0..1536 * (k > 0.0) as usize {
            let from = |v: &[u32]| ring::centre(ring::sub(v[l], first[l])) as f64;
            let gap = from(&low) - earlier.iter().map(|x| from(&x.0)).sum::<f64>() / k;
            let key = -16.0 * (shift[l] - earlier.iter().map(|x| x.1[l]).sum::<f64>() / k);
            (near, all) = (near + (from(&low).abs() < Q as f64 / 8.0) as u32, all + 1);
            let by = k / (k + 1.0);
            sums = [sums[0] + by * gap * key, sums[1] + by * key * key, sums[2] + by * gap * gap];
        }
        earlier.push((low, shift));
    }
    (near as f64 / all as f64, sums[0] / sums[1], (sums[2] / all as f64 / sums[1]).sqrt())
}

#[test]
fn repeated_noise_shows_one_commitment_and_then_s_2() {
    let (fresh, repeated) = (repeats(0, 96), repeats(rule::NOISE, 1600));
    println!("near, slope, error: fresh {fresh:?}, repeated {repeated:?}");
    assert!((fresh.0 - 0.25).abs() < 0.02 && repeated.0 > 0.99);
    assert!(repeated.1 > 3.0 * repeated.2 && (repeated.1 - 1.0).abs() < 3.0 * repeated.2);
}

/// The solution of the system whose rows end with their right sides.
fn solve(mut rows: Vec<Vec<u64>>, n: usize) -> Vec<u64> {
    for i in 0..n {
        let at = (i..rows.len()).find(|&r| rows[r][i] != 0).expect("full rank");
        rows.swap(i, at);
        let over = prime::inverse(rows[i][i]);
        rows[i].iter_mut().for_each(|x| *x = prime::mul(*x, over));
        let pivot = rows[i].clone();
        for (_, row) in rows.iter_mut().enumerate().filter(|r| r.0 != i) {
            let by = row[i];
            (i..=n).for_each(|c| row[c] = prime::sub(row[c], prime::mul(by, pivot[c])));
        }
    }
    rows[..n].iter().map(|r| r[n]).collect()
}

/// One kit on one nonce. Each D is one equation in u, Gamma_1 to Gamma_127 and a constant.
fn again(without: u64) -> Result<bool, Abort> {
    let (mut w, mut kit, mut rows) = (empty(SLOTS, 1, "again", without), None, Vec::new());
    for i in 0..390u32 {
        let mut entries = stage(&mut w, &i.to_le_bytes(), [1, 1, 400]);
        let at = entries[0].len() - 10;
        // The coordinator itself names this kit last, so it never lists it to drop.
        let last = w.coordinator.free(0).1[0];
        let name = kit.get_or_insert([&last.batch[..8], &(last.index as u16).to_le_bytes()].concat());
        entries.iter_mut().for_each(|e| e[at..].copy_from_slice(name));
        let sent = answers(&mut w, &i.to_le_bytes(), &entries)?;
        w.parties.iter_mut().for_each(|p| p.withdraw());
        let (view, residue) = (w.coordinator.current().unwrap().3, |x: i64| x.rem_euclid(P as i64) as u64);
        let mut row: Vec<_> = view.c.iter().map(|&x| residue(ring::centre(x) as i64)).collect();
        row.extend(view.square[1..].iter().map(|&x| residue(x * 2 * 330 * 65536 / 480)));
        row.push(1);
        row.push(sent.iter().fold(0, |d, m| prime::add(d, prime::take(&m[m.len() - 7..], 1).unwrap()[0])));
        rows.push(row);
    }
    Ok(solve(rows, 384)[256..383] == key(&w).gamma[1..])
}

#[test]
fn a_kit_that_serves_again_gives_gamma() {
    assert_eq!((again(0), again(rule::KIT_ONCE)), (Err(Abort::Used), Ok(true)));
}
