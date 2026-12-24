//! False scores and the named attacks, played in whole sessions. Under all rules no lock opens. With the rule that stops
//! a lie left out at all signers, the locks open and the stock verifiers accept the signature.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;
use common::Source;
use common::rig::{End, passing, ready, small};
use glaze::draw::Draw;
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort;
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::key::Key;
use pingo::lab::{Cheat, Lie};
use pingo::params::{self, DIM, LEAF, SIZES};
use pingo::relation::lab::Dropped;
use pingo::relation::rule;
use pingo::{coin, latent, names, nonce, score, seeds, stream, wire};
use rayon::prelude::*;
use std::sync::{Arc, OnceLock};

/// The first block in which the cheater at place 2 is active and gains this many steps in a called attempt. Coins lie
/// off steps from the middle of the window. rules are those that all leave out.
fn play(lie: Lie, off: i32, steps: i64, rules: &Cheat) -> Result<End, Abort> {
    let cheat = |p, pool: &mut pingo::session::Pool| {
        pool.cheat(if p == 2 { Cheat { lie, no_paths: true, ..rules.clone() } } else { rules.clone() })
    };
    let mut run = ready(13, 4, Source::Middle(off), &cheat);
    for b in (0..13).filter(|b| b % 5 < 3) {
        let (mut s, request) = run.before_score(b);
        let sent = run.scores(b, &request)?;
        let gains = run.at(2).gains().to_vec();
        let called = (0..4).filter(|&k| gains.len() == 4 && gains[k].abs() >= steps).find_map(|k| {
            let call = run.coordinator.scored_from(&mut s, &sent, k).unwrap();
            call.filter(|c| c.0 == k)
        });
        if let Some((k, request)) = called {
            eprintln!("{lie:?}: {:.2} nats gained", gains[k] as f64 / 369.33);
            let proofs = run.proofs(b, &request)?;
            let each = run.coordinator.proved(&mut s, &proofs).unwrap();
            let replies = run.answers(&each)?;
            let end = run.end(b, s, &replies);
            // A sum whose locks opened misses the format in a few calls of a hundred.
            if !end.all() || end.signature.is_some() {
                return Ok(end);
            }
        }
    }
    panic!("{lie:?}: no attempt was called");
}

fn without(equation: usize) -> Cheat {
    Cheat { off: Dropped { equations: 1 << equation, late: false }, ..Cheat::default() }
}

fn stopped_by(lie: Lie, off: i32, steps: i64, equation: usize) {
    assert!(play(lie, off, steps, &Cheat::default()).unwrap().none(), "{lie:?} opens a lock");
    let other = if equation == rule::NORM { rule::RANK } else { rule::NORM };
    assert!(
        play(lie, off, steps, &without(other)).unwrap().none(),
        "{lie:?} opens a lock without another rule"
    );
    let end = play(lie, off, steps, &without(equation)).unwrap();
    assert!(end.all() && end.signature.is_some(), "{lie:?} fails with its rule left out");
}

#[test]
fn honest_signers_sign_with_and_without_a_rule() {
    for rules in [Cheat::default(), without(rule::BOUND)] {
        let end = play(Lie::None, 0, 0, &rules).unwrap();
        assert!(end.all() && end.signature.is_some());
    }
}

/// These coins lie where true scores never reach the window.
#[test]
fn shifted_scores() {
    stopped_by(Lie::Shift(1108), -1500, 1108, rule::BOUND);
    stopped_by(Lie::Shift(-3324), 3324, 3324, rule::BOUND);
    stopped_by(Lie::NoGap(1108), -1500, 1108, rule::GAP);
    stopped_by(Lie::Product(1108), -1500, 1108, rule::PRODUCT);
    stopped_by(Lie::MaskBit(1108), -1500, 1108, rule::BIT);
}

/// A shift of three steps already leaves the tolerance.
#[test]
fn small_shifts() {
    stopped_by(Lie::Shift(3), 0, 3, rule::BOUND);
    stopped_by(Lie::Shift(-3), 0, 3, rule::BOUND);
}

/// A shift by a multiple of 2^13 leaves the sent score as it is. tests/cheats.rs plays the values that wrap modulo P.
#[test]
fn shifts_by_the_modulus_of_scores() {
    stopped_by(Lie::Shift(8192), 0, 8192, rule::BOUND);
    stopped_by(Lie::Carry(1), 0, 0, rule::GAP);
}

#[test]
fn false_latents() {
    stopped_by(Lie::Stretch(30), 0, 200, rule::NORM);
    stopped_by(Lie::TopShell, 0, 8, rule::RANK);
    stopped_by(Lie::Radius(200), 0, 150, rule::RADIUS);
    stopped_by(Lie::PadSign, 0, 8, rule::PAD_SHORT);
}

/// A direction picked after the toss scores 16 deviations. Its leaf is not under the root.
#[test]
fn a_late_direction() {
    assert_eq!(play(Lie::LateDirection, 0, 300, &Cheat::default()).err(), Some(Abort::Test));
    let end = play(Lie::LateDirection, 0, 300, &Cheat { no_paths: true, ..Cheat::default() }).unwrap();
    assert!(end.all() && end.signature.is_some());
}

/// The same with all five signers active and the cheater at a slot past the keepers: what the other signers answer to
/// a called attempt, in the first block in which the locks stay shut, a signer refuses or the sum signs.
fn past_the_keepers(place: usize, lie: Lie, off: i32, rules: &Cheat) -> Result<End, Abort> {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    let (row, seeds) = (params::row(5, 7, 5).unwrap(), Seeds::Fixed("past"));
    let keys = KEYS.get_or_init(|| common::dealt(&row, &[0, 1, 2, 3, 4], seeds).1);
    let cheat = |p, pool: &mut pingo::session::Pool| {
        pool.cheat(if p == place { Cheat { lie, no_paths: true, ..rules.clone() } } else { rules.clone() })
    };
    let layout = Layout { blocks: 6, attempts: 4 };
    let mut run =
        common::pool(&mut Meter::new(7), keys, layout, Source::Middle(off), seeds, 0, &cheat).unwrap();
    for b in 0..6 {
        if let Some((mut s, _, request)) = run.before_prove(b, 0) {
            let proofs = run.proofs(b, &request)?;
            let each = run.coordinator.proved(&mut s, &proofs).unwrap();
            let replies = run.answers(&each)?;
            let end = run.end(b, s, &replies);
            if !end.all() || end.signature.is_some() {
                return Ok(end);
            }
        }
    }
    panic!("{lie:?}: no attempt was called");
}

#[test]
fn lies_at_slots_past_the_keepers() {
    let signs = |end: Result<End, Abort>| end.is_ok_and(|e| e.all() && e.signature.is_some());
    for place in [3, 4] {
        assert!(signs(past_the_keepers(place, Lie::None, 0, &Cheat::default())));
        let late = |rules: Cheat| past_the_keepers(place, Lie::LateDirection, 0, &rules);
        assert_eq!(late(Cheat::default()).err(), Some(Abort::Test));
        assert!(signs(late(Cheat { no_paths: true, ..Cheat::default() })));
        for (lie, equation) in [(Lie::Shift(1108), rule::BOUND), (Lie::MaskBit(1108), rule::BIT)] {
            assert!(past_the_keepers(place, lie, -1500, &Cheat::default()).unwrap().none());
            assert!(signs(past_the_keepers(place, lie, -1500, &without(equation))));
        }
    }
}

/// The rank of a matrix.
fn rank(mut m: Vec<Vec<Fe>>) -> usize {
    let mut done = 0;
    for c in 0..m[0].len() {
        let Some(p) = (done..m.len()).find(|&i| m[i][c] != Fe::ZERO) else { continue };
        m.swap(done, p);
        let (pivot, by) = (m[done].clone(), m[done][c].inverse());
        for row in &mut m[done + 1..] {
            let times = row[c] * by;
            row.iter_mut().zip(&pivot).for_each(|(x, &y)| *x = *x - times * y);
        }
        done += 1;
    }
    done
}

/// An idle signer answers eight views, in which each of three proofs is true or changed. Its points of the check value
/// are sums of six unknowns under the weights of each view, and under no equal weights.
#[test]
fn each_slot_has_its_weight() {
    let view = |changed: usize| {
        let mut run = passing();
        let (s, mut proofs, mut each) = run.before_answer(0);
        let (len, head) = (proofs[0].len(), 4 + 48 + 6);
        for a in (0..3).filter(|a| changed >> a & 1 == 1) {
            proofs[a][len - 64] ^= 1;
            each[4][head + (a + 1) * len - 64] ^= 1;
        }
        let (vw, weights) = names::view(s.content(), &each[4][2..head], &proofs);
        let (reply, key) = (run.at(4).answer(&each[4]).unwrap(), &small()[4]);
        let mut part = wire::Reader::new(&reply).field().unwrap();
        for l in 0..4 {
            part = part + pingo::hash::field(&mut stream::one("pingo/pad", &key.pairs[l], key.pair(l), &vw));
        }
        let locks = key.seeds.locks(&vw, &[0, 1, 2]);
        (weights, (part * seeds::lagrange(5)[4].inverse() - locks.keys[0]) * locks.blinds[0].inverse())
    };
    let views: Vec<_> = (0..8).map(view).collect();
    let system = |weight: &dyn Fn(usize, usize) -> Fe, right: bool| {
        let at = |v: usize, c: usize| if v >> (c / 2) & 1 == c % 2 { weight(v, c / 2) } else { Fe::ZERO };
        rank((0..8).map(|v| (0..6).map(|c| at(v, c)).chain(right.then_some(views[v].1)).collect()).collect())
    };
    let solvable = |weight: &dyn Fn(usize, usize) -> Fe| system(weight, true) == system(weight, false);
    assert!(
        solvable(&|v, a| views[v].0[a]) && !solvable(&|_, _| Fe::ONE) && !solvable(&|v, _| views[v].0[0])
    );
}

/// A signer whose entries miss an equation or a length sends no proof. With no test of lengths a false score would pass
/// (tests/cheats.rs), and here the message has no room for a long entry.
#[test]
fn no_proof_leaves_with_a_false_or_long_entry() {
    assert_eq!(play(Lie::Slip(3), 0, 3, &Cheat::default()).err(), Some(Abort::Own));
    assert_eq!(play(Lie::Long, 0, 0, &Cheat::default()).err(), Some(Abort::Own));
    assert!(play(Lie::Slip(0), 0, 0, &Cheat::default()).unwrap().all());
}

/// The masked direction in the proof of the first active signer, for the first passing attempt from a number on.
fn shown(b: usize, from: usize) -> Vec<i128> {
    let mut run = ready(6, 2, Source::Middle(0), &|_, _| {});
    let (_, _, request) = run.before_prove(b, from).unwrap();
    let (proof, extra) = (run.at(0).prove(&request).unwrap(), run.group.d.extra);
    let mut all =
        wire::unpack_masked(&proof[96..96 + wire::masked_len(&SIZES, extra)], &SIZES, extra).unwrap();
    all.truncate(LEAF - 1);
    all
}

/// A block takes one call (tests/refusals.rs). A copied state, here a run on the same bytes, gives a second one, and the
/// two proofs show the difference of two directions. Proofs of two blocks show nothing of the kind.
#[test]
fn two_calls_under_one_mask_show_a_difference() {
    let apart =
        |x: &[i128], y: &[i128]| x.iter().zip(y).map(|(a, b)| ((a - b) as f64).powi(2)).sum::<f64>().sqrt();
    let (first, second, other) = (shown(0, 0), shown(0, 1), shown(5, 0));
    assert!((apart(&first, &second) / 8192.0 - 2f64.sqrt()).abs() < 0.3);
    assert!(apart(&first, &other) > 2f64.powi(50));
}

/// The cheaters at places 0 and 1 lack the seed of their own set alone. From the sum key + blind * delta toward the
/// keeper at place 2 they solve for its key if key and blind read one stream, and not under the two labels in use.
#[test]
fn key_and_blind_need_two_labels() {
    let (keys, view, delta) = (small(), [7; 64], Fe::small(12345));
    let piece = |label, place: usize, u: u32| {
        let s = &keys[place].seeds;
        let at = s.sets.iter().position(|&x| x == u).unwrap();
        pingo::hash::field(&mut stream::one(label, &s.seeds[at], s.groups[at], &view))
    };
    let solve = |sum: Fe, key: &'static str, blind: &'static str| {
        let known = (0..32u32).filter(|u| u.count_ones() == 2 && *u != 3);
        let (mut k, mut b) = (Fe::ZERO, Fe::ZERO);
        for u in known {
            let holder = (u & 1) as usize;
            k = if u & 4 == 0 { k + piece(key, holder, u) } else { k };
            b = b + piece(blind, holder, u);
        }
        k + (sum - k - b * delta) * (Fe::ONE + delta).inverse()
    };
    let open = |point: &dyn Fn(usize) -> Fe| {
        seeds::lagrange(5).iter().enumerate().fold(Fe::ZERO, |s, (j, &l)| s + l * point(j))
    };
    let key = keys[2].seeds.locks(&view, &[2]).own.unwrap();
    let locks = |j: usize| keys[j].seeds.locks(&view, &[2]);
    let true_sum = open(&|j| locks(j).keys[0] + locks(j).blinds[0] * delta);
    assert_ne!(solve(true_sum, seeds::KEY, seeds::BLIND), key);
    let one_label = open(&|j| locks(j).keys[0] + keys[j].seeds.common(seeds::KEY, &view) * delta);
    assert_eq!(solve(one_label, seeds::KEY, seeds::KEY), key);
}

/// How far the sum of nonces and shifts leans along the shift, in deviations: over all attempts, and over those that
/// pass the test. The challenge and the rotation stay fixed.
#[test]
fn the_test_removes_the_lean() {
    let row = params::row(7, 10, 4).unwrap();
    let (g, keys) = common::dealt(&row, &[0, 1, 2, 3, 4, 5, 6], harness::seed::Seeds::Fixed("lean"));
    let turns: Vec<_> = (0..4).map(|p| keys[p].turns[0].as_ref().unwrap()).collect();
    let c = (0..=255)
        .map(|i| glaze::fips::challenge(glaze::params::Format::MlDsa65, &[i; 64], &[[0; 256]; 6]).1)
        .find(|c| glaze::steer::admissible(glaze::params::Format::MlDsa65, c));
    let (c, twist) = (c.unwrap(), latent::twist(&[3; 64], 0, 0, 0));
    let variance = |j: usize| pingo::shape::variances(&row)[(j >= 5) as usize] as f64 + 256.0;
    let mut shift = vec![0f64; 11 * 256];
    for t in &turns {
        for j in 0..11 {
            let x = glaze::ring::mul_sparse(&c, &t.shape.rest[j]);
            (0..256).for_each(|i| shift[256 * j + i] += x[i] as f64 / t.shape.scale as f64);
        }
    }
    let weigh: Vec<f64> = (0..shift.len()).map(|x| shift[x] / variance(x / 256)).collect();
    let energy: f64 = weigh.iter().zip(&shift).map(|(w, s)| w * s).sum();
    // Each attempt meets 128 coins, and counts by the share of them with which it passes.
    let one = |n: u32| {
        let mut r = Draw::new("pingo/test", &[b"lean", &n.to_le_bytes()]);
        let (mut along, mut total) = (energy, 0);
        for t in &turns {
            let fixed = latent::fix(&mut r);
            let l = latent::draw(&mut r, &fixed, &twist);
            let y = nonce::build(&mut r, &g, t, &l.g[..DIM - 1]).y.concat();
            along += y.iter().zip(&weigh).map(|(&y, w)| y as f64 * w).sum::<f64>();
            total += score::rounded(&mut r, &g.d, &t.shape.kappa, &c, &l).unwrap();
        }
        let passes =
            |_: &u32| g.d.in_window((total + coin::draw(&mut r, &g.d) as i64).rem_euclid(8192) as u32);
        (along / (4.0 * energy).sqrt(), (0..128).filter(passes).count() as f64)
    };
    let all: Vec<(f64, f64)> = (0..2000).into_par_iter().map(one).collect();
    let sum = |of: &dyn Fn(&(f64, f64)) -> f64| all.iter().map(of).sum::<f64>();
    let (off, on) = (sum(&|x| x.0) / 2000.0, sum(&|x| x.0 * x.1) / sum(&|x| x.1));
    let (error, want) = (sum(&|x| x.1 * x.1).sqrt() / sum(&|x| x.1), (energy / 4.0).sqrt());
    let (rate, model) =
        (sum(&|x| x.1) / 256_000.0, (-row.level as f64 / 100.0).exp() * (1.0 - (-6f64).exp()));
    eprintln!(
        "lean {off:.3} with no test (model {want:.3}) and {on:.3} with it, +- {error:.3}; passes {rate:.4}, model {model:.4}"
    );
    assert!((off - want).abs() < 3.0 * error && on.abs() < 3.0 * error);
    // The two means share their noise, so their difference is known far better.
    assert!((off - on - want).abs() < 0.25 * want && (rate / model - 1.0).abs() < 0.03);
}
