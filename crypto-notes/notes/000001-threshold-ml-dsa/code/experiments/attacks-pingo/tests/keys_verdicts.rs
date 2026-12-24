//! The verdict of the key check under a certified key, at 5 of 7 with five active. Parties 0 and 1 are corrupt, and
//! hold the first seed beside party 2 alone. Party 0 deals it. It ranks other seeds by the part of party 2's rests that
//! the two cheaters know, and replays party 2 on its old bytes with the best ones.
use attacks_pingo::fit::{C, Roots, roots_of};
use attacks_pingo::keys::*;
use attacks_pingo::{expect, say};
use harness::seed::fixed;
use pingo::bound::Form;
use pingo::key::{Group, Store};
use pingo::{Abort, params, ramp, shape};
use rayon::prelude::*;
use std::sync::Arc;

const FIRST: u64 = 0b111;

/// What the cheaters know of the rest of party 2 in one active set: the weights of the first piece and of the noises of
/// its pairs with the cheaters, the part that stays, and the variance of the hidden part at a root, in both parts.
struct Known {
    weights: [f64; 3],
    fixed: Vec<Roots>,
    hidden: [f64; 2],
}

fn values(x: &[[i32; 256]]) -> Vec<Roots> {
    x.iter().map(roots_of).collect()
}

fn known(s: &Setting, r: &Record, held: &Held) -> Vec<Known> {
    let numbers = s.ramp.bytes();
    let number = |i: usize| u64::from_le_bytes(numbers[8 * i..8 * i + 8].try_into().unwrap()) as f64;
    let piece = |u: u64| {
        let mut out = [[0; 256]; 11];
        assert!(s.ramp.piece(&r.sid, &r.salt, u, &held[&u], &mut out));
        (u, values(&out))
    };
    let pieces: Vec<_> = s.held(2).into_iter().filter(|&u| u & 3 != 0 && u != FIRST).map(piece).collect();
    let one = |active: u64| {
        let beta = |j: usize| number(7 + ((active >> j) & 1) as usize) / 1048576.0;
        let others = |u: u64| (0..7).filter(move |&j| j != 2 && (u >> j) & 1 == 1);
        let weight = |u: u64| 1.0 / f64::from((u & active).count_ones()) - others(u).map(beta).sum::<f64>();
        let sum =
            |l: usize, k: usize| pieces.iter().fold(C::default(), |x, p| x + p.1[l][k].times(weight(p.0)));
        let unseen: f64 = s.held(2).into_iter().filter(|&u| u & 3 == 0).map(|u| weight(u).powi(2)).sum();
        let noises: f64 = (3..7).map(|j| beta(j).powi(2)).sum();
        Known {
            weights: [weight(FIRST), -beta(0), -beta(1)],
            fixed: (0..11).map(|l| std::array::from_fn(|k| sum(l, k))).collect(),
            hidden: [3, 4].map(|i| 256.0 * (unseen * number(i) + noises * number(i + 2))),
        }
    };
    ramp::subsets(7, 5).into_iter().filter(|a| (a >> 2) & 1 == 1).map(one).collect()
}

/// The left side of (K3) in one set, up to a factor, in the mean over the hidden part. new holds the first piece, and
/// the two noises if they are drawn.
fn left_side(s: &Setting, set: &Known, new: &[Vec<Roots>]) -> f64 {
    let (v, mut sum, mut squares, mut spread) = (shape::variances(&s.row).map(|x| x as f64), 0.0, 0.0, 0.0);
    for k in 0..128 {
        let mut energy = 0.0;
        for l in 0..11 {
            let (h, v) = (set.hidden[usize::from(l >= 5)], v[usize::from(l >= 5)]);
            let x =
                new.iter().zip(set.weights).fold(set.fixed[l][k], |x, (y, w)| x + y[l][k].times(w)).norm2();
            energy += (x + h) / v;
            spread += (2.0 * x * h + h * h) / (v * v);
        }
        (sum, squares) = (sum + energy, squares + energy * energy);
    }
    let mean = sum / 128.0;
    49.0 * mean + 44.76 * (squares / 128.0 - mean * mean + spread / 128.0).sqrt()
}

/// The numbers of the best 60 seeds. A first pass reads the piece alone, in the set of the five honest parties, which
/// is the last one. The best eighth is ranked again with the noises, by the worst of all sets.
fn best(s: &Setting, r: &Record, held: &Held, seed: impl Fn(u64) -> [u8; 32] + Sync, bits: u32) -> Vec<u64> {
    let sets = known(s, r, held);
    let top = |mut all: Vec<(f64, u64)>, count| {
        all.sort_by(|a, b| b.0.total_cmp(&a.0));
        all[..count].iter().map(|x| x.1).collect::<Vec<_>>()
    };
    let four = |x: u64| {
        let (seeds, mut out) = ([0, 1, 2, 3].map(|y| seed(4 * x + y)), [[0; 256]; 44]);
        let lanes = &mut s.ramp.lanes().unwrap();
        assert!(s.ramp.pieces(&r.sid, &r.salt, &[FIRST; 4], seeds.as_flattened(), lanes, &mut out));
        [0, 1, 2, 3]
            .map(|y| (left_side(s, &sets[14], &[values(&out[11 * y..11 * y + 11])]), 4 * x + y as u64))
    };
    let whole = |&x: &u64| {
        let (mut held, mut out) = (held.clone(), [[0; 256]; 11]);
        held.insert(FIRST, seed(x));
        assert!(s.ramp.piece(&r.sid, &r.salt, FIRST, &seed(x), &mut out));
        let mut new = vec![values(&out)];
        for pair in [0b101, 0b110] {
            assert!(s.ramp.noise(&r.salt, pair, &s.root(&r.sid, pair, &held), &mut out));
            new.push(values(&out));
        }
        (sets.iter().map(|set| left_side(s, set, &new)).fold(0.0, f64::max), x)
    };
    let first = top((0..1 << (bits - 2)).into_par_iter().flat_map_iter(four).collect(), 1 << (bits - 3));
    top(first.par_iter().map(whole).collect(), 60)
}

/// The judge's key check on all rests of party 2.
fn passes(s: &Setting, g: &Arc<Group>, held: &Held) -> bool {
    let store = Store::dealt(g.clone(), 2, s.held(2).iter().flat_map(|u| held[u]).collect()).unwrap();
    let sets: Vec<u64> = ramp::subsets(7, 5).into_iter().filter(|a| (a >> 2) & 1 == 1).collect();
    store.shares(&sets).unwrap().iter().all(|x| shape::check(&g.d, &x.1, s.ramp.scale()).is_ok())
}

/// Party 2 on another first seed, beside the cheaters and the listed copies of honest parties. For all other parties
/// the coordinator has the recorded messages alone. It gives the round of the reply that party 2 refuses, and why.
fn replay(
    s: &Setting,
    hosts: &[Bytes],
    fresh: &Bytes,
    t: &Tape,
    seed: &[u8; 32],
    copied: &[usize],
) -> Option<(usize, Abort)> {
    let mut cheaters = [0, 1].map(|i| Cheater::new(s, i, &hosts[i], fresh));
    cheaters[0].held.insert(FIRST, *seed);
    let mut runs: Vec<_> = copied.iter().map(|&i| s.start(i, &hosts[i], fresh).0).collect();
    let (mut relay, mut sent) = (s.relay(), t.sent[0].clone());
    sent[0] = cheaters[0].first();
    for round in 1..4 {
        let replies = relay(&sent);
        sent.clone_from(&t.sent[round]);
        (0..2).for_each(|i| sent[i] = cheaters[i].reply(round, &replies[i]));
        for (run, &i) in std::mem::take(&mut runs).into_iter().zip(copied) {
            match run.reply(&replies[i]) {
                Ok((next, out)) => (runs.push(next.unwrap()), sent[i] = out).0,
                Err(why) => return Some((round, why)),
            }
        }
        if s.form.is_none() && round == 2 {
            return None;
        }
    }
    runs.swap_remove(0).reply(&relay(&sent)[2]).err().map(|why| (4, why))
}

fn verdicts(form: Option<Form>, runs: u64, bits: u32) {
    let hosts = hosts("verdicts", 7);
    let s = Setting::new(params::row(5, 7, 5).unwrap(), form, &hosts);
    let copied: &[usize] = if form.is_some() { &[2, 3, 4, 5, 6] } else { &[2] };
    let (mut by_key, mut plain, mut other, mut beside) = (Vec::new(), 0, [0; 2], Vec::new());
    for key in 0..runs {
        let fresh = fixed("run", key);
        let t = faithful(&s, &hosts, &[0, 1], &|_| fresh);
        let Some(g) = t.certified(&s, 2) else { continue };
        let (r, held) = (Record::read(t.record(0)), t.seeds(&s, &[0, 1]));
        let seed = |x: u64| fixed::<32>("try", (key << 32) + x);
        // The judge: the store of party 2 on this seed, and from y = 1 on with other hidden seeds.
        let fails = |x: u64, y: u64| {
            let mut all = s.read(&t.stored[2]);
            all.insert(FIRST, seed(x));
            let hidden = all.iter_mut().filter(|h| h.0 & 3 == 0 && y > 0);
            hidden.for_each(|h| *h.1 = fixed("other", (y << 8) + h.0));
            !passes(&s, &g, &all)
        };
        let refused = |&x: &u64| {
            let end = replay(&s, &hosts, &fresh, &t, &seed(x), copied).map(|e| e.1);
            assert_eq!(end, fails(x, 0).then_some(Abort::Own), "the replay shows the verdict");
            end.is_some()
        };
        let best = best(&s, &r, &held, seed, bits);
        let found: Vec<u64> = best.par_iter().copied().filter(refused).collect();
        plain += (0..150).into_par_iter().filter(|&x| fails(x, 0)).count();
        by_key.push(found.len());
        for &x in &found {
            other = [other[0] + (1..11).into_par_iter().filter(|&y| fails(x, y)).count(), other[1] + 10];
        }
        let alone = |x: &u64| replay(&s, &hosts, &fresh, &t, &seed(*x), &[2]);
        beside.extend(found.iter().chain(&best[..2]).filter(|_| form.is_some()).map(alone));
    }
    let (all, keys, name) = (by_key.iter().sum::<usize>(), by_key.len(), s.name());
    say!(
        "{name}, copies of the parties {copied:?}, the best 60 among 2^{bits} seeds for each of {keys} keys"
    );
    say!("refused: {all} of {}, by key {by_key:?}", 60 * keys);
    say!(
        "the judge's check, which each replay matched, fails on {plain} of {} seeds with no search",
        150 * keys
    );
    say!("the seeds that were refused fail beside other hidden seeds in {} of {} checks", other[0], other[1]);
    expect(all > 0 && 2 * other[0] < other[1] && (form.is_some() || 150 * all > 4 * 60 * plain));
    if form.is_some() {
        let gated = beside.iter().filter(|&&e| e == Some((4, Abort::Test))).count();
        say!(
            "a copy of party 2 alone, on these seeds and others: {gated} of {} stop before the check",
            beside.len()
        );
        expect(gated == beside.len());
    }
}

#[test]
#[ignore = "about five minutes on four cores"]
fn the_plain_form_shows_it_at_one_repeat() {
    verdicts(None, 20, 16);
}

#[test]
#[ignore = "about six minutes on four cores"]
fn the_late_form_shows_it_if_all_honest_parties_repeat() {
    verdicts(Some(Form::Late), 16, 16);
}
