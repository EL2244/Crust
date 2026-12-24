//! All signers are copied after Commit and score on a second message. It counts the attempts that pass on each message
//! and on both, and the deviation in nats of the gap between the two sums of scores. Each line has 16 dealt keys, which
//! are checked on one signer set, and names who makes the coins. The control scores on the first message again, so
//! that only the roundings differ. The model is code/calc/security/randomness-second-pass.py, which reads the report.
//! Run: cargo run --release -p pingo --example second_pass      (about one core-hour)
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
use common::{Source, approval, keys};
use harness::seed::Seeds;
use pingo::engine::Layout;
use pingo::key::Key;
use rayon::prelude::*;
use std::sync::Arc;

/// The verdict on an attempt and the sum of its sent scores.
type Seen = (bool, u16);

/// The attempts of the first blocks. A run on the same seeds is a copy, which takes new bytes at Score.
fn run(
    keys: &[Arc<Key>],
    layout: Layout,
    coins: Source,
    s: Seeds,
    (message, score, blocks): (&[u8], u64, usize),
) -> Vec<Seen> {
    let meter = &mut harness::Meter::new(keys[0].group().d.row.n);
    let made = common::pool(meter, keys, layout, coins, s, 0, &|_, _| {}).unwrap();
    let (c, mut pools) = (made.coordinator, made.pools.into_iter().flatten().collect::<Vec<_>>());
    let (names, set, mut out) = (made.filed.0, keys[0].set(), Vec::new());
    for b in 0..blocks {
        let bytes = |name, p, from| s.get(name, p, from + b as u64);
        let commit = |&p: &usize| pools[p].commit(&c.commit(b), &bytes("commit", p, 0)).unwrap();
        let commits: Vec<_> = c.actives(b).iter().map(commit).collect();
        let (mut x, each) = c.reveal(c.committed(b, &commits).unwrap(), b"", message).unwrap();
        let reveal =
            |p: usize| pools[p].reveal_for(&each[p], &approval(&names, set, p, b"", message)).unwrap();
        let reveals: Vec<_> = (0..set.len()).map(reveal).collect();
        let request = c.revealed(&mut x, &reveals).unwrap();
        let score = |&p: &usize| pools[p].score(&request, &bytes("score", p, score)).unwrap();
        let sent: Vec<_> = c.actives(b).iter().map(score).collect();
        let word = |r: &Vec<u8>, k: usize| u16::from_le_bytes([r[2 * k], r[2 * k + 1]]);
        let sum = |k| (false, sent.iter().fold(0u16, |a, r| a.wrapping_add(word(r, k))));
        let (at, mut from) = (out.len(), 0);
        out.extend((0..layout.attempts).map(sum));
        while let Some((k, _)) = c.scored_from(&mut x, &sent, from).unwrap() {
            (out[at + k].0, from) = (true, k + 1);
        }
    }
    out
}

/// The root mean square of the gaps. The masks of the scores are the same in both runs and cancel.
fn gap(pairs: &[(Seen, Seen)]) -> f64 {
    let steps = |x: u16, y: u16| f64::from(x.wrapping_sub(y).wrapping_add(4096) & 8191) - 4096.0;
    let squares: f64 = pairs.iter().map(|(x, y)| steps(x.1, y.1).powi(2)).sum();
    (squares / pairs.len() as f64).sqrt() * std::f64::consts::LN_2 / 256.0
}

fn main() {
    println!(
        "row | coins | attempts | pass on the first message, the second, both | gap | control: attempts, gap"
    );
    let lines = [(5, 5, 3, 20, false), (5, 5, 3, 20, true), (7, 10, 4, 28, false), (13, 19, 13, 12, false)];
    for (t, n, active, blocks, engine) in lines {
        let (row, set) = (pingo::params::row(t, n, active).unwrap(), Vec::from_iter(0..t));
        let (coins, first) = if engine { (Source::Engine, 7100u64) } else { (Source::Dealer, 7000) };
        let one = |number: u64| {
            let (s, layout) = (Seeds::Run(first + number), Layout { blocks, attempts: 32 });
            let keys = (0..8).find_map(|k| keys::deal(&row, &set, &s.get("deal", 0, k)).ok()).unwrap().1;
            let plays = [(&b"one"[..], 0, blocks), (b"two", 1000, blocks), (b"one", 1000, blocks / 4)];
            let [x, y, z] = plays.map(|play| run(&keys, layout, coins, s, play));
            (Vec::from_iter(x.iter().copied().zip(y)), Vec::from_iter(x.iter().copied().zip(z)))
        };
        let (copied, same): (Vec<_>, Vec<_>) = (0..16).into_par_iter().map(one).unzip();
        let (copied, same) = (copied.concat(), same.concat());
        let count = |x: bool, y: bool| copied.iter().filter(|p| (p.0.0 || !x) && (p.1.0 || !y)).count();
        println!(
            "{t} of {n}, {active} active | {} | {} | {}, {}, {} | {:.4} | {}, {:.4}",
            if engine { "engine" } else { "dealer" },
            copied.len(),
            count(true, false),
            count(false, true),
            count(true, true),
            gap(&copied),
            same.len(),
            gap(&same)
        );
    }
}
