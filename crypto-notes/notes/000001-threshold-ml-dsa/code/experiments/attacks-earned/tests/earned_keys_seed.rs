//! A lasting seed opens recorded runs on small groups (specs/rime-earned.md, section 10, "The five rounds"). The reader
//! holds all messages of a run, the stores of T - 1 parties and the lasting seed of one more, and computes by the steps
//! of specs/glaze-keygen.md, version 3, from these alone. The other N - T + 1 parties are the *holders*.
#[path = "common/earned.rs"]
mod common;
#[path = "common/judge.rs"]
mod judge;
#[path = "common/earned_keys.rs"]
mod kit;

use attacks_earned::{compare, source};
use common::runs::Keys;
use kit::{KEM, PRIME, Run, centred, hk, hk_bytes, hx, le2, mask, plus, sets, signed, unpacked, xor};
use mldsa::{Poly, Xof};
use rime_earned::groups::{self, run::probe};
use std::collections::HashMap;

const STORED: &str = include_str!("../results/earned-keys-seed.txt");

/// The sets of h among n parties in order, as masks, each with its dealer.
type Dealt = Vec<(u64, usize)>;
fn dealt(n: usize, h: usize) -> Dealt {
    sets(n, h).into_iter().enumerate().map(|(x, s)| (mask(&s), s[x % h])).collect()
}
fn holding(all: &Dealt, group: u64) -> impl Iterator<Item = u64> {
    all.iter().map(|x| x.0).filter(move |s| s & group == group)
}
/// The seeds in the boxes of round 1 to party p, under the key of ML-KEM of a lasting seed.
fn opened(run: &Run, all: &Dealt, p: usize, seed: &[u8; 64]) -> Vec<(u64, Vec<u8>)> {
    let (did, mut out) = (groups::description_id(&run.description), Vec::new());
    for j in (0..run.n()).filter(|&j| j != p) {
        let held = |l: usize| all.iter().filter(move |x| x.1 == j && x.0 >> l & 1 == 1).map(|x| x.0);
        let at = 64 + (0..p).filter(|&l| l != j).map(|l| KEM + 32 * held(l).count() + 32).sum::<usize>();
        let (m, len, mut ss) = (&run.wire[0][j], 32 * held(p).count(), [0; 32]);
        rime::parts::decaps(&probe::lasting(seed).1, &m[at..at + KEM], &mut ss);
        let pad = hk_bytes("pad", &[&did, &le2(j), &le2(p), &m[..64], &m[at..at + KEM], &ss], len);
        out.extend(held(p).zip(xor(&m[at + KEM..], &pad).chunks(32).map(<[u8]>::to_vec)));
    }
    out
}
/// The pair keys and the shared seeds in the string of party i.
fn stored(keys: &Keys, all: &Dealt, i: usize) -> (Vec<Vec<u8>>, HashMap<u64, Vec<u8>>) {
    let mut fields = keys.strings[i][2 + keys.record.len()..].chunks(32).map(<[u8]>::to_vec);
    (
        fields.by_ref().take(keys.strings.len() - 1).collect(),
        holding(all, 1 << i).zip(fields.skip(1)).collect(),
    )
}
/// Seven polynomials of values below p', 3 bytes a try.
fn below(x: Xof) -> Vec<Poly> {
    let mut s = x.finish();
    let tries = std::iter::repeat_with(move || u32::from_le_bytes([s.byte(), s.byte(), s.byte() & 15, 0]));
    let values: Vec<u32> = tries.filter(|&v| i64::from(v) < PRIME).take(256 * 7).collect();
    values.as_chunks().0.to_vec()
}
/// What the reader gets from a run and its keys.
fn read(run: &Run, keys: &Keys, all: &Dealt, holders: &[usize], p: usize, seed: &[u8; 64]) -> String {
    let (n, t, from_boxes) = (run.n(), run.row.threshold(), opened(run, all, p, seed));
    let from_stores = (0..n).filter(|i| !holders.contains(i)).flat_map(|i| stored(keys, all, i).1);
    let known: HashMap<_, _> = from_boxes.iter().cloned().chain(from_stores).collect();
    let (sid, salt) = (run.sid(), run.toss()[32..].to_vec());
    let root = |i: usize, j: usize| {
        let seeds =
            holding(all, mask(&[i, j])).map(|s| known.get(&s).cloned()).collect::<Option<Vec<_>>>()?;
        Some(hx("root", &[&sid, &mask(&[i, j]).to_le_bytes(), &seeds.concat()], 64))
    };
    let point = |i: usize, j: usize| {
        let (root, at) = (root(i, j)?, run.point(i, j));
        let p = below(hk(if at.is_some() { "cover" } else { "point" }, &[&salt, &le2(i), &le2(j), &root]));
        Some(at.map_or(p.clone(), |at| plus(&unpacked(&run.wire[2][i][at..], 20, 7), -1, &signed(&p), PRIME)))
    };
    // The value of f_i at 0, from T of its points.
    let part = |i: usize| {
        let points = (0..n).filter(|&j| j != i).filter_map(|j| Some((j as u32 + 1, point(i, j)?))).take(t);
        let (places, values): (Vec<_>, Vec<_>) = points.unzip();
        (places.len() == t).then(|| probe::through(&places, &values, 0))
    };
    let parts: Vec<_> = (0..n).map(part).collect();
    let sum = parts.iter().flatten().fold(vec![[0; 256]; 7], |sum, x| plus(&sum, 1, &signed(x), PRIME));
    let forged = judge::forges(keys.group().public_key(), &centred(&sum));
    // The judge reads the store of p.
    let (pairs, seeds) = stored(keys, all, p);
    let pair =
        |j: usize| Some(hk_bytes("pair", &[&keys.kid, &mask(&[p, j]).to_le_bytes(), &root(p, j)?], 32));
    let short = |x: &Vec<Poly>| centred(x).iter().all(|y| mldsa::ring::norm(y) < 64);
    format!(
        "{} of {} seeds in its boxes, {} pair keys with other holders, {} short parts of holders, {}",
        from_boxes.iter().filter(|x| seeds[&x.0] == x.1).count(),
        from_boxes.len(),
        holders
            .iter()
            .filter(|&&j| j != p && pair(j).as_ref() == Some(&pairs[j - usize::from(j > p)]))
            .count(),
        holders.iter().filter(|&&j| parts[j].as_ref().is_some_and(short)).count(),
        if forged { "a forgery" } else { "no forgery with no response" }
    )
}
/// Reads with these seeds beside party p, on the first set of holders in which it deals k seeds to holders alone.
fn reads(run: Run, h: usize, p: usize, ways: &[(usize, [u8; 64], &str)]) -> Vec<String> {
    let mut run = run.until(4);
    let (keys, n) = (run.end(None).unwrap(), run.n());
    let (all, choices) = (dealt(n, h), sets(n, n - run.row.threshold() + 1));
    let deals = |s: &[usize]| all.iter().filter(|x| x.1 == p && x.0 & mask(s) == x.0).count();
    let play = |(k, seed, name): &(usize, [u8; 64], &str)| {
        let holders = choices.iter().find(|s| s.contains(&p) && deals(s) == *k).unwrap();
        let got = read(&run, &keys, &all, holders, p, seed);
        format!("row {}, holders {holders:?}, party {p} deals {k}, {name}: {got}", run.row.number())
    };
    ways.iter().map(play).collect()
}
fn last(row: u8, h: usize) -> Vec<String> {
    let run = Run::first(row, 0);
    let (p, seed) = (run.n() - 1, run.own[run.n() - 1]);
    reads(run, h, p, &[(0, seed, "its seed"), (1, seed, "its seed"), (0, [9; 64], "another seed")])
}

#[test]
fn a_lasting_seed_opens_a_recorded_run() {
    compare("lasting seed", &[last(215, 2), last(216, 3)].concat(), STORED);
}
/// The seed of party 9 above serves place 4 of a second list with other members, which the duties bar, or this place has
/// a seed of its own.
#[test]
fn a_shared_seed_opens_the_run_of_a_second_list() {
    let seed = source("lasting", 9, 0);
    let play = |(shared, name)| {
        let own = (0..10).map(|i| if i == 4 && shared { seed } else { source("lasting", i, 1) }).collect();
        reads(Run::on(216, 1, own, |_| (1, 1)), 3, 4, &[(0, seed, name)])
    };
    compare("second list", &[(true, "shared"), (false, "not shared")].map(play).concat(), STORED);
}
/// The listed row for 17 of 25 on groups of three.
#[test]
#[ignore = "time"]
fn a_lasting_seed_gives_the_key_on_row_17() {
    compare("listed row", &last(17, 3), STORED);
}
/// The pairs of a party and a set of holders with it in which it deals no seed to holders alone.
#[test]
fn sets_of_holders_that_fall_at_once() {
    /// Sets grow by rising parties, and a branch ends once it holds a set that p deals.
    fn grow(set: u64, from: usize, left: usize, n: usize, own: &[u64]) -> u64 {
        let next = (from..n).filter(|&j| set >> j & 1 == 0).map(|j| (set | 1 << j, j));
        let free = next.filter(|x| own.iter().all(|&s| s & x.0 != s));
        if left == 0 { 1 } else { free.map(|x| grow(x.0, x.1 + 1, left - 1, n, own)).sum() }
    }
    let count = |(t, n, h): (usize, usize, usize)| {
        let all = dealt(n, h);
        let own = |p| all.iter().filter(|x| x.1 == p).map(|x| x.0).collect::<Vec<_>>();
        let got: u64 = kit::spread((0..n).collect(), |p| grow(1 << p, 0, n - t, n, &own(p))).iter().sum();
        let of = (0..n - t).fold(n, |x, a| x * (n - 1 - a) / (a + 1));
        format!("{t} of {n}, groups of {h}: {got} of {of} pairs of party and holders")
    };
    compare(
        "falls at once",
        &[(7, 10, 2), (7, 10, 3), (13, 19, 3), (17, 25, 3), (17, 25, 5)].map(count),
        STORED,
    );
}
