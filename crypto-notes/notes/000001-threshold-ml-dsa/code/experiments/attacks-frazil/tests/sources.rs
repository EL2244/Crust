//! Sources that are known or that repeat, restored disks and stores that are read later, on real batches of Frazil. A
//! holder with a known source runs the crate as it is, and the adversary has the bytes that it draws after the set-up
//! for its own key and for Commit. Cheaters are the first holders.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;
#[path = "../../../frazil/tests/copies/mod.rs"]
mod copies;
mod record;

use attacks_frazil::{each, forges, outcome, quotient};
use common::World;
use common::play::Play;
use frazil::coordinator::{entry, list_entry, response, xor};
use frazil::garble::{self, Walk};
use frazil::items::Made;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use frazil::sealed::Guards;
use frazil::small::PACKED;
use frazil::view::{self, Name};
use frazil::{Approval, Party, commit, lab};
use harness::seed::{Seeds, fixed};
use mldsa::{Q, ring};
use record::*;
use seed_engine::hash::{self, Digest, Key};
use seed_engine::keys::Long;
use seed_engine::program::members;
use seed_engine::{Set, wire};
use std::collections::HashMap;

/// The own key from these parts.
fn own(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0; 32];
    hash::oracle("frazil/own", parts).squeeze(&mut out);
    out
}

/// The 32 bytes that the source of holder j gave for its own key.
fn drawn(w: &World, j: usize) -> [u8; 32] {
    let (b, kid) = (stored(w, j), w.parties[j].group().kid);
    let fits = |x: &[u8; 32]| own(&[x, &kid, &[j as u8], &b[OWN + 96..]]) == b[OWN..OWN + 32];
    (0..8).map(|run| w.seeds.get("own", j, run)).find(fits).unwrap()
}

/// A generated key with the bytes for the own keys. If hashed is not set, each own key is that of the proof files, which
/// reads the bytes, kid and the number, and not the share.
fn world(p: &Profile, hashed: bool) -> (World, Vec<[u8; 32]>) {
    let w = copies::generated(p);
    let (bytes, kid): (Vec<_>, _) = ((0..p.n).map(|j| drawn(&w, j)).collect(), w.parties[0].group().kid);
    let change = |j: usize, b: &mut Vec<u8>, keys: &_| {
        b[OWN..OWN + 32].copy_from_slice(&own(&[&bytes[j], &kid, &[j as u8]]));
        bind(b, keys);
    };
    (if hashed { w } else { rewritten(&w, change) }, bytes)
}

/// The own keys as the adversary forms them, from the stores of the cheaters and the bytes of known sources.
type Known = Vec<Option<[u8; 32]>>;

fn known(w: &World, bytes: &[[u8; 32]], cheaters: Set, hit: Set) -> Known {
    let one = |j: usize| match (cheaters >> j & 1, hit >> j & 1) {
        (1, _) => stored(w, j)[OWN..OWN + 32].try_into().ok(),
        (_, 1) => Some(own(&[&bytes[j], &w.parties[0].group().kid, &[j as u8]])),
        _ => None,
    };
    (0..w.p.n).map(one).collect()
}

/// The bytes of holder j for Commit and its own key, or zeros for a good holder.
fn inputs(w: &World, r: &Record, keys: &Known, j: usize) -> ([u8; 48], [u8; 32]) {
    keys[j].map_or(([0; 48], [0; 32]), |key| (w.seeds.get("noise", j, r.number), key))
}

/// The state of a cheater at the pass of a batch, and the terms that it has sent.
type State = Option<(Made, Vec<Vec<u32>>)>;

fn states(w: &World, r: &Record, cheaters: Set) -> Vec<State> {
    let one = |j: usize| {
        let made = made_at(w, r, j);
        let terms = sent_terms(w, r, j, &made);
        (made, terms)
    };
    (0..w.p.n).map(|j| (cheaters >> j & 1 == 1).then(|| one(j))).collect()
}

/// For attempt a, by place: the sum of the terms of the cheaters, the sum of their numbers, and the noise of the others.
fn parts(w: &World, (r, a): (&Record, usize), keys: &Known, cheats: &[State]) -> Vec<(u32, u64, i64)> {
    let (p, mut out) = (w.p, vec![(0, 0u64, 0); 1280]);
    for j in 0..p.n {
        if let Some((made, terms)) = &cheats[j] {
            for (i, x) in numbers(&p, (0, a, j), made).into_iter().enumerate() {
                out[i] = (ring::add(out[i].0, terms[a][i]), out[i].1.wrapping_add(x), out[i].2);
            }
        } else {
            let (bytes, key) = inputs(w, r, keys, j);
            let seed = seed(&bytes, &key, j, &r.digest, a);
            noise(&p, (0, a, j), &seed, b"").iter().enumerate().for_each(|(i, e)| out[i].2 += e);
        }
    }
    out
}

/// The coefficients of c s_1 that a response shows at the places of piece k, if the grid of the table shows at most of
/// them. With one member beside the cheaters they are exact, and else off by the roundings of the others.
fn shown(
    p: &Profile,
    (a, k): (usize, usize),
    z: &[u32],
    parts: &[(u32, u64, i64)],
    cheaters: Set,
) -> Vec<(usize, f64)> {
    let (n, others) = (p.ring(0), (p.panel(0, a, k) & !cheaters).count_ones());
    let one = |i: usize| {
        let (rest, (_, sum, e)) = (ring::sub(z[i], parts[i].0), parts[i]);
        let left = |x: i64| {
            let number = (x as u64).wrapping_mul(p.scale(0)).wrapping_sub(sum) & ((1 << n) - 1);
            let whole = (number as f64 * Q as f64 + e as f64) / (1u64 << n) as f64;
            centred(if others == 1 {
                ring::sub(rest, term(number, e, n)) as f64
            } else {
                rest as f64 - whole
            })
        };
        (-32..=32).map(left).find(|x| x.abs() <= 196.0 + others as f64).map(|x| (i, x))
    };
    let (from, to) = p.piece(0, k);
    let all: Vec<_> = (from..to).filter_map(one).collect();
    if 2 * all.len() > to - from { all } else { Vec::new() }
}

/// Releases on attempts whose indices go round, until the key shows or up to a cap.
fn releases(p: &Profile, hashed: bool, (cheaters, hit): (Set, Set), cap: usize) -> String {
    let (mut w, bytes) = world(p, hashed);
    let (keys, g, signers) = (known(&w, &bytes, cheaters, hit), w.parties[0].group().clone(), w.signers(0));
    let (mut all, mut count, mut stock, mut records) =
        (Equations::default(), 0, vec![Vec::new(); p.n], Vec::new());
    for release in 0..cap {
        let (r, a, z, c) = loop {
            if stock[release % p.n].is_empty() {
                let r = batch(&mut w, order(p, 2 * p.n, 0));
                (0..2 * p.n).for_each(|a| stock[a % p.n].push((records.len(), a)));
                records.push((states(&w, &r, cheaters), r));
            }
            let (at, a) = stock[release % p.n].remove(0);
            let name = records[at].1.name(a);
            let Some(play) = list(&mut w, signers, b"approved", name, &[(name, name)]) else { continue };
            if let Some(z) = play.opened[0].1.clone() {
                break (at, a, z, challenge(&w, &play, 0));
            }
        };
        let parts = parts(&w, (&records[r].1, a), &keys, &records[r].0);
        for k in 0..p.n {
            let found = shown(p, (a, k), &z, &parts, cheaters);
            count += found.len();
            all.add(&c, &found);
        }
        if count >= 1280 && if hit.count_ones() == 1 { all.exact(&g) } else { all.nearest(&g) } {
            return format!("the key at release {}", release + 1);
        }
    }
    format!("no key from {cap} releases ({count} equations)")
}

fn panels(name: &str, cells: &[Profile]) {
    let play = |p: &Profile| {
        let (cheaters, hit, n) = (p.arc(0, p.f), 1 << p.f, p.n);
        format!(
            "{}: f cheaters and one source known after the set-up, own key from 32 bytes: {}; hashed with the share: {}; beside f - 1 cheaters: {}",
            named(p),
            releases(p, false, (cheaters, hit), 2 * n),
            releases(p, true, (cheaters, hit), 2 * n),
            releases(p, false, (cheaters & !1, hit), 2 * n),
        )
    };
    outcome(name, &each(cells, play));
}

#[test]
fn a_known_own_key_shows_the_grid_on_panels_of_commit() {
    panels("sources-commit", &both(&[(3, 3, 1), (3, 4, 1)]));
}

/// Among ten a panel has f + 2 members.
#[test]
#[ignore = "some minutes of processor time"]
fn a_known_own_key_shows_the_grid_among_five_and_seven_and_not_among_ten() {
    panels("sources-commit-large", &both(&[(5, 5, 2), (5, 7, 2), (7, 10, 3)]));
}

fn all_known(name: &str, cells: &[Cell]) {
    let play = |p: &Profile| {
        let (all, n) = (p.all(), p.n);
        format!(
            "{}: no cheater, all sources known after the set-up, own keys from 32 bytes: {}; hashed with the share: {}; one good holder: {}; a good holder on each panel: {}",
            named(p),
            releases(p, false, (0, all), n),
            releases(p, true, (0, all), n),
            releases(p, false, (0, all & !1), 4 * n),
            releases(p, false, (0, (0..n).filter(|j| j % p.panels[0] != 0).fold(0, |s, j| s | 1 << j)), n),
        )
    };
    outcome(name, &each(&both(cells), play));
}

#[test]
fn known_own_keys_at_all_holders_give_the_key() {
    all_known("sources-all", &[(3, 3, 1), (3, 4, 1)]);
}

#[test]
#[ignore = "some minutes of processor time"]
fn known_own_keys_give_the_key_among_seven_to_thirteen() {
    all_known("sources-all-large", &[(5, 7, 2), (7, 10, 3), (9, 13, 4)]);
}

/// The keys of garbler g for all arcs, from the labels that have opened and its step in the last table.
fn arcs(
    p: &Profile,
    name: &garble::Name,
    (g, table): (usize, &[u8]),
    (v, labels): (u64, &[Vec<u64>]),
    step: &[u64],
) -> Vec<Key> {
    let walk = Walk::new(p);
    let (last, count) = walk.last;
    let oracle = |label, numbers: [usize; 3], secret: &[u8]| {
        let tail = [name.index as u8, numbers[0] as u8, numbers[1] as u8, numbers[2] as u8];
        hash::oracle(label, &[&name.kid, &name.batch, &tail, secret])
    };
    let (mut sum, mut cover, mut at) = (vec![0; count], vec![0; count], 0);
    for (t, &(prime, _, _)) in walk.primes.iter().enumerate() {
        let x = (v % prime.m) as usize;
        let row = if x == 0 {
            vec![0; count]
        } else {
            last.unpack(&table[at + PACKED * (x - 1)..][..PACKED], count).unwrap()
        };
        last.draw(&mut oracle("frazil/first", [g, t, x], &prime.pack(&labels[t])), &mut cover);
        (0..count).for_each(|i| sum[i] = last.sub(last.add(sum[i], row[i]), cover[i]));
        at += PACKED * (prime.m as usize - 1);
    }
    let (mut out, mut seen) = (vec![[0; 32]; p.cells()], vec![false; p.cells()]);
    for d in 0..walk.arcs.len() {
        let by = (d as u64 + last.m - walk.end(v) as u64) % last.m;
        let label: Vec<_> = (0..count).map(|i| last.add(sum[i], last.mul(by, step[i]))).collect();
        // The first row of an arc is not sent, so its cover is the key.
        if !core::mem::replace(&mut seen[walk.arcs[d]], true) {
            oracle("frazil/last", [g, d, 0], &last.pack(&label)).squeeze(&mut out[walk.arcs[d]]);
        }
    }
    out
}

/// The candidates for the keys of all holders, each for b = 0 and 1, from opened terms and the own keys of the garblers.
fn offers(w: &World, (r, a): (&Record, usize), terms: &[Vec<u8>], keys: &Known) -> Vec<[Vec<Digest>; 2]> {
    let (p, walk, left) =
        (w.p, Walk::new(&w.p), w.coordinator.kept(&r.name(a)).unwrap().left.as_ref().unwrap());
    let name = garble::Name { kid: w.parties[0].group().kid, batch: r.digest, index: a };
    let Some((v, labels)) = garble::sums(&p, &walk, terms) else { return Vec::new() };
    let one = |(rank, &g): (usize, &usize)| {
        let ((bytes, key), mut step) = (inputs(w, r, keys, g), vec![0; walk.last.1]);
        let parts: [&[u8]; 5] = [&bytes, &key, &[g as u8], &r.digest, &[a as u8, 0]];
        walk.last.0.draw(&mut hash::oracle("frazil/garble", &parts), &mut step);
        arcs(&p, &name, (g, &left.garbled[rank]), (v, &labels[5 * rank..5 * rank + 5]), &step)
    };
    let all: Vec<_> = members(left.garblers).iter().enumerate().map(one).collect();
    let row = |j: usize| garble::uncover(&name, left, j, &all.iter().map(|x| x[j]).collect::<Vec<_>>(), 0);
    let mut seeds: Vec<_> = (0..p.cells()).map(row).collect();
    seeds.sort();
    seeds.dedup();
    let mut out: Vec<_> =
        seeds.iter().map(|x| [0, 1].map(|b| garble::keys_of(&p, &name, left, x, b))).collect();
    out.extend(garble::open(w.parties[0].group(), (&r.digest, a), left, terms, 0));
    out
}

/// The bodies of position i with the covers of these chains off, cut into terms and locked points.
fn bodies(w: &World, play: &Play, i: usize, chains: &[Digest]) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let (at, len) = (32 * w.p.t + i * view::body_bytes(&w.p), view::body_bytes(&w.p));
    let one = |(answer, chain): (&Option<Vec<u8>>, &Digest)| {
        let mut body = answer.as_ref().unwrap()[at..at + len].to_vec();
        view::wrap(&play.d, i, chain, &mut body);
        let point = body.split_off(garble::term_bytes(&w.p));
        (body, point)
    };
    play.answers.iter().zip(chains).map(one).unzip()
}

/// The response at position i under the first keys that open it, with these keys.
fn opened(
    w: &World,
    play: &Play,
    i: usize,
    points: &[Vec<u8>],
    offers: &[[Vec<Digest>; 2]],
) -> Option<(Vec<u32>, Vec<Digest>)> {
    let (all, e) = (members(play.signers), &w.coordinator.kept(&play.positions[i].0).unwrap().e);
    let one = |keys: &[Vec<Digest>; 2]| {
        let mut points = points.to_vec();
        points.iter_mut().zip(&all).for_each(|(x, &j)| view::lock(&play.d, i, j, &keys[1][j], x));
        Some((response(&w.p, play.signers, &points, e)?, keys[1].clone()))
    };
    offers.iter().find_map(one)
}

/// Answers to a list, which stays open, with the chains that the keys of the coin start.
fn answered(
    w: &mut World,
    message: &[u8],
    coin: Name,
    positions: &[(Name, Name)],
) -> Option<(Play, Vec<Digest>)> {
    let mut play = Play::new(w, w.signers(0), message, coin, positions);
    play.round(w).ok()?;
    play.step(w, positions.len(), &play.reply.clone());
    (0..w.p.t).try_for_each(|rank| play.hand(w, rank)).ok()?;
    let answers: Vec<_> = play.answers.iter().flatten().cloned().collect();
    let chain = |(l, &j): (usize, &usize)| view::chain(&play.first, j, &xor(&answers, 32 * l, 32));
    let chains = members(play.signers).iter().enumerate().map(chain).collect();
    Some((play, chains))
}

/// Two attempts with the first f + 1 holders as garblers stand in one list. The reject keys of the first open the body of
/// the second, and its accept keys free the second, which a further list answers again.
fn twice(w: &mut World, keys: &Known) -> Option<Vec<u32>> {
    let [first, second] = [0, 1].map(|_| batch(w, order(&w.p, 1, 0)));
    let (a, b, all) = (first.name(0), second.name(0), members(w.signers(0)));
    let (list, chains) = answered(w, b"approved", a, &[(a, a), (b, b)])?;
    let (terms, points) = bodies(w, &list, 0, &chains);
    let ahead = offers(w, (&first, 0), &terms, keys);
    let accept = opened(w, &list, 0, &points, &ahead)?.1;
    let behind = |x: &[Vec<Digest>; 2]| {
        let chains: Vec<_> =
            all.iter().zip(&chains).map(|(&j, chain)| view::rejected(chain, &x[0][j])).collect();
        let (terms, points) = bodies(w, &list, 1, &chains);
        opened(w, &list, 1, &points, &offers(w, (&second, 0), &terms, keys))
    };
    let (z, known) = ahead.iter().find_map(behind)?;
    for &j in &all {
        w.parties[j].sign(None, &entry(view::SHOW, &a, &[&[0], &accept[j]])).ok()?;
    }
    let (again, chains) = answered(w, b"approved too", b, &[(b, b)])?;
    let other = opened(w, &again, 0, &bodies(w, &again, 0, &chains).1, &[[Vec::new(), known]])?.0;
    let [c, d] =
        [challenge(w, &list, 1), challenge(w, &again, 0)].map(|x| x.map(|v| ring::from_signed(v as i32)));
    quotient(&z, &other, &c, &d)
}

/// Up to five tries of two approved lists each. About one kit in five accepts in all cells, and then shows no reject key.
fn tries(p: &Profile, hashed: bool, (cheaters, hit): (Set, Set)) -> String {
    let (mut w, bytes) = world(p, hashed);
    let (keys, g) = (known(&w, &bytes, cheaters, hit), w.parties[0].group().clone());
    let works = |_: &usize| {
        w.discard();
        twice(&mut w, &keys).is_some_and(|s| forges(g.pk(), g.t(), &s))
    };
    (1..=5).find(works).map_or("no key in 5 tries".into(), |i| format!("the key at try {i}"))
}

fn garblers(name: &str, cells: &[Cell]) {
    let play = |&cell: &Cell| {
        let p = &row(Form::Two, cell);
        let (cheaters, hit) = (p.arc(0, p.f), 1 << p.f);
        format!(
            "{}: two approved lists, with two responses on one nonce: f corrupt garblers and one source known after the set-up, own key from 32 bytes: {}; hashed with the share: {}; one good garbler: {}; no cheater and all sources known: {}",
            named(p),
            tries(p, false, (cheaters, hit)),
            tries(p, true, (cheaters, hit)),
            tries(p, false, (cheaters & !1, p.all() & !cheaters)),
            tries(p, false, (0, p.all())),
        )
    };
    outcome(name, &each(cells, play));
}

#[test]
fn known_own_keys_of_garblers_show_both_verdicts() {
    garblers("sources-garblers", &[(3, 3, 1), (3, 4, 1)]);
}

#[test]
#[ignore = "some minutes of processor time"]
fn known_own_keys_of_garblers_show_both_verdicts_among_five_to_thirteen() {
    garblers("sources-garblers-large", &[(5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 13, 4)]);
}

/// The terms of the wide part of the first attempt in a Commit.
fn wide(p: &Profile, j: usize, commit: &[u8]) -> Vec<u32> {
    let count = places(p, 0, 0, j).len();
    wire::take_residues(&commit[..wire::bytes(count, 23)], count).unwrap()
}

fn size(x: impl Iterator<Item = f64>) -> f64 {
    x.map(|v| v * v).sum::<f64>().sqrt()
}

fn old_salt(name: &str, cells: &[Cell]) {
    let play = |p: &Profile| {
        let (mut w, j) = (copies::generated(p), p.n - 1);
        let r = batch(&mut w, order(p, 1, 0));
        let (old, first) = (w.seeds.get("noise", j, r.number), wide(p, j, &r.commits[j]));
        let again = |salt: [u8; 64], noise: [u8; 48]| {
            let mut x = restart(&w, j);
            x.salt(&salt, &[]).unwrap();
            replay(&mut x, &r, j, &noise).map(|mut sent| sent.pop().unwrap())
        };
        // The judge forms the noise of the first message from the store and the bytes of the holder.
        let e = noise(p, (0, 0, j), &seed(&old, &stored(&w, j)[OWN..OWN + 32], j, &r.digest, 0), b"");
        let e: Vec<_> =
            places(p, 0, 0, j).iter().map(|x| e[x.0] as f64 / (1u64 << p.ring(0)) as f64).collect();
        let left = |bytes: &dyn Fn(u64) -> [u8; 48], count: u64| {
            let all: Vec<_> = (0..count)
                .map(|i| wide(p, j, &again(w.seeds.get("salt", j, r.number), bytes(i)).unwrap()))
                .collect();
            let gap =
                |i: usize| all.iter().map(|m| ring::centre(ring::sub(first[i], m[i])) as f64).sum::<f64>();
            size((0..e.len()).map(|i| e[i] - gap(i) / (count + 1) as f64)) / size(e.iter().copied())
        };
        let fills = (0..p.n).any(|k| p.panel(0, 0, k).count_ones() as usize <= p.f + 1);
        format!(
            "{}: of the noise of the first Commit, 4 messages in all, each on bytes of its own, leave {:.2} and 16 leave {:.2}; 16 on the same bytes leave {:.2}; on a new salt the recorded request is {}; f + 1 holders fill a panel: {fills}",
            named(p),
            left(&|i| fixed("new bytes", i), 3),
            left(&|i| fixed("new bytes", i), 15),
            left(&|_| old, 15),
            word(&again(fixed("new salt", 0), old)),
        )
    };
    outcome(name, &each(&both(cells), play));
}

#[test]
fn new_bytes_on_an_old_salt_show_the_noise() {
    old_salt("sources-old-salt", &[(3, 3, 1), (3, 4, 1)]);
}

#[test]
#[ignore = "over a minute of processor time"]
fn new_bytes_on_an_old_salt_show_the_noise_among_seven_to_thirteen() {
    old_salt("sources-old-salt-large", &[(5, 7, 2), (7, 10, 3), (9, 13, 4)]);
}

#[test]
fn a_restored_disk_with_a_sound_source_refuses_the_old_list_and_request() {
    let play = |p: &Profile| {
        let (mut w, j) = (copies::generated(p), 1);
        let (r, signers) = (batch(&mut w, order(p, 2, 0)), w.signers(0));
        let (answered, free) = (r.name(0), r.name(1));
        list(&mut w, signers, b"approved", answered, &[(answered, answered)]).unwrap();
        let ask = |salt: [u8; 64]| {
            let mut x = restart(&w, j);
            x.salt(&salt, &[]).unwrap();
            let joined = replay(&mut x, &r, j, &fixed("new bytes", 0)).map(drop);
            let mut listed = |name: Name| {
                let approval = Approval::new(w.parties[0].group(), signers, b"", b"approved too");
                x.sign(approval, &list_entry(p, signers, &name, &[(name, name)])).map(drop)
            };
            format!(
                "the recorded request is {}, the answered list with a new approval {}, a list on a free attempt {}",
                word(&joined),
                word(&listed(answered)),
                word(&listed(free))
            )
        };
        format!(
            "{}: on a sound source {}; on the old bytes for the salt {}",
            named(p),
            ask(fixed("sound", 0)),
            ask(w.seeds.get("salt", j, r.number)),
        )
    };
    outcome("sources-disk", &each(&both(&[(3, 3, 1), (3, 4, 1), (5, 7, 2)]), play));
}

/// Nobody knows the 48 bytes of holder f, which are the same in each Commit if same is set. If its noise repeated, two
/// responses on attempts with the same panels would differ by a point of the grid. A pair has one index in two batches,
/// or two indices in one batch, where one call gives the bytes for both.
fn repeated(p: &Profile, one_batch: bool, same: bool) -> String {
    let (mut w, cheaters, n) = (copies::generated(p), p.arc(0, p.f), p.ring(0));
    let (keys, g) = (known(&w, &vec![[0; 32]; p.n], cheaters, 0), w.parties[0].group().clone());
    let (mut all, mut count, mut total, mut first) = (Equations::default(), 0, 0, HashMap::new());
    let (batches, attempts) = if one_batch { (2, 6 * p.n) } else { (4, 3 * p.n) };
    for number in 1..=batches {
        let seeds = w.seeds;
        let bytes = |j| seeds.get("noise", j, if same && j == p.f { 0 } else { number });
        let r = try_batch(&mut w, order(p, attempts, 0), &bytes, &|_, _| {}).unwrap();
        let (cheats, signers) = (states(&w, &r, cheaters), w.signers(0));
        for a in 0..attempts {
            let play = list(&mut w, signers, b"approved", r.name(a), &[(r.name(a), r.name(a))]).unwrap();
            let Some(z) = play.opened[0].1.clone() else { continue };
            let (c, own) = (challenge(&w, &play, 0), parts(&w, (&r, a), &keys, &cheats));
            let class = if one_batch { (number, a % p.n) } else { (0, a) };
            total += 1;
            let (y, d, other) = first.entry(class).or_insert((z.clone(), c, own.clone()));
            let (from, to) = p.piece(0, (p.n - a % p.n) % p.n);
            let one = |i: usize| {
                let gap = ring::sub(ring::sub(z[i], own[i].0), ring::sub(y[i], other[i].0)) as f64;
                let left = |x: i64| {
                    let number =
                        (x as u64).wrapping_mul(p.scale(0)).wrapping_sub(own[i].1).wrapping_add(other[i].1);
                    centred(gap - (number & ((1 << n) - 1)) as f64 * Q as f64 / (1u64 << n) as f64)
                };
                (-64..=64).map(left).find(|x| x.abs() <= 393.0).map(|x| (i, x))
            };
            let found: Vec<_> = (from..to).filter_map(one).collect();
            if c != *d && 2 * found.len() > to - from {
                count += found.len();
                all.add(&core::array::from_fn(|i| c[i] - d[i]), &found);
                if count >= 1280 && all.nearest(&g) {
                    return format!("the key after {total} releases");
                }
            }
        }
    }
    format!("no key from {} lists ({count} equations)", batches as usize * attempts)
}

#[test]
fn the_bytes_of_commit_repeat_alone() {
    let play = |&(form, one_batch, same): &(Form, bool, bool)| {
        let (p, pairs) = (row(form, (3, 4, 1)), if one_batch { "one batch" } else { "two batches" });
        let bytes = if same { "the same bytes" } else { "new bytes" };
        format!(
            "{}: {bytes} in each Commit, pairs from {pairs}: {}",
            named(&p),
            repeated(&p, one_batch, same)
        )
    };
    let (three, two) = (Form::Three, Form::Two);
    let all = [
        (three, false, true),
        (two, false, true),
        (three, false, false),
        (three, true, true),
        (two, true, false),
    ];
    outcome("sources-bytes-repeat", &each(&all, play));
}

#[test]
fn the_moved_norm_has_one_value() {
    let play = |p: &Profile| {
        let mut w = copies::generated(p);
        let r = batch(&mut w, order(p, 2, 0));
        let (layout, plan) = frazil::batch::Layout::new(p, &w.terms, &r.order, 0).unwrap();
        let at = plan.place_of_public(layout.gammas[0].1);
        let j = (p.f..p.n).find(|&j| !plan.sent_at(at, j).is_empty()).unwrap();
        let again = |change: u8| {
            let (mut x, mut reply) = (restart(&w, j), r.replies[0][j].clone());
            x.salt(&w.seeds.get("salt", j, r.number), &[]).unwrap();
            x.join(&r.request).unwrap();
            reply[0] ^= change;
            x.step(&reply).map(|m| m[plan.sent_at(at, j)] == r.sent[1][j][plan.sent_at(at, j)])
        };
        let (round, same, other) = (plan.round(at), again(0), again(1));
        format!(
            "{}: e_Gamma opens in round {round}; on the old salt the term repeats: {}; another reply to Join is {}",
            named(p),
            same.unwrap(),
            word(&other)
        )
    };
    outcome("sources-moved-norm", &each(&[(3, 3, 1), (3, 4, 1), (5, 7, 2)].map(|x| row(Form::Two, x)), play));
}

/// The dealer of the feature lab stands for the dealer of the proof. Its seed hashes 64 bytes and the public terms, and
/// the own keys are fixed.
#[test]
fn known_bytes_of_a_dealer_are_the_key() {
    let play = |p: &Profile| {
        let w = copies::generated(p);
        let keys: Vec<_> = w.parties.iter().map(|x| common::keys::again(x.secrets().1)).collect();
        let seed = |bytes: u64, setup: &Digest| {
            hash::digest("deal", &[&fixed::<64>("dealer", bytes), &p.encode(), &w.terms.holders, setup])
        };
        let (name, strangers) = (keys[0].name, common::set_up(p, Long::Aes, Seeds::Fixed("strangers")));
        let shares = lab::deal(p, &keys, &seed(0, &name)).0;
        let (g, mut s) = (shares[0].group(), Vec::new());
        // The adversary runs the dealer on keys of its own.
        let mut reads = |bytes| {
            s = lab::deal(p, &strangers, &seed(bytes, &name))
                .1
                .iter()
                .map(|&x| ring::from_signed(x))
                .collect();
            forges(g.pk(), g.t(), &s[..1280])
        };
        let again = |bytes, setup: &Digest| lab::deal(p, &keys, &seed(bytes, setup)).0;
        let same = again(0, &name).iter().zip(&shares).all(|(x, y)| x.encode() == y.encode());
        format!(
            "{}: the known bytes give the key: {}, other bytes: {}; a repeat on the same terms deals the same strings: {same}, and on another set-up the same public key: {}",
            named(p),
            reads(0),
            reads(1),
            again(0, &strangers[0].name)[0].group().pk() == g.pk(),
        )
    };
    outcome("sources-dealer", &each(&both(&[(3, 4, 1), (5, 7, 2)]), play));
}

/// Commit as a reader of the store of holder j forms it from the record, on bytes of its own.
fn formed(w: &World, r: &Record, j: usize, bytes: &[u8; 48]) -> (Made, Vec<u8>) {
    let (share, keys, _) = w.parties[j].secrets();
    let mut reader = Party::new(Share::decode(&stored(w, j)).unwrap(), common::keys::again(keys)).unwrap();
    (made((share, keys), r), reader.hold(made((share, keys), r), bytes))
}

/// The store of one holder is read after a batch, a list on it and a further batch. The reader has the record of the
/// first batch, and the judge knows the bytes that the holder drew and erased.
#[test]
fn a_later_read_of_a_store_shows_past_noise_and_tables() {
    let play = |p: &Profile| {
        let (mut w, j, bytes) = (copies::generated(p), 0, fixed("reader", 0));
        let r = batch(&mut w, order(p, 1, 0));
        list(&mut w, p.arc(0, p.t), b"approved", r.name(0), &[(r.name(0), r.name(0))]).unwrap();
        batch(&mut w, order(p, 1, 0));
        let (state, again) = formed(&w, &r, j, &bytes);
        let head = format!(
            "{}, {}: the store and the replies of the batch give its Commit: {}",
            named(p),
            if p.sealed() { "sealed" } else { "plain" },
            again == r.commits[j]
        );
        if p.sealed() {
            return head;
        }
        let (own, erased) = (&stored(&w, j)[OWN..OWN + 32], w.seeds.get("noise", j, r.number));
        let terms = |fresh, part| {
            let (a, e) = (
                numbers(p, (part, 0, j), &state),
                noise(p, (part, 0, j), &seed(fresh, own, j, &r.digest, 0), b""),
            );
            places(p, part, 0, j).iter().map(|x| term(a[x.0], e[x.0], p.ring(part))).collect::<Vec<_>>()
        };
        // Masks and pads are the same in both messages, so their difference is that of the terms.
        let (new, old, cut) =
            (wide(p, j, &again), wide(p, j, &r.commits[j]), wire::bytes(places(p, 0, 0, j).len(), 23));
        let (theirs, ours) = (terms(&erased, 0), terms(&bytes, 0));
        let exact =
            (0..old.len()).filter(|&i| ring::add(ours[i], ring::sub(old[i], new[i])) == theirs[i]).count();
        let alone = (0..old.len()).filter(|&i| ours[i] == theirs[i]).count();
        let (theirs, ours) = (terms(&erased, 1), terms(&bytes, 1));
        let tops =
            |m: &[u8]| wire::take_values(&m[cut..commit::sent_bytes(p, 0, j)], ours.len(), p.digits).unwrap();
        let (new, old, cell) = (tops(&again), tops(&r.commits[j]), Q as f64 / (1 << p.digits) as f64);
        let gap =
            |i: usize| centred(ours[i] as f64 + (old[i] as f64 - new[i] as f64) * cell - theirs[i] as f64);
        let near = (0..ours.len()).filter(|&i| gap(i).abs() <= cell + 1.0).count();
        let apart = (0..ours.len())
            .filter(|&i| centred(ours[i] as f64 - theirs[i] as f64).abs() <= cell + 1.0)
            .count();
        let mut out = format!(
            "{head}; with this Commit they give {exact} of {} wide terms ({alone} without it), and {near} of {} narrow terms within one unsent cell ({apart} without it)",
            wide(p, j, &again).len(),
            ours.len(),
        );
        if p.form == Form::Two {
            let (walk, at) = (Walk::new(p), commit::sent_bytes(p, 0, j));
            let (last, count) = walk.last;
            let step = |fresh: &[u8; 48]| {
                let (parts, mut out): ([&[u8]; 5], _) =
                    ([fresh, own, &[j as u8], &r.digest, &[0, 0]], vec![0; count]);
                last.draw(&mut hash::oracle("frazil/garble", &parts), &mut out);
                out
            };
            let row = |m: &[u8]| last.unpack(&m[at..at + PACKED], count).unwrap();
            let (old, new, ours, by) =
                (row(&r.commits[j]), row(&again), step(&bytes), last.inverse(walk.share(0, 1)));
            let found: Vec<_> =
                (0..count).map(|i| last.add(ours[i], last.mul(by, last.sub(old[i], new[i])))).collect();
            out += &format!(
                ", and the step of the last table: {} ({} without it)",
                found == step(&erased),
                ours == step(&erased)
            );
        }
        out
    };
    let plain = both(&[(3, 3, 1), (3, 4, 1), (5, 7, 2)]);
    let all: Vec<_> = plain.iter().flat_map(|p| [*p, p.with_guards(Guards::All)]).collect();
    outcome("sources-later-read", &each(&all, play));
}
