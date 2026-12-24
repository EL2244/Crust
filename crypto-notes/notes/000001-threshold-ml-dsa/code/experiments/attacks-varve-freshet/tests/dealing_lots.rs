//! Freshet: what false lots, chosen seeds and a false table spoil. These moves harm progress alone. The coordinator
//! runs the calls of the crate, except in the play on the table.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/dealing.rs"]
mod dealing;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::outcome;
use common::committee;
use dealing::{World, as_sent, calm, side_by_side, views};
use freshet::prepare::Shape;
use freshet::prepare::coordinator::relay;
use freshet::prepare::deal::{Dealing, fresh_count};
use freshet::prepare::shape::{SEED, SEED_LEN};
use freshet::setting::NONCE_FIRST;
use freshet::table::ENTRY_LEN;
use harness::seed::Seeds;
use mldsa::ring::add;
use nilas::draw;
use range_keys::hash::g_values;
use range_keys::wire::seed_bytes;
use support::shape;

/// Changes a high bit in the body of lot a, so that it is not the image that its seed gives.
fn spoil(w: &World, d: &mut Dealing, a: usize) {
    d.back[w.shape.body_at(&w.g, a) + if a < w.shape.key_lots() { 2 } else { 1 }] ^= 16;
}

/// Two dealers each give three nonce lots with neighbouring numbers false bodies. The digest of the deal shuffles them.
#[test]
fn false_nonce_lots_fall_where_the_shuffle_puts_them() {
    let play = |run: u64| {
        let c = committee(7, Seeds::Run(run));
        let (mut w, p, checking) = World::start(&c, shape(112, 112, 4, 1), &[1, 2]);
        let p = w.deal(p, |w, _, d| (0..3).for_each(|k| spoil(w, d, w.shape.key_lots() + k)));
        let end = calm(&mut w, p, checking).unwrap();
        let (mut s, holders) = end.made.unwrap();
        format!("N = 7, 112 views: named {:?}, spoiled views {:?}", end.named, views(&c, &mut s, &holders).1)
    };
    outcome("freshet-false-nonce-lots", &(0..8).map(play).collect::<Vec<_>>());
}

/// One dealer gives one of its 16 key lots a false body, in each of many sessions.
#[test]
fn a_false_key_lot() {
    let play = |n: usize, sessions: u64| {
        let ends = side_by_side((0..sessions).collect(), |run| {
            let c = committee(n, Seeds::Run(run));
            let (mut w, p, checking) = World::start(&c, shape(2, 2, 1, 15), &[1]);
            let p = w.deal(p, |w, _, d| spoil(w, d, 0));
            let end = calm(&mut w, p, checking).unwrap();
            let (mut s, holders) = end.made.unwrap();
            (end.named == [1], views(&c, &mut s, &holders).0 > 0)
        });
        let count = |end| ends.iter().filter(|x| **x == end).count();
        let (named, idle, spoiled) = (count((true, true)), count((false, true)), count((false, false)));
        format!(
            "N = {n}, {sessions} sessions: named {named}, passed and unused {idle}, all views spoiled {spoiled}"
        )
    };
    outcome("freshet-false-key-lot", &[play(4, 192), play(7, 96)]);
}

/// All f corrupt dealers keep body, digest, seed and opening of a lot true, and move one of its slots. The points lie
/// on a polynomial of degree e, and all parties send true sums. If the lot is a spare, too few sums fit, and all
/// senders show.
#[test]
fn a_moved_slot() {
    let play = |n: usize, sessions: u64, shape: Shape, lots: &[usize], by: u32| {
        let ends = side_by_side((0..sessions).collect(), |run| {
            let c = committee(n, Seeds::Run(run));
            let (mut w, p, checking) = World::start(&c, shape.clone(), &c.all()[..c.setting.f]);
            let p = w.deal(p, |w, _, d| {
                lots.iter().map(|a| w.g.width() * a).for_each(|at| d.high[0][at] = add(d.high[0][at], by));
            });
            let end = calm(&mut w, p, checking).unwrap();
            let (mut s, holders) = end.made.unwrap();
            let (signed, spoiled) = views(&c, &mut s, &holders);
            [end.named.len(), n - end.passing, signed, spoiled.len()]
        });
        let [named, failed, signed, spoiled] =
            [0, 1, 2, 3].map(|k| ends.iter().map(|end| end[k]).sum::<usize>());
        let kind = if lots[0] < shape.key_lots() { "key" } else { "nonce" };
        let what = format!("N = {n}, {sessions} sessions, {kind} lots moved by {by}");
        format!("{what}: {failed} dealers fail, {named} named, {signed} views signed, {spoiled} spoiled")
    };
    let (keys, nonces) = (shape(2, 2, 1, 15), shape(28, 28, 4, 1));
    let got = [
        play(4, 64, keys.clone(), &[0], 1 << 21),
        play(10, 64, keys.clone(), &[0], 1 << 21),
        play(10, 4, keys, &[0], 0),
        play(7, 16, nonces.clone(), &[2, 3], 1 << 21),
        play(7, 4, nonces, &[2, 3], 0),
    ];
    outcome("freshet-one-moved-slot", &got);
}

/// One dealer shares a false master, or a true one.
#[test]
fn a_false_master() {
    let play = |n: usize, delta: u32| {
        let c = committee(n, Seeds::Fixed("master"));
        let (mut w, p, checking) = World::start(&c, shape(2 * n, 2 * n, 2, 1), &[1]);
        let p = w.deal(p, |w, _, d| {
            let at = w.shape.master_at(&w.g);
            d.low[0][at] = add(d.low[0][at], delta);
        });
        let end = calm(&mut w, p, checking).unwrap();
        let (mut s, holders) = end.made.unwrap();
        let (signed, spoiled) = views(&c, &mut s, &holders);
        let (named, lost) = (end.named, 2 * n - signed - spoiled.len());
        format!("N = {n}, master off by {delta}: named {named:?}, {lost} of {} views have no nonce", 2 * n)
    };
    let got: Vec<_> = [4, 7, 10, 16].into_iter().flat_map(|n| [play(n, 1), play(n, 0)]).collect();
    outcome("freshet-false-master", &got);
}

/// The coordinator changes one value of w1 in each entry, or sends the true table. No party is corrupt.
#[test]
fn a_spoiled_table() {
    let play = |n: usize, flip: u8| {
        let c = committee(n, Seeds::Fixed("table"));
        let (all, d) = (c.all(), c.setting.f + 1);
        let (mut w, p, _) = World::start(&c, shape(n, n, 2, 1), &[]);
        let p = w.deal(p, |_, _, _| ());
        let (p, _) = w.check(p, as_sent);
        let (request, deal) = w.count(1, &all);
        let (p, echoes) = w.echo(p, &w.to_all(&request));
        let (p, _, columns) = w.spares(p, &relay(&w.g, &echoes));
        let (request, plan) = w.name(&deal, &w.sum(&deal, &all[..d]), &all[..d], &all);
        let (p, echoes) = w.plan(p, &w.to_all(&request));
        let (p, replies) = w.open(p, &relay(&w.g, &echoes));
        let mut request = w.table(&deal, &plan, &all, &replies).unwrap();
        request[SEED_LEN * d..].chunks_mut(ENTRY_LEN).for_each(|entry| entry[6] ^= flip);
        let (mut s, holders) = w.vouch(p, &request, &columns).unwrap();
        let (signed, spoiled) = views(&c, &mut s, &holders);
        let table = if flip == 0 { "true" } else { "false" };
        let vouches = holders.len();
        format!(
            "N = {n}, a {table} table: {vouches} vouch, {signed} views signed, {} notarized only",
            spoiled.len()
        )
    };
    let got: Vec<_> = [4, 7, 10].into_iter().flat_map(|n| [play(n, 8), play(n, 0)]).collect();
    outcome("freshet-spoiled-table", &got);
}

/// The first coefficient of the nonce lot that this seed gives. Its five layers lie 4,096 bytes apart.
fn first_coefficient(w: &World, i: usize, a: usize, seed: &[u32]) -> i32 {
    let input = [&w.sid[..], &[i as u8, (a >> 8) as u8, a as u8], &seed_bytes(seed, 0)].concat();
    let bytes = g_values(b"freshet/draw", &input, 4 * 4096 + 16, 0).0;
    let layer = |k: usize| {
        let v = u128::from_le_bytes(bytes[4096 * k..4096 * k + 16].try_into().unwrap());
        let size = draw::THRESHOLDS.partition_point(|&c| v >> 1 < c) as i32;
        NONCE_FIRST[k] * if v & 1 == 1 { -size } else { size }
    };
    (0..5).map(layer).sum()
}

/// The f corrupt dealers deal true lots. For each nonce lot they take the seed, among 2^bits, that gives the largest
/// first coefficient.
fn chosen_seeds(n: usize, count: usize, bits: u32) -> String {
    let c = committee(n, Seeds::Fixed("chosen seeds"));
    let (mut w, p, checking) = World::start(&c, shape(count, count, 1, 0), &c.all()[..c.setting.f]);
    let lots = w.shape.key_lots()..w.shape.lots(&w.g);
    let best = |(i, a): (usize, usize)| {
        let seed = |k: u32| [vec![k], vec![0; SEED - 1]].concat();
        let k = (0..1 << bits).max_by_key(|&k| first_coefficient(&w, i, a, &seed(k))).unwrap();
        (seed(k), first_coefficient(&w, i, a, &seed(k)))
    };
    let pairs = w.corrupt.iter().flat_map(|&i| lots.clone().map(move |a| (i, a))).collect();
    let found = side_by_side(pairs, best);
    let mean = found.iter().map(|x| x.1).sum::<i32>() / found.len() as i32;
    let p = w.deal(p, |w, i, d| {
        let mut fresh = g_values(b"fresh", &w.own(3, i).0, 0, fresh_count(&w.g, &w.shape)).1;
        for (a, (seed, _)) in lots.clone().zip(&found[lots.len() * (i - 1)..]) {
            fresh[SEED * a..SEED * (a + 1)].copy_from_slice(seed);
        }
        let mut chosen = Dealing::new(&w.g, &w.shape, &w.sid, i as u8, &fresh);
        let first = chosen.high[0][w.g.width() * lots.start];
        assert_eq!(mldsa::ring::centre(first), found[lots.len() * (i - 1)].1);
        for j in 0..w.g.setting.f {
            chosen.add_stream([&d.low[1 + j][..], &d.high[w.g.setting.slots + j]].concat());
        }
        *d = chosen;
    });
    let end = calm(&mut w, p, checking).unwrap();
    let (mut s, holders) = end.made.unwrap();
    let spoiled = views(&c, &mut s, &holders[..c.setting.t]).1.len();
    let named = end.named;
    format!(
        "N = {n}, best of 2^{bits} seeds, mean peak {mean}: named {named:?}, {spoiled} of {count} views spoiled"
    )
}

#[test]
#[ignore = "a search of some minutes, which the variant freshet-rotations runs"]
fn seeds_chosen_for_one_coefficient() {
    outcome("freshet-chosen-seeds", &[chosen_seeds(128, 48, 13), chosen_seeds(128, 48, 0)]);
}
