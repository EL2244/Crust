//! The driver of the benchmarks counts a Commit as online when a message waits for it.
#[allow(dead_code)]
mod common;

use glaze::session::{Group, Signer};
use glaze::{dealer, link, params};
use glaze_proof::{Fp, Params};
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting};
use std::sync::Arc;

const SEEDS: Seeds = Seeds::Fixed("stock");

fn signers() -> (Arc<Group>, Vec<Signer>) {
    let row = params::Row { per_block: 2, ..params::row(8, 8).unwrap() };
    let deal = |s| dealer::any::deal_for(row, Params::level192(), &SEEDS.get("deal", 0, s)).ok();
    let (g, keys) = (0..8).find_map(deal).unwrap();
    let signers = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    (g, signers)
}

/// Each block has a pass, but for this one.
fn fails(coins: &mut common::Dealt, block: usize) {
    common::into_window(coins);
    for k in 2 * block..2 * block + 2 {
        let key = coins.shares.iter().fold([Fp::ZERO; 3], |sum, s| link::add(sum, s[k].key));
        let (own, away) = (&mut coins.shares[0][k], Fp::new(params::P / 2));
        own.e += away;
        own.macs[0] = link::add(own.macs[0], link::scale(key, away));
    }
}

/// Rounds of Commit before a message and all rounds after one, for two messages on pools of these sizes. The first
/// block of the first pool has no pass, and all other blocks have one.
fn rounds(stock: usize, pools: &[usize]) -> (u64, u64) {
    let ((g, mut signers), seeds) = (signers(), SEEDS);
    let first_fails = |coins: &mut common::Dealt| fails(coins, 0);
    let (mut m, set, mut counts) = (Meter::new(8), Vec::from_iter(0..8), common::Counts::default());
    let (mut signed, s) = (0, &mut signers[..]);
    counts.stock = stock;
    for (pool, &blocks) in (0..).zip(pools) {
        let change: &dyn Fn(&mut common::Dealt) = if pool == 0 { &first_fails } else { &common::into_window };
        let pre = common::prepare_changed(&mut m, &g, s, &set, blocks, seeds, pool, change).unwrap();
        let mut next = 0;
        while signed < 2 && next < blocks {
            let at = &mut next;
            let made =
                common::sign_counting(&mut m, &g, s, &set, &pre, at, &[signed], seeds, pool, &mut counts);
            signed += made.is_ok() as u8;
        }
    }
    assert_eq!((signed, counts.blocks), (2, 3));
    assert_eq!(counts.ahead, m.of(Phase::Offline).rounds - 6 * pools.len() as u64);
    (m.of(Phase::Offline).rounds - 6 * pools.len() as u64, m.of(Phase::Online).rounds)
}

#[test]
fn a_commit_counts_as_online_once_the_stock_has_run_out() {
    assert_eq!([0, 1, 2, 3].map(|stock| rounds(stock, &[4])), [(3, 10), (2, 11), (4, 10), (4, 10)]);
}

#[test]
fn a_message_that_outlasts_its_pool_still_waits() {
    assert_eq!([0, 2].map(|stock| rounds(stock, &[1, 3])), [(3, 10), (3, 11)]);
}

/// A whole run on a pool of three blocks, of which one has no pass: its counts, its rows and those of the harness.
fn whole(make: common::Maker) -> (common::Counts, Vec<Row>, Vec<Row>, [u64; 2]) {
    let ((g, mut signers), mut m, set) = (signers(), Meter::new(8), Vec::from_iter(0..8));
    let c = common::sign_all(&mut m, &g, &mut signers, &set, (make, common::Plan::Whole(3, 2)), SEEDS);
    let (rounds, setting) = ([Phase::Offline, Phase::Online].map(|p| m.of(p).rounds), Setting::new(8, 8, 7));
    let rows = common::long_rows("glaze", &setting, std::slice::from_ref(&m), &[(&c, c.signed)]);
    let mut plain = harness::bench::rows("glaze", &setting, &[m]);
    plain.retain(|r| r.what != "rounds-offline" && !r.what.ends_with("-first"));
    (c, rows, plain, rounds)
}

#[test]
fn a_run_with_no_spare_pool_has_the_rows_of_the_harness() {
    let (c, rows, plain, _) = whole(|m, g, s, set, blocks, seeds, pool| {
        common::prepare_changed(m, g, s, set, blocks, seeds, pool, &|coins| fails(coins, 1))
    });
    assert_eq!((c.signed, c.blocks, c.ahead, c.spare), (2, 3, 3, 0));
    assert_eq!(
        rows.iter().map(Row::json).collect::<Vec<_>>(),
        plain.iter().map(Row::json).collect::<Vec<_>>()
    );
}

/// The last block has no pass, so the third message takes one block of a spare pool. Its Commit counts as online, and
/// the block costs a third of the first pool, in which all parties send and receive alike.
#[test]
fn a_whole_run_ends_its_last_message_on_a_spare_pool() {
    let (c, rows, plain, rounds) = whole(|m, g, s, set, blocks, seeds, pool| {
        let change =
            |coins: &mut common::Dealt| if pool == 0 { fails(coins, 2) } else { common::into_window(coins) };
        common::prepare_changed(m, g, s, set, blocks, seeds, pool, &change)
    });
    assert_eq!((c.signed, c.blocks, c.ahead, c.spare), (3, 4, 3, 1));
    assert_eq!(rounds, [6 + 3, 4 + 4 + 2 + 1 + 4]);
    let pool = &c.made.0;
    for (row, before) in rows.iter().zip(&plain) {
        let (what, more) = (&row.what[..], 9.0 * (row.value - before.value));
        let due = match what.trim_end_matches("-later").trim_end_matches("-offline") {
            "bytes" => pool.sent[0] as f64,
            "in-bytes" => pool.received[0] as f64,
            "coordinator-bytes" => pool.coordinator_sent as f64,
            "cpu-party-mean" => 1e3 * pool.cpu.iter().sum::<f64>() / 8.0,
            "cpu-coordinator" => 1e3 * pool.coordinator_cpu,
            "wall" => 1e3 * pool.wall,
            "cpu-party" => continue,
            _ => 0.0,
        };
        // Bytes are rounded to whole ones.
        assert!((more - due).abs() <= if row.unit == "B" { 2.0 } else { 1e-6 }, "{what}: {more} {due}");
    }
}
