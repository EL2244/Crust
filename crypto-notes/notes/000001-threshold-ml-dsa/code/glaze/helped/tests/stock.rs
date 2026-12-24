//! The drivers of the benchmark count a commitment that a message waits for as online, and the memory of their stock.
#[allow(dead_code)]
mod common;

use common::{Fail, Source, Task, ahead, dealt, keys, stock};
use glaze_helped::Layout;
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::seed::Seeds;
use harness::{Meter, Phase};

#[global_allocator]
static COUNT: stock::Count = stock::Count;

const SEEDS: Seeds = Seeds::Fixed("stock");
/// Coins outside the window, so that one message uses all blocks.
const NONE: Source = Source::Middle(4096);

/// Each of six blocks takes two rounds, and one more past the stock. The stock keeps over 12 kB an attempt.
macro_rules! play {
    ($size:expr, $run:expr, $sign:expr) => {{
        let (mut run, mut m) = ($run, Meter::new(5));
        let before = run.stored;
        run.stock.size = $size;
        assert!(matches!($sign(&mut run, &mut m), Err(Fail::Exhausted)));
        let early = if $size == 0 { 6 } else { $size as u64 };
        assert_eq!([Phase::Offline, Phase::Online].map(|p| m.of(p).rounds), [early, 18 - early]);
        assert!(run.stored - before >= 12_000 * 2 * $size && ($size > 0 || run.stored == before));
    }};
}

fn plan() -> rows::Plan {
    ahead::plan(rows::ahead().iter().find(|r| (r.kind, r.base.n) == (Kind::Ramp, 5)).unwrap())
}

#[test]
fn commitments_past_the_stock_count_as_online() {
    let (layout, none) = (Layout { blocks: 6, attempts: 2 }, |_, _: &mut _| {});
    let online = keys::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap());
    let made = keys::generated(&mut Meter::new(5), &online, SEEDS);
    let (set, active) = keys::sets(&online, 0);
    let own = keys::keys(&made.stores, &set, &active);
    let task = Task { approvers: 7, stores: &made.stores, ctx: b"", msg: b"m" };
    let masks = dealt::dealt(&dealt::plan(5, 11, 1), SEEDS);
    let helped = keys::generated(&mut Meter::new(5), &plan(), SEEDS);
    let (set, signers) = ahead::sets(&plan(), 0);
    let early = keys::keys(&helped.stores, &set, &signers);
    let shape = Shape { coin: false, series: 3, blocks: 2, attempts: 2 };
    for size in 0..4usize {
        let run = common::pool(&mut Meter::new(5), &own, layout, NONE, SEEDS, 0, &none).unwrap();
        play!(size, run, |r: &mut common::Run, m| r.sign(m, task));
        let run = dealt::pool(&mut Meter::new(5), &masks, layout, NONE, SEEDS, 0, &|_, _| {}).unwrap();
        play!(size, run, |r: &mut dealt::Run, m| r.sign(m, 7, b"", b"m"));
        let run = ahead::pool(&mut Meter::new(5), &early, shape, NONE, SEEDS, 0, &|_, _| {}).unwrap();
        play!(size, run, |r: &mut ahead::Run, m| r.sign(m, b"", b"m"));
    }
}

/// A call spends its series. The blocks that wait lie in other series, so no signer refuses one of them.
#[test]
fn a_call_drops_no_block_of_the_stock() {
    let made = keys::generated(&mut Meter::new(5), &plan(), SEEDS);
    let (set, signers) = ahead::sets(&plan(), 0);
    let own = keys::keys(&made.stores, &set, &signers);
    for coin in [false, true] {
        let (shape, mut m) = (Shape { coin, series: 8, blocks: 3, attempts: 2 }, Meter::new(5));
        let mut run = ahead::pool(&mut m, &own, shape, Source::Dealer, SEEDS, 0, &|_, _| {}).unwrap();
        run.stock.size = 3;
        let end = std::iter::repeat_with(|| run.sign(&mut m, b"", b"m")).find(Result::is_err);
        assert!(matches!(end, Some(Err(Fail::Exhausted))) && run.calls >= 3);
        assert!(run.taken.iter().all(|&x| x == 3));
    }
}

/// Each message finds the stock full again and waits for each block past it. The memory of the stock is that of its
/// first filling, and values formed ahead add to it. room counts the blocks that can wait, and call the rounds of a call.
macro_rules! messages {
    ($run:expr, $room:expr, $call:expr, $sign:expr) => {{
        let play = |ahead| {
            let (mut run, mut m) = ($run, Meter::new(5));
            let (ready, mut stored, mut messages, mut waits) = (run.stored, None, 0, 0);
            (run.stock.size, run.ahead) = (2, ahead);
            let counts = |m: &Meter| {
                [m.of(Phase::Offline).rounds, m.of(Phase::Online).rounds, m.of(Phase::Online).begun]
            };
            loop {
                let (before, calls, waiting) = (counts(&m), run.calls, run.stock.waiting.len() as u64);
                let full = 2.min($room(&run) as u64);
                let end = $sign(&mut run, &mut m);
                let [early, rounds, blocks] = [0, 1, 2].map(|x| counts(&m)[x] - before[x]);
                let late = blocks.saturating_sub(full);
                assert_eq!(
                    [early, rounds],
                    [full - waiting, 2 * blocks + $call * (run.calls - calls) + late]
                );
                assert_eq!(*stored.get_or_insert(run.stored), run.stored);
                if end.is_err() {
                    break;
                }
                (messages, waits) = (messages + 1, waits + if messages > 0 { late } else { 0 });
            }
            assert!(messages >= 3 && waits > 0, "{messages} {waits}");
            run.stored - ready
        };
        assert!(play(true) > play(false) + 2 * 8_000);
    }};
}

#[test]
fn the_stock_is_filled_before_each_message() {
    let (layout, coins) = (Layout { blocks: 24, attempts: 1 }, Source::Dealer);
    let online = keys::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap());
    let made = keys::generated(&mut Meter::new(5), &online, SEEDS);
    let (set, active) = keys::sets(&online, 0);
    let own = keys::keys(&made.stores, &set, &active);
    let task = Task { approvers: 7, stores: &made.stores, ctx: b"", msg: b"m" };
    messages!(
        common::pool(&mut Meter::new(5), &own, layout, coins, SEEDS, 0, &|_, _| {}).unwrap(),
        |r: &common::Run| r.stock.waiting.len() + layout.blocks - r.next,
        2,
        |r: &mut common::Run, m| r.sign(m, task)
    );
    let masks = dealt::dealt(&dealt::plan(5, 11, 1), SEEDS);
    messages!(
        dealt::pool(&mut Meter::new(5), &masks, layout, coins, SEEDS, 0, &|_, _| {}).unwrap(),
        |r: &dealt::Run| r.stock.waiting.len() + layout.blocks - r.next,
        2,
        |r: &mut dealt::Run, m| r.sign(m, 7, b"", b"m")
    );
    let helped = keys::generated(&mut Meter::new(5), &plan(), SEEDS);
    let (set, signers) = ahead::sets(&plan(), 0);
    let early = keys::keys(&helped.stores, &set, &signers);
    for coin in [false, true] {
        let shape = Shape { coin, series: 10, blocks: 4, attempts: 1 };
        let open = |r: &ahead::Run, x| r.taken[x] < 4 || r.stock.waiting.iter().any(|w| w.0 / 4 == x);
        messages!(
            ahead::pool(&mut Meter::new(5), &early, shape, coins, SEEDS, 0, &|_, _| {}).unwrap(),
            |r: &ahead::Run| (0..10).filter(|&x| open(r, x)).count(),
            if coin { 5 } else { 3 },
            |r: &mut ahead::Run, m| r.sign(m, b"", b"m")
        );
    }
}

/// A run that ends at the key check has three rounds, and counts toward the key that passes.
#[test]
fn runs_of_key_generation_are_counted() {
    let runs = [0, 1, 2, 3].map(|r| {
        let mut m = Meter::new(5);
        let runs = keys::counted(&mut m, &plan(), Seeds::Run(r)).1;
        assert_eq!(m.of(Phase::Keygen).rounds, 5 + 3 * (runs - 1));
        runs
    });
    assert_eq!(runs.iter().sum::<u64>(), 5);
}
