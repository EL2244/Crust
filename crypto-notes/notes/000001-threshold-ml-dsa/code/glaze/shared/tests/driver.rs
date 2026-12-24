//! The driver of demo and benchmark takes the next block after a refusal at its turn. The strict form ends
//! there. A refused Commit of the stock ends both. Past a stock of one or more, a Commit counts as online.
#[allow(dead_code)]
mod common;
use common::{Fail, Run, Source, bound, rig, stock};
use harness::Meter;
use harness::meter::Phase;
use harness::seed::Seeds;
use pingo::Abort;
use pingo::bound::Form;
use pingo::engine::Layout;

#[global_allocator]
static COUNT: stock::Count = stock::Count;

/// A pool, with a meter on which the first request to one signer at a step after the message loses its last byte.
fn tampered(strict: bool, step: usize) -> (Meter, Run) {
    let (mut meter, layout) = (Meter::new(7), Layout { blocks: 8, attempts: 6 });
    let seeds = Seeds::Fixed("driver");
    let mut run =
        common::pool(&mut meter, rig::small(), layout, Source::Engine, seeds, 0, &|_, _| {}).expect("a pool");
    run.strict = strict;
    let mut first = true;
    meter.tamper(move |hop, mut bytes| {
        if first && hop.phase == Phase::Online && hop.step == step && !hop.from_party {
            first = false;
            bytes.pop();
        }
        Some(bytes)
    });
    (meter, run)
}

#[test]
fn a_refusal_costs_one_block() {
    for (step, name) in ["reveal", "score", "prove", "answer"].into_iter().enumerate() {
        let (mut meter, mut run) = tampered(true, step);
        let end = run.sign(&mut meter, rig::CTX, rig::MSG);
        assert!(matches!(end, Err(Fail::Party(at, ..)) if at == name) && run.refused == 0, "{name}");
        let (mut meter, mut run) = tampered(false, step);
        assert!(run.sign(&mut meter, rig::CTX, rig::MSG).is_ok() && run.refused == 1, "{name}");
    }
}

/// After the refusal no signer holds a state of the block. One that did would call the short request
/// malformed, apart from an idle signer in the first case, which refuses Score in each state.
#[test]
fn a_refused_block_is_closed_at_each_signer() {
    for step in [0, 2] {
        let (mut meter, mut run) = tampered(false, step);
        while run.refused == 0 {
            run.block(&mut meter, rig::CTX, rig::MSG).expect("a block");
        }
        let b = (run.next as u16 - 1).to_le_bytes();
        for place in 0..5 {
            let pool = run.at(place);
            let end = if step == 0 { pool.score(&b, &[0; 32]) } else { pool.answer(&b) };
            assert_eq!(end.err(), Some(Abort::Refused), "{step} {place}");
        }
    }
}

/// No attempt passes, so one message uses all five blocks. Each takes two rounds, and one more past the stock.
#[test]
fn commitments_past_the_stock_count_as_online() {
    macro_rules! play {
        ($run:expr, $size:expr) => {{
            let (mut run, mut meter) = ($run, Meter::new(7));
            let before = run.stored;
            run.stock.size = $size;
            assert!(matches!(run.sign(&mut meter, rig::CTX, rig::MSG), Err(Fail::Exhausted)));
            let ahead = if $size == 0 { 5 } else { $size as u64 };
            assert_eq!([Phase::Offline, Phase::Online].map(|p| meter.of(p).rounds), [ahead, 15 - ahead]);
            // About 16 kB for each attempt at a signer that is active in all blocks of the stock.
            let each = (run.stored - before) / (3 * $size).max(1);
            assert!(($size == 0 && each == 0) || (15_000..17_000).contains(&each), "{each}");
        }};
    }
    for size in 0..4usize {
        play!(rig::ready(5, 3, Source::Middle(4096), &|_, _| {}), size);
        for form in [Form::Bound, Form::Late] {
            play!(
                bound::pool(
                    &mut Meter::new(7),
                    &bound::bind_as(rig::small(), form),
                    Layout { blocks: 5, attempts: 3 },
                    Source::Middle(4096),
                    Seeds::Fixed("rig"),
                    0,
                    false
                )
                .unwrap(),
                size
            );
        }
    }
}

/// A stock changes no signature.
#[test]
fn a_stock_signs_as_the_plain_order_does() {
    let signed = |size| {
        let (mut run, mut meter) = (rig::ready(12, 2, Source::Dealer, &|_, _| {}), Meter::new(7));
        run.stock.size = size;
        std::iter::from_fn(|| run.sign(&mut meter, rig::CTX, rig::MSG).ok()).collect::<Vec<_>>()
    };
    assert!(!signed(0).is_empty() && signed(0) == signed(2));
}

/// Each message finds the stock full again and waits for each block past it. The memory of the stock is that of its
/// first filling, and points taken ahead add over 8 kB for each block.
#[test]
fn the_stock_is_filled_before_each_message() {
    macro_rules! play {
        ($run:expr, $ahead:expr) => {{
            let (mut run, mut m) = ($run, Meter::new(7));
            let (ready, mut stored, mut messages, mut waits) = (run.stored, None, 0, 0);
            (run.stock.size, run.ahead) = (2, $ahead);
            let counts = |m: &Meter| {
                [m.of(Phase::Offline).rounds, m.of(Phase::Online).rounds, m.of(Phase::Online).begun]
            };
            loop {
                let (before, calls, waiting) = (counts(&m), run.calls, run.stock.waiting.len() as u64);
                let full = 2.min(waiting + (run.layout.blocks - run.next) as u64);
                let end = run.sign(&mut m, rig::CTX, rig::MSG);
                let [early, rounds, blocks] = [0, 1, 2].map(|x| counts(&m)[x] - before[x]);
                let late = blocks.saturating_sub(full);
                assert_eq!([early, rounds], [full - waiting, 2 * (blocks + run.calls - calls) + late]);
                assert_eq!(*stored.get_or_insert(run.stored), run.stored);
                if end.is_err() {
                    break;
                }
                (messages, waits) = (messages + 1, waits + if messages > 0 { late } else { 0 });
            }
            assert!(messages >= 3 && waits > 0, "{messages} {waits}");
            run.stored - ready
        }};
    }
    let plain = |ahead| play!(rig::ready(24, 1, Source::Dealer, &|_, _| {}), ahead);
    assert!(plain(true) > plain(false) + 2 * 8_000);
    for form in [Form::Bound, Form::Late] {
        let bound = |ahead| play!(bound::ready_as(form, 24, 1, Source::Dealer), ahead);
        assert!(bound(true) > bound(false) + 2 * 8_000);
    }
}

/// Approvals take did, kid and set from the record that the caller files, so a pool on other ones refuses them.
#[test]
fn approvals_follow_the_filed_record() {
    macro_rules! play {
        ($run:expr) => {{
            let (g, set) = (rig::small()[0].group(), rig::small()[0].set());
            for (names, set, signs) in [
                (([0; 64], g.kid), set, false),
                ((g.did, [0; 64]), set, false),
                ((g.did, g.kid), &[0, 1, 3, 5, 6][..], false),
                ((g.did, g.kid), set, true),
            ] {
                let mut run = $run;
                run.file(&names, set);
                match run.sign(&mut Meter::new(7), rig::CTX, rig::MSG) {
                    Err(Fail::Party("reveal", ..)) => assert!(!signs),
                    end => assert!(signs && end.is_ok()),
                }
            }
        }};
    }
    play!(rig::ready(8, 2, Source::Middle(0), &|_, _| {}));
    play!(bound::ready_as(Form::Bound, 8, 2, Source::Middle(0)));
    play!(bound::ready_as(Form::Late, 8, 2, Source::Middle(0)));
    for (at, signs) in [(0, false), (1, false), (2, false), (3, true)] {
        let mut run = rig::passing();
        let (mut did, mut kid, mut set) = (run.group.did, run.group.kid, run.set.clone());
        (kid[0], set[1]) = (kid[0] ^ (at == 0) as u8, set[1] - (at == 1) as usize);
        did[0] ^= (at == 2) as u8;
        run.file(&(did, kid), &set);
        let each = run.before_reveal(0).1;
        assert_eq!(run.reveals(&each).is_ok(), signs);
    }
}
