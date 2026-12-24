//! Benchmark rows: bytes, rounds and processor time of key generation and signing, each run ending in stock verifiers.
//! One session is committed ahead of each message, and the row store-pool is what a signer keeps of it in memory.
//! cargo bench -p rime --bench rows [-- quick | T-of-N ...]
#![allow(unsafe_code)]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use harness::seed::Seeds;
use harness::stock;
use harness::{Meter, Phase, Row, Setting, bench};
use rime::{Options, Suite};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static FREED: Cell<usize> = const { Cell::new(0) };
}
/// The system's allocator, which counts the bytes that a thread frees.
struct Counting;
// SAFETY: each call passes its arguments on to System.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, old: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        unsafe { System.realloc(old, layout, size) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        FREED.set(FREED.get() + layout.size());
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Counting = Counting;

fn main() {
    let (repeats, signatures) = if bench::quick() { (1, 2) } else { (3, 300) };
    let small = vec![(2, 3), (3, 5), (4, 5), (5, 5)];
    // The identifiers of the map. The setting names ML-DSA-87 where a design's default is ML-DSA-65, and the form of
    // rime-87 with share estimates.
    let designs = [
        ("rime", Some(65), "", Suite::Masked65, small.clone()),
        ("rime-flags", Some(65), "", Suite::Flags65, small.clone()),
        ("rime", Some(87), "", Suite::Masked87, small.clone()),
        ("rime-flags", Some(87), "", Suite::Flags87, small.clone()),
        ("rime-gauss", None, "", Suite::Gaussian65, small.clone()),
        ("rime-87", None, "", Suite::Gaussian87, small.clone()),
        ("rime-open", None, "", Suite::Open65, small.clone()),
        ("rime-hints", None, "", Suite::Estimates65, vec![(3, 5), (4, 5), (5, 7), (7, 10)]),
        ("rime-87", None, "estimates", Suite::Estimates87, vec![(5, 7), (7, 10)]),
        ("rime-repair", Some(65), "", Suite::Seeded65, vec![(2, 3), (3, 5), (4, 5)]),
        ("rime-stamp", None, "", Suite::Stamped87, vec![(2, 3), (3, 5), (4, 5)]),
        ("rime-gadget", None, "", Suite::Plain87, vec![(2, 3), (3, 5), (4, 5)]),
        ("rime-clear", None, "", Suite::Clear65, small.clone()),
        ("rime-clear", Some(87), "", Suite::Clear87, small.clone()),
        ("rime", Some(65), "shaped", Suite::Shaped65, small.clone()),
        ("rime-flags", Some(65), "shaped", Suite::ShapedFlags65, small.clone()),
        ("rime", Some(87), "shaped", Suite::Shaped87, small.clone()),
        ("rime-flags", Some(87), "shaped", Suite::ShapedFlags87, small.clone()),
    ];
    for (design, set, form, suite, cells) in designs {
        for (t, n) in bench::cells(&cells) {
            let mut setting = Setting::new(t, n, t - 1);
            if let Some(set) = set {
                setting = setting.with("set", set);
            }
            if !form.is_empty() {
                setting = setting.with_text("form", form);
            }
            let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
            let mut made = None;
            for (r, m) in meters.iter_mut().enumerate() {
                // Shaped nonces take bound sessions alone.
                let bound = form == "shaped";
                made =
                    Some(common::run_made(m, suite, bound, t, n, signatures, Seeds::Run(r as u64)).unwrap());
            }
            report(design, &setting, &meters, t);
            pool_row(design, &setting, suite, Options { bound: form == "shaped", ..PLAIN }, t, n, 0);
            verify_rows(design, &setting, suite, &made.unwrap());
        }
        if bench::quick() {
            break;
        }
    }
    // The clear form with outcomes first (mode 1).
    for (set, suite) in [(None, Suite::Clear65), (Some(87), Suite::Clear87)] {
        for (t, n) in bench::cells(&small) {
            let mut setting = Setting::new(t, n, t - 1).with_text("form", "outcomes first");
            if let Some(set) = set {
                setting = setting.with("set", set);
            }
            let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
            let mut made = None;
            for (r, m) in meters.iter_mut().enumerate() {
                made = Some(common::run_clear(m, suite, t, n, 1, signatures, Seeds::Run(r as u64)).unwrap());
            }
            report("rime-clear", &setting, &meters, t);
            pool_row("rime-clear", &setting, suite, PLAIN, t, n, 1);
            verify_rows("rime-clear", &setting, suite, &made.unwrap());
        }
        if bench::quick() {
            break;
        }
    }
    // Two signers in one round trip, with the coordinator beside one of them.
    for set in [65, 87] {
        let suite = if set == 65 { Suite::Masked65 } else { Suite::Masked87 };
        for (t, n) in bench::cells(&[(2, 2), (2, 3)]) {
            let setting = Setting::new(t, n, 1).with("set", set);
            let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
            let mut made = None;
            for (r, m) in meters.iter_mut().enumerate() {
                let (data, parties) = common::keygen(m, suite, false, t, n, Seeds::Run(r as u64)).unwrap();
                let pair = common::sign_pair(m, &data, &parties, [0, 1], signatures, Seeds::Run(r as u64));
                made = Some(pair.unwrap());
            }
            report("rime-pair", &setting, &meters, t);
            pool_row("rime-pair", &setting, suite, PLAIN, t, n, 0);
            verify_rows("rime-pair", &setting, suite, &made.unwrap());
        }
        if bench::quick() {
            return;
        }
    }
    // The options: a description that names fewer attempts than the row's, and a signer beside the coordinator that
    // answers first.
    let (small, first) = ("small session", "local signer first");
    let options = [
        ("rime", small, 65, 28, vec![(3, 5)]),
        ("rime-pair", "", 65, 6, vec![(2, 3)]),
        ("rime-pair", "", 65, 4, vec![(2, 3)]),
        ("rime", first, 65, 0, vec![(3, 5), (4, 5), (5, 5)]),
        ("rime", first, 87, 0, vec![(3, 5), (4, 5), (5, 5)]),
        ("rime", first, 65, 28, vec![(3, 5)]),
    ];
    for (design, option, set, attempts, cells) in options {
        let suite = if set == 65 { Suite::Masked65 } else { Suite::Masked87 };
        for (t, n) in bench::cells(&cells) {
            let mut setting = Setting::new(t, n, t - 1).with("set", set);
            if attempts != 0 {
                setting = setting.with("K", attempts.into());
            }
            if !option.is_empty() {
                setting = setting.with_text("option", option);
            }
            let options = Options { bound: false, wanted: option == first, attempts };
            let signers: Vec<usize> = (0..t).collect();
            let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
            for (r, m) in meters.iter_mut().enumerate() {
                let seeds = Seeds::Run(r as u64);
                let (data, mut parties) = common::keygen_with(m, suite, options, t, n, seeds).unwrap();
                let made = match (t, options.wanted) {
                    (2, _) => common::sign_pair(m, &data, &parties, [0, 1], signatures, seeds),
                    (_, true) => common::first::sign(m, &data, &parties, &signers, signatures, seeds),
                    _ => common::sign_made(m, &data, &mut parties, &signers, signatures, seeds),
                };
                made.unwrap();
            }
            report(design, &setting, &meters, t);
            pool_row(design, &setting, suite, options, t, n, 0);
        }
    }
}

const PLAIN: Options = Options { bound: false, wanted: false, attempts: 0 };

/// The bytes of a committed session and the next offer, which dropping them frees.
fn pool_row(design: &str, setting: &Setting, suite: Suite, options: Options, t: usize, n: usize, mode: u8) {
    let (data, parties) =
        common::keygen_with(&mut Meter::new(n), suite, options, t, n, Seeds::Run(0)).unwrap();
    let (state, before) = (common::waiting::state(&data, &parties, t, mode).unwrap(), FREED.get());
    drop(state);
    Row::exact(design, setting, "store-pool", FREED.get() - before, "B").print();
}

/// The rows of the harness, where the first Offer, one round that begins the phase once more, has a row of its own.
/// In the open and clear forms suspects make way for other parties, so the mean time is that of the t places of signers.
fn report(design: &str, setting: &Setting, runs: &[Meter], t: usize) {
    let turns = matches!(design, "rime-open" | "rime-clear");
    for row in bench::rows(design, setting, runs) {
        let phases: &[Phase] = match row.what.as_str() {
            "cpu-party-mean" => &[Phase::Offline, Phase::Online],
            "cpu-party-mean-online" => &[Phase::Online],
            "cpu-party-mean-offline" => &[Phase::Offline],
            _ => &[],
        };
        if turns && !phases.is_empty() {
            let each = |m: &Meter| (common::place_time(m, phases, t), row.runs / runs.len() as u64);
            Row::median(design, setting, &row.what, &runs.iter().map(each).collect::<Vec<_>>()).print();
            continue;
        }
        if row.what != "rounds-offline" {
            row.print();
            continue;
        }
        let later = |m: &Meter| ((m.of(Phase::Offline).rounds - 1) as f64, m.of(Phase::Offline).begun - 1);
        Row::mean(design, setting, &row.what, "count", &runs.iter().map(later).collect::<Vec<_>>()).print();
        Row::exact(design, setting, "rounds-offer", 1, "count").print();
    }
}

/// The rows of the verifier, from the last signature that the run made: its bytes, the key's bytes, and the time of
/// one verification with the key decoded each time.
fn verify_rows(design: &str, setting: &Setting, suite: Suite, made: &common::Made) {
    Row::exact(design, setting, "verify-bytes", made.signature.len(), "B").print();
    Row::exact(design, setting, "pk-bytes", made.pk.len(), "B").print();
    let verify = || {
        if suite == Suite::Stamped87 {
            rime::verify_stamped(&made.pk, b"", &made.message, &made.signature)
        } else {
            stock::ml_dsa(&made.pk, &made.ctx, &made.message, &made.signature)
        }
    };
    assert!(verify());
    Row::time(design, setting, "verify-time", verify).print();
}
