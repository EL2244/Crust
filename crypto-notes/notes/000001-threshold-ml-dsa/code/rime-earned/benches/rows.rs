//! Benchmark rows. The words row=N and T-of-N select rows, and matrix=stored takes the matrix of a stored file, which
//! spares the maker. Sessions run on keys from the short key check, which changes no byte and no step of signing, and
//! the time of the whole check is projected from a part. The word check=whole takes one key on the row itself, with
//! the whole check of each party in turn on all cores. Three spare sessions, or more after a wait, stand ready before
//! each later message, and three when the count ends (under quick, three or more). A first signature starts from new
//! processes with none. tests/common/counted.rs tells how sessions open. On pieces the rows on key generation hold
//! the run that passed its check, and runs-keygen counts all runs.
#[path = "../tests/common/mod.rs"]
mod common;
mod heap;

use common::Keys;
use common::world::{LEAD, World, ids};
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use rime_earned::{FILE_BYTES, Kind};
use std::time::Instant;

const DESIGN: &str = "rime-earned";
const SPARE: usize = 3;

fn word(name: &str) -> Option<String> {
    std::env::args().find_map(|a| a.strip_prefix(&format!("{name}=")).map(str::to_string))
}
fn setting(row: &rime_earned::Row, key: &str) -> Setting {
    let (t, format) = (row.threshold(), if row.format() == mldsa::Set::MlDsa65 { 65 } else { 87 });
    let (number, stored) = common::shown(row.number());
    let plain = Setting::new(t, row.parties(), t - 1)
        .with("row", number)
        .with("format", format)
        .with_text("key", key);
    if stored { plain.with_text("matrix", "stored") } else { plain }
}
/// The most that one party has of a count over both phases of signing.
fn most(meter: &Meter, of: impl Fn(&harness::meter::Tally, usize) -> f64) -> f64 {
    let (a, b) = (meter.of(Phase::Offline), meter.of(Phase::Online));
    (0..a.sent.len()).map(|i| of(a, i) + of(b, i)).fold(0.0, f64::max)
}
/// First signatures after a start of all signers: bytes sent and received, rounds and waits.
fn starts(w: &mut World, set: u64, count: u64, out: &mut [Vec<(f64, u64)>; 4]) {
    w.spare = 0;
    for a in 0..count {
        w.crash(set);
        let (mut meter, waits) = (Meter::new(w.hosts.len()), w.waits);
        w.counted(&mut meter, set, &a.to_le_bytes()).expect("a signature");
        out[0].push((most(&meter, |x, i| x.sent[i] as f64), 1));
        out[1].push((most(&meter, |x, i| x.received[i] as f64), 1));
        out[2].push((meter.of(Phase::Online).rounds as f64, 1));
        out[3].push(((w.waits - waits) as f64, 1));
    }
}
/// The bytes of the heap that the busiest signer frees for each spare session that expires: state and stored replies.
fn pool(w: &mut World, set: u64) -> f64 {
    let stock = std::mem::take(&mut w.stock);
    let freed = ids(set).into_iter().enumerate().map(|(place, i)| {
        let handles: Vec<_> = stock.iter().map(|s| s.1.handle(place).expect("a handle")).collect();
        heap::freed(|| handles.iter().for_each(|cm| w.host(i).expire(&LEAD, cm)))
    });
    freed.max().expect("a signer") as f64 / stock.len() as f64
}
/// Signs on the row of a number. If whole is set, each party runs its key check on all cores.
fn measure(number: u8, key: &str, repeats: u64, signatures: u64, firsts: u64, whole: bool) {
    let row = rime_earned::Row::find(number).expect("a row");
    let (n, set) = (row.parties(), (1 << row.threshold()) - 1);
    let plain = if whole { setting(&row, key).with_text("check", "whole") } else { setting(&row, key) };
    let setting = plain.clone().with("spare", SPARE);
    let (mut meters, mut made, mut counts) = (Vec::new(), Vec::new(), [const { Vec::new() }; 4]);
    let (mut first, mut loads, mut sets) = ([const { Vec::new() }; 4], Vec::new(), Vec::new());
    let (mut public, mut last, mut signed, mut held) = (Vec::new(), Vec::new(), 0, [const { Vec::new() }; 3]);
    let (mut makes, mut runs) = (Vec::new(), Vec::new());
    let mut peak = 0;
    for repeat in 0..repeats {
        let (seeds, threads) = (Seeds::Run(repeat), if whole { common::cores() as u64 } else { 1 });
        let new = || if whole { Meter::new(n).with_threaded_parties() } else { Meter::new(n) };
        let (keys, mut making, tries) = Keys::passing(new, number, seeds, threads).expect("a key");
        runs.push((tries as f64, 1));
        drop(keys.signer(0));
        let start = Instant::now();
        let signer = keys.signer(0);
        loads.push((start.elapsed().as_secs_f64(), 1));
        if row.kind() != Kind::Fixed {
            let start = Instant::now();
            assert!(rime_earned::plays::forms(&signer, set));
            sets.push((start.elapsed().as_secs_f64(), 1));
        }
        let start = Instant::now();
        let file = keys.file(if repeat == 0 { 1 } else { common::cores() });
        makes.push((start.elapsed().as_secs_f64(), 1));
        let mut w = World::metered(&mut making, &keys, &file, seeds, SPARE);
        w.hand_file(&mut making);
        made.push(making);
        w.meet(set);
        w.ready(&mut Meter::new(n), set).expect("spare sessions");
        let mut meter = Meter::new(n);
        let cap = signatures + if bench::quick() { signatures } else { 200 };
        let run = w.steady(&mut meter, set, signatures, cap).expect("signatures");
        assert!(bench::quick() || w.stock.len() == SPARE, "no surplus is left");
        (signed, last) = (run.made, run.last);
        meter.store(keys.stored() + FILE_BYTES);
        let each = [w.used * row.attempts() as u64, w.used, w.asks, w.waits];
        counts.iter_mut().zip(each).for_each(|(list, x)| list.push((x as f64, signed)));
        public = w.coordinator.group().public_key().to_vec();
        meters.push(meter);
        let each = [pool(&mut w, set) * run.held as f64, run.held as f64, run.past as f64];
        held.iter_mut().zip(each).for_each(|(list, x)| list.push((x, signed)));
        peak = peak.max(run.most as usize);
        starts(&mut w, set, firsts, &mut first);
    }
    let later = bench::rows(DESIGN, &setting, &meters);
    later.iter().filter(|r| !r.what.ends_with("-first")).for_each(Row::print);
    for (what, list) in ["attempts", "sessions", "responses", "waits"].iter().zip(&counts) {
        Row::mean(DESIGN, &setting, what, "count", list).print();
    }
    for ((what, unit), list) in
        [("store-pool", "B"), ("stock-mean", "count"), ("past-stock", "count")].iter().zip(&held)
    {
        Row::mean(DESIGN, &setting, what, unit, list).print();
    }
    Row::exact(DESIGN, &setting, "stock-most", peak, "count").print();
    let names =
        [("bytes-first", "B"), ("in-bytes-first", "B"), ("rounds-first", "count"), ("waits-first", "count")];
    for ((what, unit), list) in names.iter().zip(&first) {
        Row::mean(DESIGN, &plain.clone().with("spare", 0), what, unit, list).print();
    }
    let check = if row.samples() > 0 { "short" } else { "none" };
    let checked = if whole { plain.clone() } else { plain.clone().with_text("check", check) };
    // Under whole the path ran on all cores, so it is left out.
    bench::rows(DESIGN, &checked, &made)
        .iter()
        .filter(|r| !whole || r.what != "wall-keygen")
        .for_each(Row::print);
    if row.kind() == Kind::Pieces && row.samples() > 0 {
        Row::mean(DESIGN, &checked, "runs-keygen", "count", &runs).print();
    }
    Row::median(DESIGN, &plain, "wall-load", &loads).print();
    if !sets.is_empty() {
        Row::median(DESIGN, &plain, "wall-new-set", &sets).print();
    }
    if number < 96 {
        Row::median(DESIGN, &plain, "wall-make", &makes[..1]).print();
    }
    Row::exact(DESIGN, &plain, "file-bytes", FILE_BYTES, "B").print();
    Row::exact(DESIGN, &plain, "verify-bytes", last.len(), "B").print();
    let message = (signed - 1).to_le_bytes();
    Row::time(DESIGN, &plain, "verify-time", || harness::stock::ml_dsa(&public, b"", &message, &last))
        .print();
}
/// The time of the whole key check of one party, on the row with its full sample.
fn check(number: u8, key: &str) {
    let row = rime_earned::Row::find(number).expect("a row");
    let seconds = match row.kind() {
        Kind::Fixed => common::fixed::check_seconds(&row, 1 << 17),
        Kind::Pieces if row.samples() > 0 => common::pieces::check_seconds(&row, 1 << 14),
        _ => return,
    };
    let projected = setting(&row, key).with_text("run", "one run of the key check, projected from a part");
    Row::median(DESIGN, &projected, "cpu-party-keygen", &[(seconds, 1)]).print();
}

fn main() {
    if bench::quick() {
        measure(203, "for tests", 1, 1, 1, true);
        return measure(96 + 10, "narrower", 1, 3, 1, false);
    }
    let base = if word("matrix").as_deref() == Some("stored") { 96 } else { 64 };
    let rows = [
        (1, "rated", 5, 60, 6),
        (2, "rated", 6, 40, 2),
        (5, "rated", 5, 60, 6),
        (9, "wider", 5, 60, 4),
        (10, "narrower", 5, 60, 6),
        (12, "narrower", 2, 150, 3),
        (13, "narrower, groups of three", 5, 60, 3),
        (14, "narrower, groups of five", 8, 35, 2),
        (17, "narrower, groups of three", 6, 40, 2),
    ];
    let mut ran = false;
    for (number, key, repeats, signatures, firsts) in rows {
        let row = rime_earned::Row::find(number).expect("a row");
        let named = word("row").is_none_or(|x| x == number.to_string());
        if named && !bench::cells(&[(row.threshold(), row.parties())]).is_empty() {
            if word("check").as_deref() != Some("whole") {
                measure(base + number, key, repeats, signatures, firsts, false);
                check(number, key);
                ran = true;
            } else if row.samples() > 0 {
                measure(number, key, 1, repeats * signatures, repeats * firsts, true);
                ran = true;
            }
        }
    }
    assert!(ran || word("row").is_none(), "the words name no row");
}
