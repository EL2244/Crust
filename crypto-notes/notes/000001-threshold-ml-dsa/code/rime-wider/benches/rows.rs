//! Benchmark rows: bytes, rounds and processor time of key generation (with the key check of every share) and of
//! signing, every signature by one signer set so that its busiest party signs each, each ending in stock verifiers.
//! cargo bench -p rime-wider --bench rows [-- quick | CELL ...], where a cell is ramp-T-of-N, ramp-T-of-N-M for a
//! family of M holder sets, groups-T-of-N, or bound-ramp-T-of-N for the ramp with bound sessions, in which the Offer for the
//! next session travels beside Commit. The cell groups-5-of-25 runs only when it is named: it has not been run,
//! and Load alone takes a party about two hours and 1.8 GB there (tests/largest_groups.rs). The
//! cell ramp-17-of-25 peaks at 9.3 to 10.0 GB (4 to 25 threads).
//! With the word keygen=whole, ramp-17-of-25-30000 generates its key, in about 100 minutes
//! on 25 cores. One Commit stands ready ahead of each message (store-pool), and that of a repeat counts as online.
#[allow(dead_code)]
#[path = "../examples/bound.rs"]
mod bound;

use bound::demo;
use harness::meter::thread_time;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row as Line, Setting, bench};
use rime_wider::Row;
use std::sync::atomic::Ordering;

/// The rows that the cell with all holder sets at 17 of 25 lacks: signing beside a party that keeps all its pieces, as
/// a party from Load does, its key check projected from a sample, and the bytes of key generation as sums.
fn with_pieces(design: &str, row: &Row, mut key: demo::Dealt, signatures: u64) {
    let n = row.parties();
    let base = || Setting::new(row.signers(), n, row.corrupt());
    let setting = base().with_text("keygen", "dealt").with_text("key-check", "signer sets used");
    let setting = setting.with_text("share", "one party keeps its pieces");
    let mut meter = Meter::new(n);
    key.keep_pieces(&mut meter).unwrap();
    demo::sign_all(&mut meter, row, &key.group, &key.parties, signatures, Seeds::Run(0), false).unwrap();
    // The other signers keep a share, so a mean over parties says nothing.
    let rows = bench::rows(design, &setting, &[meter]);
    rows.iter().filter(|r| !r.what.starts_with("cpu-party-mean")).for_each(Line::print);
    Line::exact(design, &setting, "store-pool", demo::waiting(row), "B").print();
    Line::exact(design, &setting, "verify-bytes", 3309, "B").print();
    let all = key.parties[0].sets();
    let sample: Vec<_> = all.iter().step_by(all.len().div_ceil(48)).copied().collect();
    let seconds =
        thread_time(|| key.parties[0].checked_in(&sample)).1 * all.len() as f64 / sample.len() as f64;
    let projected = base().with_text("run", "the key check, projected from 48 sets");
    Line::median(design, &projected, "cpu-party-keygen", &[(seconds, 1)]).print();
    let (sums, (sent, received)) = (base().with_text("run", "sums of lengths"), demo::keygen_bytes(row));
    Line::exact(design, &sums, "bytes-keygen", sent, "B").print();
    Line::exact(design, &sums, "in-bytes-keygen", received, "B").print();
    Line::exact(design, &sums, "coordinator-bytes-keygen", n * received, "B").print();
    Line::exact(design, &sums, "rounds-keygen", 8, "count").print();
}

fn main() {
    // The name of a cell, its row, the design's id, and the runs and signatures of a full bench.
    let mut cells: Vec<(String, Row, &str, usize, u64)> = Vec::new();
    for (t, n, family, runs, count) in [
        (7, 10, 0, 3, 200),
        (9, 13, 0, 3, 100),
        (13, 19, 0, 3, 400),
        (17, 25, 0, 1, 1000),
        (17, 25, 30_000, 1, 1000),
    ] {
        let name = if family == 0 { format!("ramp-{t}-of-{n}") } else { format!("ramp-{t}-of-{n}-{family}") };
        cells.push((name, Row::find(t, n, family).unwrap(), "rime-majority", runs, count));
    }
    for (t, n, runs, count) in [(7, 10, 3, 200), (9, 13, 3, 100)] {
        cells.push((
            format!("bound-ramp-{t}-of-{n}"),
            Row::find(t, n, 0).unwrap(),
            "rime-majority",
            runs,
            count,
        ));
    }
    for (t, n, runs, count) in [(3, 10, 3, 200), (3, 25, 3, 100), (3, 64, 1, 40), (5, 25, 1, 20)] {
        if let Some(row) = Row::find_form(2, t, n, 0, false) {
            cells.push((format!("groups-{t}-of-{n}"), row, "rime-few-of-many", runs, count));
        }
    }
    let args: Vec<String> = std::env::args().skip(1).filter(|a| a.contains("-of-")).collect();
    let mut first = true;
    for (name, row, design, runs, count) in cells {
        let chosen = if args.is_empty() {
            (!bench::quick() || first) && name != "groups-5-of-25"
        } else {
            // A cell is chosen by its name, or by what follows its form, as in 7-of-10.
            args.iter().any(|a| *a == name || name.ends_with(&format!("-{a}")))
        };
        first = false;
        if !chosen {
            continue;
        }
        let (repeats, signatures) = if bench::quick() { (1, 2) } else { (runs, count) };
        let mut setting = Setting::new(row.signers(), row.parties(), row.corrupt());
        if name.ends_with("-30000") {
            setting = setting.with("family", 30_000);
        }
        // At 17 of 25 a party's key check over its 735,471 sets takes hours (key_check_time in src/tests.rs),
        // so keys are dealt and checked on one set alone. Only the cell with a family obeys keygen=whole.
        // With all holder sets each party first streams its 735,471 pieces for that set and keeps none.
        let whole = row.family() != 0 && std::env::args().any(|a| a == "keygen=whole");
        let (partial, gated) = (name.starts_with("ramp-17-of-25") && !whole, name.starts_with("bound-"));
        if gated {
            setting = setting.with_text("sessions", "bound");
        }
        if whole {
            setting = setting.with_text("keygen", "whole");
        }
        if partial {
            setting = setting.with_text("keygen", "dealt").with_text("key-check", "signer sets used");
            if row.family() == 0 {
                // 735,471 pieces for each of 25 parties do not fit in memory, so each streams them once for its one set
                // and keeps that set's share, where a party from Load passes over all its pieces at each Flag.
                setting = setting.with_text("share", "cached for one set");
            }
        }
        // From 13 signers on the key check takes minutes, so no party runs it alone first.
        let long = row.signers() >= 13;
        let meter =
            || if long { Meter::new(row.parties()).with_long_steps() } else { Meter::new(row.parties()) };
        let mut meters: Vec<_> = (0..repeats).map(|_| meter()).collect();
        let (tried, mut fits, mut dealt) = (|| demo::TRIED.load(Ordering::Relaxed), Vec::new(), None);
        for (r, m) in meters.iter_mut().enumerate() {
            let before = tried();
            let (seeds, s) = (Seeds::Run(r as u64), demo::signer_set(&row, 0));
            if gated {
                let (g, parties) = bound::until(|k| bound::keygen(m, &row, seeds, k)).unwrap();
                bound::sign(m, &g, &parties, s, signatures, seeds).unwrap();
            } else if partial {
                dealt = Some(demo::run_checking(m, &row, signatures, seeds).unwrap());
            } else {
                demo::run_one_set(m, &row, signatures, seeds).unwrap();
            }
            fits.push((signatures as f64, tried() - before));
        }
        bench::report(design, &setting, &meters);
        // The share of attempts tried against the format whose sum fits it: the success of the hints and the bound.
        Line::mean(design, &setting, "format-success", "count", &fits).print();
        // Each session begins the online phase once.
        let sessions: Vec<_> =
            meters.iter().map(|m| (m.of(Phase::Online).begun as f64, signatures)).collect();
        Line::mean(design, &setting, "sessions", "count", &sessions).print();
        let pool = if gated { bound::waiting(&row) } else { demo::waiting(&row) };
        Line::exact(design, &setting, "store-pool", pool, "B").print();
        Line::exact(design, &setting, "verify-bytes", 3309, "B").print();
        if let Some(key) = dealt.filter(|_| row.family() == 0) {
            with_pieces(design, &row, key, signatures.min(200));
        }
    }
}
