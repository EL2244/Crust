//! Costs of one view over the ideal dealer, on one thread. Identity signatures are left out of the times of votes and
//! of gathering, since lists of votes pay them too. Liars are read first, and the receiver has no suspects.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/support/mod.rs"]
mod support;

use common::lie::*;
use common::*;
use freshet::steer::Steer;
use freshet::{Claim, FINAL_LEN, Rows, SIG_LEN, label};
use harness::seed::Seeds;
use harness::{Row, Setting, bench};
use nilas::list::Basis;
use std::time::Instant;

const ID: &str = "freshet";
type Samples = Vec<(f64, u64)>;

fn timed<T>(into: &mut Samples, count: usize, call: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let out = call();
    into.push((start.elapsed().as_secs_f64(), count as u64));
    out
}

/// Reads votes until the first lock opens.
fn first_lock(c: &Committee, s: &Session, m: &[u8], votes: &Votes) -> usize {
    let (mut rows, order) = (Rows::new(&c.setting, &s.table.tab, m), order(votes));
    for (i, vote) in votes {
        rows.add(&c.setting, *i, vote).unwrap();
        if rows.open(&c.setting, &order).is_some() {
            return rows.tally.tests;
        }
    }
    panic!("the lock stayed closed")
}

fn main() {
    support::rows::print();
    let cells = [(3, 4), (7, 10), (17, 25), (25, 37), (43, 64), (67, 100)];
    let count = if bench::quick() { 8 } else { 256 };
    for (t, n) in bench::cells(&cells) {
        let c = committee(n, Seeds::Run(0));
        let (mut s, p, f) = (session(&c, count, count), &c.setting, c.setting.f);
        let cell = Setting::new(t, n, f);
        let sizes = [
            ("vote-bytes-notarize", SIG_LEN + p.first_len()),
            ("vote-bytes-finalize", p.second_len()),
            ("cert-bytes-notarization", p.claim_len() + p.list_len(t)),
            ("cert-bytes", FINAL_LEN),
            ("verify-bytes-first", c.card(&s.table).len() + FINAL_LEN),
            ("store-view", p.record_len() + freshet::table::ENTRY_LEN),
        ];
        sizes.iter().for_each(|(what, size)| Row::exact(ID, &cell, what, *size, "B").print());

        let mut time: [Samples; 8] = Default::default();
        let mut counts: [Samples; 4] = Default::default();
        let mut last = None;
        for view in FIRST..FIRST + count as u64 {
            let m = message(view, &[1; 64]);
            let dig = label::digest(&s.table.tab, &m);
            let mut all = c.all();
            all.rotate_left(view as usize % n);
            let (liars, honest) = all.split_at(f);
            let mut first = timed(&mut time[0], n, || first_votes(&mut s, &m, &all));
            timed(&mut time[1], 1, || first_lock(&c, &s, &m, &first));
            let head = gather_head(&c, &s, &m, &first);
            let opened = timed(&mut time[2], 1, || {
                let claim = Claim::read(p, &m, &head).unwrap();
                (1..=t).for_each(|i| drop(std::hint::black_box(claim.statement(i))));
                claim.accept()
            });
            let second = timed(&mut time[3], n, || second_votes(&mut s, &m, &opened, &all));
            let made = timed(&mut time[4], 1, || gather_second(&s.table, &m, &opened, &second, 0).1);
            counts[0].push((f64::from(made.is_some()), 1));
            let made = made.unwrap();
            assert_final(&s, &m, &made.bytes);
            counts[1].push((f64::from(made.bytes[FINAL_LEN - 1]), 1));
            if view < FIRST + 32 {
                false_rows(p, &dig, 0, &mut first, liars, &honest[..f]);
                counts[2].push((timed(&mut time[5], 1, || first_lock(&c, &s, &m, &first)) as f64, 1));
                let (mut rows, mut shares) = (second.clone(), second);
                false_rows(p, &dig, 1, &mut rows, liars, &honest[..f]);
                timed(&mut time[6], 1, || gather_second(&s.table, &m, &opened, &rows, 0).1.unwrap());
                false_shares(p, &mut shares, liars, &honest[..p.degree]);
                let (tally, _) = timed(&mut time[7], 1, || gather_second(&s.table, &m, &opened, &shares, 0));
                counts[3].push((tally.decodings as f64, 1));
            }
            last = Some((m, made.bytes));
        }
        let (rows, shares) = (
            cell.clone().with_text("case", "f false rows"),
            cell.clone().with_text("case", "f false shares"),
        );
        let times = [
            (&cell, "cpu-vote-notarize"),
            (&cell, "cpu-form-notarization"),
            (&cell, "cpu-read-notarization"),
            (&cell, "cpu-vote-finalize"),
            (&cell, "cpu-form-finalization"),
            (&rows, "cpu-form-notarization"),
            (&rows, "cpu-form-finalization"),
            (&shares, "cpu-form-finalization"),
        ];
        times.iter().zip(&time).for_each(|((at, what), samples)| Row::median(ID, at, what, samples).print());
        let named = [(&cell, "accept"), (&cell, "hints"), (&rows, "tests"), (&shares, "decodings")];
        named.iter().zip(&counts).for_each(|((at, what), all)| Row::mean(ID, at, what, "count", all).print());
        let (m, bytes) = last.unwrap();
        Row::time(ID, &cell, "verify-time-known", || s.carded.verify(&m, &bytes)).print();
    }
    let steer = Steer::new(&Basis::under(b"freshet/rho", &DOMAIN).a);
    let w = std::array::from_fn(|i| mldsa::sample::expand_a_entry(&[1; 32], i, 0));
    Row::time(ID, &Setting::default().with("shifts", 8192), "cpu-steer", || steer.entry(0, &w, 16).shift)
        .print();
}

fn gather_head(c: &Committee, s: &Session, m: &[u8], votes: &Votes) -> Vec<u8> {
    let mut rows = Rows::new(&c.setting, &s.table.tab, m);
    votes.iter().for_each(|(i, vote)| rows.add(&c.setting, *i, vote).unwrap());
    rows.open(&c.setting, &order(votes)).unwrap().0
}
