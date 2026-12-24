//! The share of the leaves in the processor time of a first signature, on the cells of Table 6 of
//! specs/glaze-lasting.md. Keys and stores are dealt, under the true file of the vectors, whose test is not run, and
//! disks lie in memory. With the RUSTFLAGS of bench.sh, which turn on AVX2:
//! cargo run --release -p glaze-lasting --example share [-- signatures=10]   (20 minutes on 8 cores)
//!
//! Each time is the median of five runs at the busiest party. A run of first signatures counts as the benchmark does.
//! The time of the leaves is what a session saves on trees of depth 1 (a form for tests) in place of 11, with the
//! parties side by side as in a signature. As a check, the calls that expand them toward all partners are also timed
//! alone, with the other parties idle. The shares count all pools that began.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::host::Host;
use common::keys::{Signing, Source};
use common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_lasting::columns::session_label;
use glaze_lasting::params::{COLUMNS, Form, MASKS, WIDTH};
use harness::meter::{Meter, Phase::Online, thread_time};
use harness::seed::Seeds;

/// The median, least and most of five runs.
fn five(run: impl FnMut(u64) -> f64) -> [f64; 3] {
    let mut all = Vec::from_iter((0..5).map(run));
    all.sort_by(f64::total_cmp);
    [all[2], all[0], all[4]]
}

fn busiest(meter: &Meter) -> f64 {
    meter.of(Online).cpu.iter().copied().fold(0.0, f64::max)
}

fn hosts(key: &Signing, form: Form, seeds: Seeds) -> Vec<Host> {
    let mut disks = common::dealt(form, &key.members(), &seeds.get("stores", 0, 0));
    disks.truncate(key.sets[0].len());
    common::hosts(&key.group, disks, key.keys(0))
}

/// A session that runs to its end, with no block used.
fn session(key: &Signing, hosts: &mut [Host], size: [usize; 2], seeds: Seeds) -> f64 {
    let request = common::request(&key.group, hosts, size[0], size[1]);
    let mut one = |number: u64| {
        let mut meter = Meter::new(key.group.row.core.n);
        meter.begin(Online);
        let mut desk = Desk { meter: &mut meter, group: &key.group, hosts, seeds };
        let mut open = desk.open(&request, 1 << 30 | number).ok()?;
        desk.finish(&mut open).and_then(|()| desk.settle(&mut open)).ok()?;
        Some(busiest(&meter))
    };
    five(|run| (0..4).find_map(|t| one(4 * run + t)).expect("a session"))[0]
}

fn cell(row: u8, kind: Kind, size: [usize; 2], signatures: u64) {
    let seeds = Seeds::Run(1000 * row as u64 + kind.kind as u64);
    let key = Signing::new(row, kind, Source::Quick, seeds);
    let short = session(&key, &mut hosts(&key, Form::small(Form::LATE.rank(), 1), seeds), size, seeds);
    let mut hosts = hosts(&key, Form::LATE, seeds);
    let saved = session(&key, &mut hosts, size, seeds) - short;
    // The rows and covers of a session, as session::Plan counts them.
    let lanes = if kind.tossed() { 3 } else { 5 };
    let places = (MASKS + 2 * lanes * size[1]).div_ceil(WIDTH) + 1 + 2 * size[1];
    let (partners, loaded) = (&key.sets[0][1..], &hosts[0].loaded);
    let draw = |&j: &usize| {
        let (ends, label) = (loaded.facing(j), session_label(loaded.name(), &[3; 64], 0, j));
        drop((ends.0.draw(&label, places), ends.1.draw(&label, places)));
    };
    let alone = five(|_| thread_time(|| partners.iter().for_each(draw)).1)[0];
    let leaves = partners.len() * 2 * (COLUMNS << Form::LATE.digit());
    let (request, mut counts) = (common::request(&key.group, &hosts, size[0], size[1]), Counts::default());
    let first = five(|run| {
        let mut meter = Meter::new(key.group.row.core.n);
        meter.begin(Online);
        let mut desk = Desk { meter: &mut meter, group: &key.group, hosts: &mut hosts, seeds };
        for s in run * signatures..(run + 1) * signatures {
            let one = |t| desk.first(&request, b"m", 32 * (4 * s + t), 0, &mut counts).ok();
            (0..4).find_map(one).expect("a signature");
        }
        busiest(&meter) / signatures as f64
    });
    let pools = counts.pools as f64 / counts.signed as f64;
    println!(
        "row {row}, {} signers, {}, {} blocks, {} groups: first signature {:.3} s ({:.3} to {:.3}) on {pools:.2} pools; \
         {leaves} leaves of {places} places {saved:.3} s, alone {alone:.3} s; share {:.0}%, alone {:.0}%",
        partners.len() + 1,
        if kind.tossed() { "tossed" } else { "plain" },
        size[0],
        size[1],
        first[0],
        first[1],
        first[2],
        100.0 * pools * saved / first[0],
        100.0 * pools * alone / first[0]
    );
}

fn main() {
    let word = std::env::args().find_map(|a| a.strip_prefix("signatures=")?.parse().ok());
    for (row, plain, tossed) in
        [(142, [5, 2], [5, 2]), (141, [5, 2], [5, 2]), (147, [6, 1], [5, 2]), (211, [5, 2], [5, 2])]
    {
        cell(row, Kind::PLAIN, plain, word.unwrap_or(10));
        cell(row, Kind::TOSSED, tossed, word.unwrap_or(10));
    }
}
