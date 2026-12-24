//! The share of draws that pass the key check of a fixed set in rime-earned, on a part of its sample.
//!
//! Use: earned-check-share ROW DRAWS [BITS], for a sample of 2^BITS pairs (17 if not named), or earned-check-share lines.
//! Piece, test of norms, pairs, hits and verdict are the files of rime-earned in a second build, which can read the hits.
#![forbid(unsafe_code)]
#![allow(dead_code, unexpected_cfgs, clippy::manual_is_multiple_of, clippy::collapsible_if)]

#[path = "../../../rime-earned/src/capped"]
mod capped {
    pub mod cholesky;
    pub mod fixed;
    pub mod hash;
    pub mod round;
    pub mod spectrum;
    pub mod wipe;
}
#[path = "../../../rime-earned/src"]
mod earned {
    pub mod admit;
    pub mod frame;
    pub mod group;
    pub mod params;
    pub mod pick;
    pub mod rows;
    pub mod samples;
    pub mod test;
    pub mod fixed_set {
        pub mod check;
        pub mod piece;
    }
}
use capped::{cholesky, fixed, hash, round, spectrum, wipe};
use earned::fixed_set::check::{Sampled, Tally, norms, passes};
use earned::fixed_set::piece;
use earned::{admit, frame, group, params, pick, rows, samples, test};
use params::{Kind, Row};
use rime_earned::{Abort, Digest, Key, Parties, Party};
use spectrum::Tables;

/// A level binds if its count for the shorter sample is at least this. These are the bulk levels.
const BULK: u64 = 300;

/// The row for a sample of n pairs. Each count keeps its share with no slack, a count under BULK binds nothing, and the
/// last stays 0. The counts are read from level number from on.
fn shorter(row: &Row, n: u64, from: usize) -> Row {
    let share = |z: usize| row.counts[z] * n / row.nc;
    let count = |z| if share(z) >= BULK { share(z + from) } else { n };
    let counts = (0..row.counts.len() - 1).map(count).chain([0]).collect();
    Row { nc: n, counts, ..row.clone() }
}
/// The hits of the first draw on seed number d, as key generation forms them for party 1, if it meets the test of norms.
fn tally(row: &Row, tables: &Tables, d: u64) -> Option<Tally> {
    let (sid, set, mut seed) = ([row.number; 64], piece::others(row.t, 1), [0; 32]);
    seed[..8].copy_from_slice(&d.to_le_bytes());
    let key = piece::piece_key(row, &seed, &sid, &set);
    let x = piece::draw(row, &piece::shape(row), &key.0, &sid, &set, 0).expect("a draw");
    let sampled = || Sampled::new(row, &x.0, &key.0, &piece::check_label(row, &sid, &set, 0));
    norms(row, &x.0).then(|| sampled().part(tables, 0, row.nc))
}
/// The tallies of the draws below count that meet the test of norms, on all cores.
fn tallies(row: &Row, count: u64) -> Vec<Tally> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let part = |k| (k as u64..count).step_by(threads).filter_map(|d| tally(row, &Tables::new(), d)).collect();
    std::thread::scope(|scope| {
        let jobs: Vec<_> = (0..threads).map(|k| scope.spawn(move || -> Vec<Tally> { part(k) })).collect();
        jobs.into_iter().flat_map(|job| job.join().expect("a part ends")).collect()
    })
}
fn share(part: usize, whole: usize) -> String {
    let p = part as f64 / whole as f64;
    format!("{part} of {whole}, {p:.3} +- {:.3}", (p * (1.0 - p) / whole as f64).sqrt())
}
fn report(listed: &Row, count: u64, bits: u32) {
    let row = shorter(listed, 1 << bits, 0);
    let bound: Vec<usize> = (0..row.counts.len() - 1).filter(|&z| row.counts[z] < row.nc).collect();
    let all = tallies(&row, count);
    let passing = |r: &Row| all.iter().filter(|&x| passes(r, std::slice::from_ref(x))).count();
    let over = |z: usize| all.iter().filter(|x| x.hits.0[z] > row.counts[z]).count();
    println!("row {}, 2^{bits} pairs for each draw; errors are one standard deviation", row.number);
    println!("  counts that bind: {:?}, and 0 at the last level", &row.counts[..bound.len()]);
    println!("  draws that meet the test of norms: {}", share(all.len(), count as usize));
    if bound.is_empty() {
        return;
    }
    println!("  of these, pass the levels: {}", share(passing(&row), all.len()));
    println!("  of all draws, pass both: {}", share(passing(&row), count as usize));
    let last = row.counts.len() - 1;
    println!(
        "  draws over the count, by level: {:?}, last {}",
        bound.iter().map(|&z| over(z)).collect::<Vec<_>>(),
        over(last)
    );
    let tight = passing(&shorter(listed, row.nc, 5));
    println!(
        "  control, each level under the count that stands five levels higher: {}",
        share(tight, all.len())
    );
    assert!(4 * tight < 3 * passing(&row), "the control passes as often");
}
/// The lines piece and hits of the vectors of rime-earned, less the digest of the piece.
fn lines() {
    for r in (0..32).filter_map(Row::find).filter(|r| r.kind == Kind::Fixed) {
        let (key, sid, set) = ([r.number; 32], [r.number; 64], piece::others(r.t, 2));
        let x = piece::draw(&r, &piece::shape(&r), &key, &sid, &set, 1).expect("a draw");
        let sampled = Sampled::new(&r, &x.0, &key, &piece::check_label(&r, &sid, &set, 1));
        let hits = sampled.part(&Tables::new(), (1 << 20) - 150, (1 << 20) + 150);
        let text: Vec<String> = hits.hits.0.iter().map(u64::to_string).collect();
        println!("{} norms {}\n{} hits = {}", r.number, u8::from(norms(&r, &x.0)), r.number, text.join(" "));
    }
}

fn main() {
    let words: Vec<String> = std::env::args().skip(1).collect();
    if words == ["lines"] {
        return lines();
    }
    let number = |a: usize| words.get(a).map(|x| x.parse::<u64>().expect("a number"));
    let row = number(0).and_then(|r| Row::find(r as u8)).filter(|r| r.kind == Kind::Fixed);
    report(
        &row.expect("row 1, 2, 9 or 10"),
        number(1).expect("a count of draws"),
        number(2).unwrap_or(17) as u32,
    );
}
