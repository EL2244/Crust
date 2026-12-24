//! Memory and time of one party in key generation, which checks its rests on all active sets at once.
//! Run: cargo run --release -p pingo --example keycheck -- plain | late T N ACTIVE [time]   (7 GB at 17 of 25)
//! A run of this form goes up to the reply that holds the key check, which party 0 alone makes once the other runs are
//! dropped. It prints the heap bytes of this party's run and the resident bytes of the process (Linux), before this
//! reply and at the peak. The process still holds some pages of the other runs. With time it also splits the seconds of
//! the party, at the moments when the reply takes or frees its long lists, so the core should be free of other work.
#[path = "../tests/common/peak.rs"]
mod peak;

use harness::meter::thread_time;
use harness::seed::fixed;
use peak::watch;
use pingo::params::{K, L, Row, row};
use pingo::ramp::Ramp;
use pingo::{bound, keygen};
use rayon::prelude::*;
use std::time::Instant;

/// A line of /proc/self/status, in bytes.
fn resident(what: &str) -> usize {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = status.lines().find(|l| l.starts_with(what)).unwrap_or("");
    1024 * line.split_whitespace().nth(1).and_then(|x| x.parse().ok()).unwrap_or(0)
}

/// For each piece, src/ramp/rests.rs takes 512 bytes for a polynomial, 1,024 for its rest and 2,048 for a sum of squares.
/// The pieces are drawn between the last list of the first size and the first of the second. Each polynomial is freed
/// after its sums and before its squares, so the squares of the last one of a part end where the rests are freed. These
/// two passes stand for all eleven. Shape then runs from line 2 on, until the sums of squares are freed.
fn split(ramp: &Ramp, list: &[(isize, Instant)], all: f64) {
    let places = |bytes: isize| -> Vec<usize> {
        (0..list.len()).filter(|&a| list[a].0 == bytes * ramp.held() as isize).collect()
    };
    let from = |a: usize, b: usize| (list[b].1 - list[a].1).as_secs_f64();
    let (taken, freed, last) = (places(1024), places(-1024), places(-2048));
    assert_eq!([taken.len(), freed.len(), last.len()], [2; 3]);
    assert!(freed.iter().all(|&a| places(-512).contains(&(a - 1))) && places(512).contains(&(taken[0] - 1)));
    let squares = [from(freed[0] - 1, freed[0]), from(freed[1] - 1, freed[1])];
    let (pieces, passes) = (from(taken[0] - 1, taken[0]), K as f64 * squares[0] + L as f64 * squares[1]);
    let (sums, shape) = (from(taken[0], freed[1]) - passes, passes + from(freed[1], last[0]));
    let part = |x: f64| format!("{x:.2} s ({:.1}%)", 100.0 * x / all);
    println!(
        "{all:.2} s: pieces {} on {} B of streams, sums {}, Shape {} with passes of {squares:.2?} s, all else {}",
        part(pieces),
        ramp.held() * ramp.lanes().unwrap().len() / 4 * 136,
        part(sums),
        part(shape),
        part(all - pieces - sums - shape)
    );
}

/// Runs all parties for some replies, and then the next reply at party 0. The peak of the heap is over all its calls.
fn whole<R: Send>(
    row: &Row,
    replies: usize,
    start: impl Fn(usize) -> (R, Vec<u8>) + Sync,
    mut relay: impl FnMut(&[Vec<u8>]) -> Vec<Vec<u8>>,
    reply: impl Fn(R, &[u8]) -> (Option<R>, Vec<u8>) + Sync,
) {
    let all: Vec<_> = (0..row.n).into_par_iter().map(|i| watch(|| thread_time(|| start(i)))).collect();
    let (mut kept, mut most, mut time) = (all[0].1 - all[0].0.0.1.capacity() as isize, all[0].2, all[0].0.1);
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = all.into_iter().map(|x| x.0.0).unzip();
    for _ in 0..replies {
        let got = relay(&sent);
        let all: Vec<_> =
            runs.into_par_iter().zip(&got).map(|(r, m)| watch(|| thread_time(|| reply(r, m)))).collect();
        (most, time) = (most.max(kept + all[0].2), time + all[0].0.1);
        kept += all[0].1 - all[0].0.0.1.capacity() as isize;
        (runs, sent) = all.into_iter().map(|x| (x.0.0.0.expect("a next round"), x.0.0.1)).unzip();
    }
    let (last, own, ramp) = (relay(&sent).swap_remove(0), runs.swap_remove(0), Ramp::new(row).unwrap());
    drop((runs, sent, relay));
    std::fs::write("/proc/self/clear_refs", "5").expect("the peak can be reset");
    let (before, start) = (resident("VmRSS"), Instant::now());
    let ((_, _, peak), list) = peak::large(512 * ramp.held(), || watch(|| reply(own, &last)));
    time += start.elapsed().as_secs_f64();
    println!(
        "heap {kept} B and {} B, resident {before} B and {} B",
        most.max(kept + peak),
        resident("VmHWM")
    );
    if std::env::args().any(|a| a == "time") {
        split(&ramp, &list, time);
    }
}

fn plain(row: &Row, own: &[[u8; 64]], keys: &[Vec<u8>]) {
    use keygen::{KeyGen, Next};
    let d = keygen::describe(row, keys).unwrap();
    let mut relay = keygen::Relay::new(&d).unwrap();
    let start =
        |i: usize| KeyGen::start(&own[i], &keygen::digest(&d), i, &d, &fixed("run", i as u64)).unwrap();
    whole(
        row,
        1,
        start,
        move |m| relay.round(m).unwrap(),
        |k: KeyGen, m| match k.reply(m).expect("a pass") {
            Next::Send(k, out) => (Some(*k), out),
            Next::Certify(_, _, out) => (None, out),
        },
    )
}

fn late(row: &Row, own: &[[u8; 64]], keys: &[Vec<u8>]) {
    use bound::{KeyGen, Next};
    let d = bound::describe(bound::Form::Late, row, keys).unwrap();
    let mut relay = bound::Relay::new(&d).unwrap();
    let start = |i: usize| {
        KeyGen::start(&own[i], &keygen::digest(&d), i, &d, &[7; 32], &fixed("run", i as u64)).unwrap()
    };
    whole(
        row,
        3,
        start,
        move |m| relay.round(m).unwrap(),
        |k: KeyGen, m| match k.reply(m).expect("a pass") {
            Next::Send(k, out) => (Some(*k), out),
            Next::Certify(_, _, out) => (None, out),
        },
    )
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: Vec<usize> = args.iter().skip(2).map(|a| a.parse().unwrap_or(0)).collect();
    let known = args.get(1).is_some_and(|a| a == "plain" || a == "late");
    let Some(row) = n.get(..3).filter(|_| known).and_then(|n| row(n[0], n[1], n[2])) else {
        eprintln!("use: keycheck plain | late T N ACTIVE [time]");
        std::process::exit(2);
    };
    peak::control();
    let own: Vec<[u8; 64]> = (0..row.n).map(|i| fixed("party", i as u64)).collect();
    let keys: Vec<_> = own.iter().map(keygen::enrol).collect();
    print!("{} of {}, {} active, {}: ", row.t, row.n, row.active, args[1]);
    if args[1] == "plain" { plain(&row, &own, &keys) } else { late(&row, &own, &keys) }
}
