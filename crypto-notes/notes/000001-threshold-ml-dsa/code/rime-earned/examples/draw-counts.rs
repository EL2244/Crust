//! Counts the draws of Sample on the nine rows of the specification, for the paragraph on faults in its section 10:
//! in a run of key generation with the Load of each party, in one further Load, for a new signer set and, in kind 3,
//! in a deal with each Take and Load. Rows with a key check run the short one of their row for tests, which draws the
//! same vectors. A party of a fixed set draws again after a missed check, so the bound adds 63 draws for each. The
//! chance 2^-119 that a draw fails is that of Table 2 in specs/rime-variants.md. Row 12 takes 10 to 15 minutes of one core.
#[path = "../tests/common/mod.rs"]
mod common;

use common::Keys;
use harness::Meter;
use harness::seed::Seeds;
use rime_earned::hooks::fail_draw;
use rime_earned::{Kind, Row};

const SEEDS: Seeds = Seeds::Fixed("draw-counts");

/// The draws since the last call, on this thread.
fn drawn() -> u64 {
    fail_draw(u64::MAX)
}
/// A run in which all parties step on this thread, where the hook counts, and draw number n fails.
fn run(number: u8, n: u64) -> Result<Keys, String> {
    let parties = Row::find(number).expect("a row").parties();
    let new = || {
        fail_draw(n);
        Meter::new(parties).with_threaded_parties()
    };
    Keys::passing(new, number, SEEDS, 1).map(|x| x.0)
}
fn choose(n: u64, k: u64) -> u64 {
    (0..k).fold(1, |x, i| x * (n - i) / (i + 1))
}
/// The draws of a run with its Loads, their bound, those of one Load, the most for a new set, and those of a deal.
fn count(number: u8) -> [u64; 5] {
    let row = Row::find(number).expect("a row");
    let (t, n) = (row.threshold(), row.parties());
    let keys = run(number, u64::MAX).expect("a key");
    let all = drawn();
    let (mut load, mut set) = (0, 0);
    // On replicated pieces the first call hands out the key of the run's own Load.
    drop(keys.signer(0));
    for i in 0..if row.kind() == Kind::Groups { n } else { 1 } {
        drawn();
        let signer = keys.signer(i);
        load = load.max(drawn());
        for first in [i, i + n + 1 - t] {
            assert!(rime_earned::plays::forms(&signer, (0..t).fold(0, |s, j| s | 1 << ((first + j) % n))));
            set = set.max(drawn());
        }
    }
    if row.kind() == Kind::Groups {
        let dealt = Keys::make(&mut Meter::new(n).with_threaded_parties(), number, SEEDS, 1).expect("a deal");
        (0..n).for_each(|i| drop(dealt.signer(i)));
    }
    [all, all + if row.kind() == Kind::Fixed { 63 * n as u64 } else { 0 }, load, set, drawn()]
}

fn main() {
    let rows = [65, 66, 69, 73, 74, 12, 13, 14, 17];
    let counts: Vec<[u64; 5]> = std::thread::scope(|s| {
        let big = |r| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, move || count(r));
        let jobs: Vec<_> = rows.iter().map(|&r| big(r).expect("a thread")).collect();
        jobs.into_iter().map(|job| job.join().expect("a count")).collect()
    });
    println!(
        "row: T of N, kind | draws of all parties in a run with its Loads; at most; log2 | a Load | a new set | a deal"
    );
    for (&r, c) in rows.iter().zip(&counts) {
        let row = Row::find(r).expect("a row");
        let (t, n, bits) = (row.threshold(), row.parties(), (c[1] as f64).log2());
        let kind =
            [Kind::Fixed, Kind::Pieces, Kind::Groups].iter().position(|&k| k == row.kind()).unwrap() + 1;
        println!(
            "{}: {t} of {n}, {kind} | {}; {}; {bits:.2} | {} | {} | {}",
            r % 32,
            c[0],
            c[1],
            c[2],
            c[3],
            c[4]
        );
        // On pieces each piece is dealt once, and each party draws its vectors in the last round and at Load.
        if row.kind() == Kind::Pieces {
            assert_eq!(c[0], choose(n as u64, t as u64 - 1) + 2 * n as u64 * c[2]);
        }
    }
    let most = counts.iter().map(|c| c[1].max(c[4])).max().unwrap() as f64;
    let set = counts[6..].iter().map(|c| c[3]).max().unwrap() as f64;
    println!(
        "at 2^-119 a draw: a run or a deal 2^{:.1}, a new set in kind 3 2^{:.1}",
        most.log2() - 119.0,
        set.log2() - 119.0
    );
    // The count is whole: a run stops if its last counted draw fails, and passes if the next one would.
    std::thread::scope(|s| {
        let control = || {
            for r in [211, 213, 216] {
                run(r, u64::MAX).expect("a key");
                let all = drawn();
                let (last, next) = (run(r, all - 1).is_err(), run(r, all).is_ok());
                println!(
                    "control, row {r}: {all} draws; a fault at the last stops the run: {last}; one past it does not: {next}"
                );
                assert!(last && next);
            }
        };
        std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, control).expect("a thread");
    });
}
