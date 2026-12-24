//! Long runs on fresh keys, for Table 2 of proofs/serac.md: the bytes that the busiest party sends and receives for a
//! later signature, and how often the test and the format pass. It counts as the benchmark does (the steady state,
//! nonces and kits at the mean price of their batches, whole pools where f + 1 sign), on seeds that no stored row
//! takes. Each signature passes the stock verifiers. Errors are one standard error: that of a binomial count for the
//! test, whose chance reads no key, and else from the spread of five or more runs. The runs of a setting take a thread each.
//! cargo run --release -p serac --example longer -- [T-of-N ...] [runs=8] [batches=24] [from=100] [firsts=0] [shape=0]
//! With from=0, runs=2, firsts=8 and the batches of a stored row it repeats that row. With shape=1 a second line gives
//! the mean number of hints and the deviation of z in the signatures.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, World, keys};
use harness::Meter;
use harness::meter::Phase::{Offline, Online};
use harness::meter::Tally;
use harness::seed::Seeds;
use seed_engine::keys::Long;
use serac::coordinator::{Counts, Want};
use serac::profile::{Kind, Profile};

fn number(name: &str, or: usize) -> usize {
    let value = |a: String| a.strip_prefix(name)?.strip_prefix('=')?.parse().ok();
    std::env::args().find_map(value).unwrap_or(or)
}

/// The hints of a signature, and the mean square of its 1,280 coefficients of z.
fn shape(sig: &[u8]) -> [f64; 2] {
    let word = |x: &[u8]| x.iter().rev().fold(0u64, |sum, &byte| sum << 8 | byte as u64);
    let z = |w: u64| ((1 << 19) - (w & 0xfffff) as i64).pow(2) as f64;
    let squares: f64 = sig[48..3248].chunks(5).map(word).map(|w| z(w) + z(w >> 20)).sum();
    [sig[sig.len() - 1] as f64, squares / 1280.0]
}

/// What one run counted: signatures, bytes sent and received, attempts, tests, passes and the sums of shapes.
struct Run {
    signed: f64,
    bytes: [f64; 2],
    attempts: f64,
    tested: f64,
    passed: f64,
    shapes: [f64; 2],
}

fn run(p: &Profile, seeds: Seeds) -> Run {
    let (n, slots) = (p.cores.n, p.cores.slots);
    let sizes = [128, if slots == 1 { 32 } else { 36 / slots * slots }, 256];
    let small = [6, 6.max(slots), if p.kind == Kind::First { 12 } else { 4 }];
    let mut ahead = Meter::new(n);
    let (keys, record) = keys::set_up_on_kem(&mut ahead, p, Long::Aes, seeds).expect("a set-up");
    let shares = keys::generate(&mut ahead, p, (&keys, &record), seeds).expect("a key");
    let mut w = World::of(shares, keys, seeds);
    w.coordinator.look_ahead = true;
    for _ in 0..number("firsts", 0) {
        w.sign(&mut ahead, b"", b"first", small).expect("a signature");
        w.discard();
    }
    let start = w.batches;
    w.apart = Some([Meter::new(n), Meter::new(n)]);
    w.batch(&mut ahead, Want::Kits, sizes[2]).expect("a pool");
    w.fill(&mut ahead, Want::Attempts, sizes).expect("batches");
    let (before, mut signed, mut m) = (w.coordinator.counts, 0u64, Meter::new(n));
    let mut shapes = [0.0; 2];
    w.last = w.batches[0] + number("batches", 24) as u64;
    while w.batches[0] < w.last {
        match w.sign(&mut m, b"", &signed.to_le_bytes(), sizes) {
            Ok(sig) => {
                signed += 1;
                shapes.iter_mut().zip(shape(&sig)).for_each(|(sum, x)| *sum += x);
            }
            Err(why) => assert_eq!(why, Fail::Empty(Want::Attempts)),
        }
    }
    let used = |of: fn(&Counts) -> u64| (of(&w.coordinator.counts) - of(&before)) as f64;
    let nonces = used(|c| c.nonces + c.lost.0);
    let kits = w.kits_for_a_nonce(start, sizes).map_or(used(|c| c.kits + c.lost.1), |each| nonces * each);
    let made = |i: usize| ((w.batches[i] - start[i]) * sizes[i] as u64) as f64;
    let [on_nonces, on_kits] = w.apart.as_ref().expect("the meters");
    let parts = [
        (m.of(Online), 1.0),
        (m.of(Offline), 1.0),
        (on_nonces.of(Offline), nonces / made(1)),
        (on_kits.of(Offline), kits / made(2)),
    ];
    let most = |side: fn(&Tally) -> &Vec<u64>| {
        let party = |j: usize| parts.iter().map(|(x, share)| side(x)[j] as f64 * share).sum::<f64>();
        (0..n).map(party).fold(0.0, f64::max)
    };
    Run {
        signed: signed as f64,
        bytes: [most(|x| &x.sent), most(|x| &x.received)],
        attempts: used(|c| c.started + c.void),
        tested: used(|c| c.nonces),
        passed: used(|c| c.passed),
        shapes,
    }
}

fn main() {
    let named: Vec<String> = std::env::args().filter(|a| a.contains("-of-")).collect();
    println!("T of N | signatures | kB sent | kB received | attempts | the test passes | the format passes");
    for (t, n, f) in [(3, 5, 2), (5, 9, 4), (5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 13, 4)] {
        if !named.is_empty() && !named.contains(&format!("{t}-of-{n}")) {
            continue;
        }
        let p = Profile::row(t, n, f, 2).expect("a row");
        let from = number("from", 100) as u64;
        let runs: Vec<Run> = std::thread::scope(|s| {
            let all = from..from + number("runs", 8) as u64;
            let threads: Vec<_> = all.map(|i| s.spawn(move || run(&p, Seeds::Run(i)))).collect();
            threads.into_iter().map(|x| x.join().expect("a run")).collect()
        });
        let sum = |of: &dyn Fn(&Run) -> f64| runs.iter().map(of).sum::<f64>();
        // A ratio of sums, and its error from the spread of the runs.
        let ratio = |of: &dyn Fn(&Run) -> f64, over: &dyn Fn(&Run) -> f64, digits: usize| {
            let (mean, count) = (sum(of) / sum(over), runs.len() as f64);
            let spread = sum(&|r| (of(r) - mean * over(r)).powi(2)) / (count - 1.0);
            let error = format!(" +- {:.digits$}", (spread * count).sqrt() / sum(over));
            format!("{mean:.digits$}{}", if count < 5.0 { "" } else { &error })
        };
        let (signed, tested, passed) = (sum(&|r| r.signed), sum(&|r| r.tested), sum(&|r| r.passed));
        let each = |of: &dyn Fn(&Run) -> f64, digits| ratio(of, &|r| r.signed, digits);
        print!("{t} of {n} | {signed} | {} | ", each(&|r| r.bytes[0] / 1e3, 2));
        print!("{} | {} | ", each(&|r| r.bytes[1] / 1e3, 2), each(&|r| r.attempts, 3));
        let test = passed / tested;
        print!("{test:.4} +- {:.4} ({passed} of {tested}) | ", (test * (1.0 - test) / tested).sqrt());
        println!("{} ({signed} of {passed})", ratio(&|r| r.signed, &|r| r.passed, 4));
        if number("shape", 0) == 1 {
            let deviation = (sum(&|r| r.shapes[1]) / signed).sqrt();
            println!("{t} of {n} | hints {} | z {deviation:.0}", each(&|r| r.shapes[0], 2));
        }
    }
}
