//! The costs of the engine for one party: loading the main ring's rows, a block, the nonce shares of all its
//! attempts, and the statistic and lock products of one attempt, whose reject bit is not timed. The cpu- rows
//! count the processor time of all threads, and the wall- rows read the clock.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Rng, Secrets};
use graupel_fhe::Evaluator;
use graupel_fhe::lock::Lock;
use graupel_fhe::opening::Ring;
use graupel_fhe::table::main_rows;
use harness::seed::Seeds;
use harness::{Row, Setting, bench};
use rustix::time::{ClockId, clock_gettime};
use std::array::from_fn;

const DESIGN: &str = "graupel-fhe";

/// The result of the work, with its processor time and its time on the clock, in seconds.
fn timed<T>(work: impl FnOnce() -> T) -> (T, [(f64, u64); 2]) {
    let now = || [ClockId::ProcessCPUTime, ClockId::Monotonic].map(clock_gettime);
    let (before, out, after) = (now(), work(), now());
    let seconds = |i: usize| {
        (after[i].tv_sec - before[i].tv_sec) as f64 + (after[i].tv_nsec - before[i].tv_nsec) as f64 / 1e9
    };
    (out, [(seconds(0), 1), (seconds(1), 1)])
}

/// The peak of resident memory in bytes, where the system reports it.
fn peak() -> Option<usize> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|line| line.starts_with("VmHWM:"))?;
    Some(1_024 * line.split_whitespace().nth(1)?.parse::<usize>().ok()?)
}

fn main() {
    let threads = std::env::var("RAYON_NUM_THREADS").ok().and_then(|count| count.parse().ok());
    let threads = threads.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from));
    // A build without the feature parallel runs on one thread whatever the machine has.
    let threads = if cfg!(feature = "parallel") { threads } else { 1 };
    let setting = Setting::default().with("threads", threads).with_text("kernel", graupel_fhe::kernel_name());
    let report = |what: &str, times: &[[(f64, u64); 2]]| {
        for (i, clock) in ["cpu", "wall"].into_iter().enumerate() {
            let times = Vec::from_iter(times.iter().map(|both| both[i]));
            Row::median(DESIGN, &setting, &format!("{clock}-{what}"), &times).print();
        }
    };

    // The rows are dealt first, and each is dropped when the loader has read it.
    let seed = |label: &str| u64::from_le_bytes(Seeds::Run(0).get::<8>(label, 0, 0));
    let (secrets, ring, mut r) = (Secrets::draw(seed("keys")), Ring::new(), Rng(seed("draws")));
    let dealer = secrets.dealer();
    let mut rows = Vec::from_iter(main_rows().iter().rev().map(|row| Secrets::row(&dealer, row, &mut r)));
    drop(dealer);
    let (engine, load) = timed(|| Evaluator::load(&mut |_| rows.pop()).unwrap());
    report("load", &[load]);

    // The first block also forms the circuit's constants, so a full run leaves it out.
    let (mut block, first) = timed(|| engine.evaluate(&r.vectors()));
    let later = (0..if bench::quick() { 0 } else { 5 }).map(|_| r.vectors());
    let later = Vec::from_iter(later.map(|vectors| timed(|| engine.evaluate(&vectors)).1));
    report("block", if later.is_empty() { std::slice::from_ref(&first) } else { &later });
    if let Some(bytes) = peak() {
        Row::exact(DESIGN, &setting, "memory-peak", bytes, "B").print();
    }
    // The same block on one thread: a pool of one worker, which is the calling thread itself.
    #[cfg(feature = "parallel")]
    if threads > 1 && !bench::quick() {
        let one = Setting::default().with("threads", 1).with_text("kernel", graupel_fhe::kernel_name());
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).use_current_thread().build().unwrap();
        let times = Vec::from_iter((0..2).map(|_| {
            let vectors = r.vectors();
            pool.install(|| timed(|| engine.evaluate(&vectors)).1)
        }));
        for (i, clock) in ["cpu", "wall"].into_iter().enumerate() {
            let times = Vec::from_iter(times.iter().map(|both| both[i]));
            Row::median(DESIGN, &one, &format!("{clock}-block"), &times).print();
        }
    }

    let (share, attempt) = (ring.from_integers(&secrets.opening), block.take(0).unwrap());
    let lock = Lock::load(&mut |row| Some(secrets.lock_row(row, &mut r))).unwrap();
    let (c, e) = (from_fn(|i| i64::from(i % 5 == 0 && i < 245)), [1; 128]);
    let (statistic, bit) =
        (engine.statistic(&attempt, &c, &e), engine.reject_bit(&attempt, &from_fn(|i| i < 11)));
    Row::time(DESIGN, &setting, "wall-nonce-shares", || engine.nonce_shares(&block, &share, true)).print();
    Row::time(DESIGN, &setting, "wall-statistic", || engine.statistic(&attempt, &c, &e)).print();
    Row::time(DESIGN, &setting, "wall-lock-products", || lock.products(&statistic, &bit, false)).print();
}
