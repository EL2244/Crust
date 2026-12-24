//! Runs attempts on several threads, for the demo and the tests.
use leak_demo::attack::solve;
use leak_demo::run::{Group, Reading, Tally};

/// The threads to use: all, but at most 32.
pub fn threads() -> u64 {
    std::thread::available_parallelism().map_or(1, |n| n.get() as u64).min(32)
}

/// Runs the attempts from tally.attempts up to the number upto. The result does not depend on the number of threads.
pub fn advance(group: &Group, tally: &mut Tally, upto: u64, threads: u64) {
    let from = tally.attempts;
    std::thread::scope(|scope| {
        let handles: Vec<_> = (from..from + threads)
            .map(|first| scope.spawn(move || group.batch(first, upto, threads)))
            .collect();
        for handle in handles {
            tally.merge(&handle.join().expect("no thread panics"));
        }
    });
}

/// Runs attempts until the insiders hold the key or have seen limit responses. It reads the estimate each time the
/// attempts have grown by the eighth root of 2, and gives the secret key if it was found.
pub fn attack(group: &Group, limit: u64, mut report: impl FnMut(Reading)) -> (Tally, Option<Vec<u8>>) {
    let mut tally = Tally::default();
    for step in 80.. {
        advance(group, &mut tally, (step as f64 / 8.0).exp2() as u64, threads());
        report(group.read(&tally.sums));
        let key = solve(&group.public, &tally.sums.rounded());
        if key.is_some() || tally.sums.count >= limit {
            return (tally, key);
        }
    }
    unreachable!()
}
