//! The share of a signer's work in a block that the sums along lines and the mixer take (proofs/block-sessions.md,
//! section 7). It builds the crate's own files with a timer around each call of the two maps, and runs whole blocks on
//! the lattice engine as benches/rows.rs does, with the same seeds. Times are processor seconds, as means over the
//! signers, and a block's time holds the public tables as in the stored rows. The timers leave out the loops that
//! gather the inputs of a map and add its returned weights.
//! Arguments: T, N, the count of runs, and as a control the count of times that each call is made.
extern crate self as moulin_block;

#[path = "../tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
#[path = "../src"]
mod source {
    pub mod block;
    pub mod maps;
    pub mod placement;
    pub mod program;
    pub mod suite;
    pub mod tables;
    pub mod task;
}

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_unaided::committee::{BLOCKS, WIDE_BLOCKS};
use moulin_unaided::engine::{Lattice, long};
use source::block::Block;
use source::suite::{Eighteen, Suite};
use source::tables::Tables;
use source::{placement, program, suite, tables, task};

/// The two maps under the names that the crate's files use.
mod maps {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use harness::meter::thread_time;
    use moulin_core::field::Fp;
    use moulin_core::secret::Secret;
    use moulin_lines::profile::Profile;
    use moulin_mpc::program::outside::Linear;
    use moulin_mpc::toss::Coin;

    use crate::source::maps;

    /// Calls and seconds: public signs, lines forward and back, tables of the mixer, mixer forward and back.
    pub static SPENT: Mutex<[(usize, f64); 6]> = Mutex::new([(0, 0.0); 6]);
    pub static TIMES: AtomicUsize = AtomicUsize::new(1);

    fn timed<T>(kind: usize, call: impl Fn() -> T) -> T {
        let (value, seconds) = thread_time(|| {
            (1..TIMES.load(Ordering::Relaxed)).for_each(|_| drop(std::hint::black_box(call())));
            call()
        });
        let mut spent = SPENT.lock().unwrap();
        spent[kind] = (spent[kind].0 + 1, spent[kind].1 + seconds);
        value
    }

    pub struct Timed<M, const FIRST: usize>(M);
    pub type Lines = Timed<maps::Lines, 0>;
    pub type Mixer = Timed<maps::Mixer, 3>;

    impl Lines {
        pub fn new(profile: Profile, toss: &Coin) -> Self {
            Timed(timed(0, || maps::Lines::new(profile, toss)))
        }
    }

    impl Mixer {
        pub fn new(profile: &Profile) -> Self {
            Timed(timed(3, || maps::Mixer::new(profile)))
        }
    }

    impl<M: Linear, const FIRST: usize> Linear for Timed<M, FIRST> {
        fn apply(&self, inputs: &[Fp]) -> Secret<Vec<Fp>> {
            timed(FIRST + 1, || self.0.apply(inputs))
        }

        fn transpose(&self, outputs: &[Fp]) -> Vec<Fp> {
            timed(FIRST + 2, || self.0.transpose(outputs))
        }

        fn reads(&self, output: usize) -> Option<Vec<usize>> {
            self.0.reads(output)
        }
    }
}

fn main() {
    let numbers = Vec::from_iter(std::env::args().skip(1).map(|word| word.parse().expect("a number")));
    let [t, n, runs, times]: [usize; 4] = match numbers[..] {
        [t, n, runs] => [t, n, runs, 1],
        [t, n, runs, times] => [t, n, runs, times],
        _ => [2, 3, 1, 1],
    };
    maps::TIMES.store(times, std::sync::atomic::Ordering::Relaxed);
    let mut all = Vec::new();
    for run in 0..runs {
        let mut meter = Meter::new(n);
        let outcome =
            common::run::<Lattice, long::Lattice, Eighteen>(&mut meter, (t, n), 1, Seeds::Run(run as u64))
                .expect("the run ends in signatures");
        let spent = std::mem::take(&mut *maps::SPENT.lock().unwrap());
        // The coordinator expands the public signs and forms tables too. Signers share one copy of the tables.
        assert_eq!(spent.map(|kind| kind.0), [t + 1, t, 3 * t, 2, t, 3 * t], "the calls of one block");
        let each = [1.0, 1.0, 3.0, 1.0, 1.0, 3.0];
        let parts: [f64; 6] = std::array::from_fn(|k| each[k] * spent[k].1 / spent[k].0 as f64);
        let (tally, both) = (meter.of(Phase::Offline), parts.iter().sum::<f64>());
        let (block, sent) = (tally.cpu.iter().sum::<f64>() / t as f64, tally.sent.iter().max().unwrap());
        println!(
            "run {run}: {sent} bytes sent, {} signatures; block {block:.1} s; signs {:.2}, lines {:.2} and {:.2}, tables {:.2}, mixer {:.2} and {:.2}; in all {both:.2} s, {:.2}%",
            outcome.signatures.len(),
            parts[0],
            parts[1],
            parts[2],
            parts[3],
            parts[4],
            parts[5],
            100.0 * both / block
        );
        all.push([block, both, 100.0 * both / block]);
    }
    let median = |k: usize| {
        let mut values = Vec::from_iter(all.iter().map(|run| run[k]));
        values.sort_by(f64::total_cmp);
        (values[(runs - 1) / 2] + values[runs / 2]) / 2.0
    };
    println!(
        "{t} of {n}, each call made {times} times, medians of {runs} runs: block {:.1} s, the two maps {:.2} s, {:.1}%",
        median(0),
        median(1),
        median(2)
    );
}
