//! The harness, with a meter that books the heap of each call to the party that makes it. An example takes this crate
//! under the name harness, and the driver of a design by path.
pub mod heap;

use heap::Owner;
use plain::meter::{Moves, Replies};
pub use plain::{Hop, Phase, Row, Setting, Silence, To, Vectors, hex, seed, stock, unhex};
use std::ops::{Deref, DerefMut};

/// The items of the harness's module, with the meter of this crate.
pub mod meter {
    pub use crate::Meter;
    pub use plain::meter::*;
}

/// The items of the harness's module. No example prints rows.
pub mod bench {
    pub use plain::bench::*;

    /// Stands where a driver names this call for its tests.
    pub fn rows(_: &str, _: &Setting, _: &[crate::Meter]) -> Vec<Row> {
        unreachable!("the benchmarks print rows")
    }
}

/// The meter of the harness. A party holds the message that it reads while its call runs, and its reply until the call
/// ends. Then the reply passes to the coordinator, which holds its own messages until the driver drops them.
pub struct Meter(plain::Meter, bool);

impl Deref for Meter {
    type Target = plain::Meter;

    fn deref(&self) -> &plain::Meter {
        &self.0
    }
}

impl DerefMut for Meter {
    fn deref_mut(&mut self) -> &mut plain::Meter {
        &mut self.0
    }
}

/// A call of party i.
fn by<T>(i: usize, reads: usize, work: impl FnOnce() -> T, sent: impl FnOnce(&mut T)) -> T {
    let mut out = heap::call(Owner::Party(i), reads, work);
    sent(&mut out);
    heap::rest(Owner::Party(i));
    out
}

impl Meter {
    /// As in the harness.
    pub fn new(n: usize) -> Meter {
        Meter(plain::Meter::new(n), false)
    }

    /// As in the harness.
    pub fn with_long_steps(self) -> Meter {
        Meter(self.0.with_long_steps(), self.1)
    }

    /// A meter on which each call of begin starts the count of peaks anew.
    pub fn from_begin(self) -> Meter {
        Meter(self.0, true)
    }

    /// As in the harness.
    pub fn begin(&mut self, phase: Phase) {
        if self.1 {
            heap::start();
        }
        self.0.begin(phase);
    }

    /// As in the harness.
    pub fn round<P: Send, E: Send>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        to: To,
        step: impl Fn(usize, &mut P, &[u8]) -> Result<Vec<u8>, E> + Sync,
    ) -> Replies<E> {
        let sent = |out: &mut Result<_, _>| out.iter_mut().for_each(|x| heap::give(x, Owner::Coordinator));
        self.0.round(ids, parties, to, |i, p, m| by(i, m.len(), || step(i, p, m), sent))
    }

    /// As in the harness.
    pub fn round_by_value<P: Send, Q: Send, E: Send>(
        &mut self,
        ids: &[usize],
        states: Vec<P>,
        to: To,
        step: impl Fn(usize, P, &[u8]) -> Result<(Q, Vec<u8>), E> + Sync,
    ) -> Moves<Q, E> {
        let sent = |out: &mut Result<(Q, _), _>| {
            out.iter_mut().for_each(|x| heap::give(&mut x.1, Owner::Coordinator))
        };
        self.0.round_by_value(ids, states, to, |i, p, m| by(i, m.len(), || step(i, p, m), sent))
    }

    /// As in the harness.
    pub fn deliver<P: Send, T: Send, E: Send>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        to: To,
        step: impl Fn(usize, &mut P, &[u8]) -> Result<T, E> + Sync,
    ) -> Vec<Result<T, Silence<E>>> {
        self.0.deliver(ids, parties, to, |i, p, m| by(i, m.len(), || step(i, p, m), |_| ()))
    }

    /// As in the harness.
    pub fn deliver_by_value<P: Send, T: Send, E: Send>(
        &mut self,
        ids: &[usize],
        states: Vec<P>,
        to: To,
        step: impl Fn(usize, P, &[u8]) -> Result<T, E> + Sync,
    ) -> Vec<Result<T, Silence<E>>> {
        self.0.deliver_by_value(ids, states, to, |i, p, m| by(i, m.len(), || step(i, p, m), |_| ()))
    }

    /// As in the harness.
    pub fn local<P: Send, T: Send>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        work: impl Fn(usize, &mut P) -> T + Sync,
    ) -> Vec<T> {
        self.0.local(ids, parties, |i, p| by(i, 0, || work(i, p), |_| ()))
    }

    /// As in the harness.
    pub fn coordinator<T>(&mut self, work: impl FnOnce() -> T) -> T {
        let out = self.0.coordinator(|| heap::call(Owner::Coordinator, 0, work));
        heap::rest(Owner::Coordinator);
        out
    }
}

/// Forms the tables that moulin-core forms at their first use, books them as tables, and gives their size.
#[cfg(feature = "moulin")]
pub fn core_tables() -> isize {
    use moulin_core::{field, gauss::scan, ntt};
    use std::sync::LazyLock as Lazy;
    heap::call(Owner::Tables, 0, || {
        Lazy::force(&field::P_INVERSE_ROOTS);
        Lazy::force(&ntt::ROOTS);
        Lazy::force(&scan::WIDE);
        Lazy::force(&scan::SMALL);
    });
    heap::of(Owner::Tables).now
}

/// The argument at this place as a number, or a default.
pub fn number(place: usize, or: usize) -> usize {
    std::env::args().nth(place).map_or(or, |word| word.parse().expect("a number"))
}

/// The median, the least and the greatest of some times.
pub fn spread(times: &[f64]) -> String {
    let mut all = times.to_vec();
    all.sort_by(f64::total_cmp);
    let middle = (all[(all.len() - 1) / 2] + all[all.len() / 2]) / 2.0;
    format!("median {middle:.2} s ({:.2} to {:.2}, {} values)", all[0], all[all.len() - 1], all.len())
}

/// Hands one letter to these parties side by side. It prints their processor times and heap, and gives their answers.
pub fn hand<P: Send, T: Send, E: Send>(
    what: &str,
    (ids, parties): (&[usize], &mut [P]),
    letter: &[u8],
    take: impl Fn(&mut P, &[u8]) -> Result<T, E> + Sync,
) -> Vec<Result<T, Silence<E>>> {
    let mut meter = Meter::new(parties.len()).with_long_steps().from_begin();
    meter.begin(Phase::Online);
    let ends = meter.deliver(ids, parties, To::All(letter), |_, p, b| take(p, b));
    let times = Vec::from_iter(ids.iter().map(|&i| meter.of(Phase::Online).cpu[i]));
    println!("  {what}, {} bytes: {}", letter.len(), heap::fullest(ids.iter().copied()));
    println!("  time: {}", spread(&times));
    ends
}
