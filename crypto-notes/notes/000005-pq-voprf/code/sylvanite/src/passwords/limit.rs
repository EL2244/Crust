//! The web server's count of refused answers (SPEC 10), and its slots for work.

use super::quota::empty;
use super::store::{Memory, Store};
use super::{Error, Result};
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::{SystemTime, UNIX_EPOCH};
use sylvanite_pw::fail;
use sylvanite_pw::limit::{Ledger, Limit};
use sylvanite_pw::quota::{Rate, charge};

/// At most 8 refusals among steps in turn that begin in any 24 hours.
const PER_SERVER: Rate = Rate { burst: 4, every_ms: 21_600_000 };
const NAME: &[u8] = b"failures";

pub(super) type Clock = Box<dyn Fn() -> u64 + Send + Sync>;

pub(super) fn system_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)
}

/// The web server's count of answers that it refused: 4 at once, and one more every 6 hours. At the limit all calls
/// give `Halted`. Keep one count for each web server, across key changes and restarts. A failed write, or a kill during
/// `resume`, can count as a refusal: let calls end before a stop.
pub struct Failures {
    store: Box<dyn Store>,
    rate: Rate,
    clock: Clock,
    turn: Mutex<()>,
    /// The steps that may hold a unit now. A step holds one around Finalize. Fewer than the burst do so at once, but one always may.
    running: (Mutex<u64>, Condvar),
}

impl Failures {
    /// Only this value may use the entry "failures" of the store: not another web server, process or account. A clock that jumps forward forgives refusals,
    /// and so does time that passes twice.
    pub fn new(store: impl Store + 'static) -> Self {
        let (turn, running) = Default::default();
        Failures { store: Box::new(store), rate: PER_SERVER, clock: Box::new(system_ms), turn, running }
    }

    /// Forgets at a restart. For tests.
    pub fn in_memory() -> Self {
        Self::new(Memory::default())
    }

    /// Another rate, and another clock in milliseconds.
    pub fn with_rate(self, rate: Rate, clock: impl Fn() -> u64 + Send + Sync + 'static) -> Self {
        Failures { rate, clock: Box::new(clock), ..self }
    }

    /// The ledger for one step, which holds no unit after so many writes. Waits for the units that running steps
    /// will give back.
    pub(super) fn now(&self, writes: u8) -> Limit<Entry<'_>> {
        let mut n = self.until(|n| n + 1 < self.rate.burst.max(2) && self.unit().is_ok());
        *n += 1;
        Limit {
            ledger: Entry { of: self, held: None, starting: Some(n), writes },
            rate: self.rate,
            now: (self.clock)(),
        }
    }

    fn until(&self, free: impl Fn(u64) -> bool) -> MutexGuard<'_, u64> {
        let n = self.running.0.lock().unwrap_or_else(|e| e.into_inner());
        self.running.1.wait_while(n, |n| *n > 0 && !free(*n)).unwrap_or_else(|e| e.into_inner())
    }

    pub(super) fn unit(&self) -> Result<()> {
        let old = self.store.get(NAME).map_err(|_| Error::Storage)?;
        let (old, now) = (full_at(&old).map_err(|_| Error::Storage)?, (self.clock)());
        Ok(charge([self.rate; 2], [old; 2], 1, now).map(drop)?)
    }
}

/// Holds the lock from a read to the write.
pub(super) struct Entry<'a> {
    of: &'a Failures,
    held: Option<(MutexGuard<'a, ()>, Option<Vec<u8>>)>,
    /// Keeps other steps from starting until this one has taken its unit.
    starting: Option<MutexGuard<'a, u64>>,
    writes: u8,
}

impl Entry<'_> {
    fn leave(&mut self) {
        self.writes = 0;
        let (count, freed) = &self.of.running;
        *self.starting.take().unwrap_or_else(|| count.lock().unwrap_or_else(|e| e.into_inner())) -= 1;
        freed.notify_all();
    }
}

impl Drop for Entry<'_> {
    fn drop(&mut self) {
        self.held = None;
        if self.writes > 0 {
            self.leave();
        }
    }
}

fn full_at(stored: &Option<Vec<u8>>) -> std::result::Result<u64, fail::Error> {
    let bytes = stored.as_deref().unwrap_or(&[0; 8]);
    Ok(u64::from_be_bytes(bytes.try_into().map_err(|_| fail::Error::Host)?))
}

impl Ledger for Entry<'_> {
    fn read(&mut self, _: usize) -> std::result::Result<u64, fail::Error> {
        let turn = self.of.turn.lock().unwrap_or_else(|e| e.into_inner());
        let old = self.of.store.get(NAME).map_err(|_| fail::Error::Host)?;
        let (full_at, most) = (full_at(&old)?, empty(self.of.rate, (self.of.clock)()));
        self.held = Some((turn, old));
        // An entry more than an hour beyond an empty bucket comes from a reading in the future.
        Ok(if full_at > most.saturating_add(3_600_000) { most } else { full_at })
    }

    fn write(&mut self, _: usize, full_at: u64) -> std::result::Result<(), fail::Error> {
        let (turn, old) = self.held.take().ok_or(fail::Error::Host)?;
        let new = full_at.to_be_bytes();
        let done = if old.as_deref() == Some(&new[..]) { Ok(()) } else { self.of.store.swap(NAME, old.as_deref(), Some(&new)) };
        drop(turn);
        if self.writes == 1 {
            self.leave();
        } else {
            (self.writes, self.starting) = (self.writes.saturating_sub(1), None);
        }
        done.map_err(|_| fail::Error::Host)
    }
}

/// How many more steps may compute now.
pub(super) struct Slots(Mutex<usize>, Condvar);
pub(super) struct Slot<'a>(&'a Slots);

impl Default for Slots {
    fn default() -> Self {
        Self::new(std::thread::available_parallelism().map_or(1, |n| n.get()))
    }
}

impl Slots {
    pub(super) fn new(n: usize) -> Self {
        Slots(Mutex::new(n.max(1)), Condvar::new())
    }

    pub(super) fn wait(&self) -> Slot<'_> {
        *self.1.wait_while(self.0.lock().expect("lock"), |n| *n == 0).expect("lock") -= 1;
        Slot(self)
    }
}

impl Drop for Slot<'_> {
    fn drop(&mut self) {
        *self.0.0.lock().expect("lock") += 1;
        self.0.1.notify_one();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use sylvanite_pw::ready::ready;

    fn stored(full_at: u64) -> Arc<Memory> {
        let m = Arc::new(Memory::default());
        m.swap(b"failures", None, Some(&full_at.to_be_bytes())).unwrap();
        m
    }

    #[test]
    fn four_at_once_and_one_in_six_hours() {
        let now = system_ms();
        assert!(now.abs_diff(1000 * SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs()) < 60_000);
        let f = |full_at| Failures { clock: Box::new(|| 0), ..Failures::new(stored(full_at)) }.unit();
        assert_eq!((f(3 * 21_600_000), f(3 * 21_600_000 + 1), f(4 * 21_600_000)), (Ok(()), Err(Error::Limited(1)), Err(Error::Limited(21_600))));
    }

    #[test]
    fn an_entry_over_an_hour_ahead_is_an_empty_bucket() {
        for (ahead, read) in [(3_600_000, 3_601_000), (3_600_001, 1000)] {
            let f = Failures::new(stored(1000 + ahead)).with_rate(Rate { burst: 1, every_ms: 1000 }, || 0);
            assert_eq!(f.now(1).ledger.read(0), Ok(read));
        }
    }

    #[test]
    fn a_step_leaves_at_its_last_write_or_when_dropped() {
        let f = Failures::in_memory();
        let running = || *f.running.0.lock().unwrap();
        let mut step = f.now(2);
        ready(&mut step, 0).unwrap();
        assert_eq!(running(), 1);
        ready(&mut step, 0).unwrap();
        assert_eq!(running(), 0);
        drop(step);
        drop(f.now(1));
        assert_eq!(running(), 0);
        assert_eq!(f.now(1).ledger.write(0, 0), Err(fail::Error::Host), "no write without a read");
    }

    /// With a burst of 3, two steps hold units concurrently; with a burst of 1, one does.
    #[test]
    fn fewer_steps_than_the_burst_run_at_once() {
        for (burst, most) in [(1, 1), (2, 1), (3, 2)] {
            let f = Failures::in_memory().with_rate(Rate { burst, every_ms: 1 }, || 0);
            let begin = || {
                let mut step = f.now(2);
                ready(&mut step, 0).unwrap();
                step
            };
            let held: Vec<_> = (0..most).map(|_| begin()).collect();
            std::thread::scope(|s| {
                let next = s.spawn(|| drop(begin()));
                std::thread::sleep(std::time::Duration::from_millis(100));
                assert!(!next.is_finished());
                drop(held);
            });
        }
    }

    #[test]
    fn slots_are_counted() {
        let free = |s: &Slots| *s.0.lock().unwrap();
        assert_eq!((free(&Slots::new(0)), free(&Slots::default())), (1, std::thread::available_parallelism().unwrap().get()));
        let s = Slots::new(1);
        let one = s.wait();
        assert_eq!(free(&s), 0);
        drop(one);
        assert_eq!(free(&s), 1);
    }
}
