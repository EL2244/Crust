//! Once-initialized storage for capability words.
//!
//! The initializer runs exactly once, and threads that race with it wait. A panicking initializer
//! poisons the cell, so that waiters and later callers panic too instead of running on undetected
//! hardware. The initializer must not re-enter the same cell: it would wait on itself.

use core::sync::atomic::{AtomicU8, AtomicU32, Ordering};

const UNINIT: u8 = 0;
const RUNNING: u8 = 1;
const READY: u8 = 2;
const FAILED: u8 = 3;

/// The words come first, where `x86_64::detected` reads them.
#[repr(C)]
pub(super) struct CapabilityCell<const N: usize> {
    words: [AtomicU32; N],
    state: AtomicU8,
}

/// An initializer had already started, and the offered one was not used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Occupied;

impl<const N: usize> CapabilityCell<N> {
    pub(super) const fn new() -> Self {
        Self {
            state: AtomicU8::new(UNINIT),
            words: [const { AtomicU32::new(0) }; N],
        }
    }

    /// Whether an initializer has completed successfully.
    #[inline]
    #[cfg(any(test, target_arch = "x86_64"))]
    pub(super) fn is_ready(&self) -> bool {
        self.state.load(Ordering::Acquire) == READY
    }

    /// Returns the words, running `detect` first if no initializer has started.
    ///
    /// Everything `detect` did, including stores to other statics, happens before every return
    /// on any thread: the initializer stores `READY` with `Release`, and every other path to a
    /// return has observed it with `Acquire`.
    ///
    /// # Panics
    ///
    /// If `detect` panics (the cell is then poisoned), or if a previous
    /// initializer panicked.
    #[inline]
    pub(super) fn get_or_init(&self, detect: impl FnOnce() -> [u32; N]) -> [u32; N] {
        if self.state.load(Ordering::Acquire) == READY {
            return self.load_words();
        }
        self.get_or_init_slow(detect)
    }

    #[cold]
    fn get_or_init_slow(&self, detect: impl FnOnce() -> [u32; N]) -> [u32; N] {
        match self.try_init(detect) {
            Ok(words) => words,
            Err(Occupied) => self.wait(),
        }
    }

    /// Runs `detect` only if no initializer has started.
    ///
    /// # Panics
    ///
    /// If `detect` panics (the cell is then poisoned).
    pub(super) fn try_init(&self, detect: impl FnOnce() -> [u32; N]) -> Result<[u32; N], Occupied> {
        match self
            .state
            .compare_exchange(UNINIT, RUNNING, Ordering::Acquire, Ordering::Acquire)
        {
            Ok(_) => Ok(self.run_initializer(detect)),
            Err(_) => Err(Occupied),
        }
    }

    fn run_initializer(&self, detect: impl FnOnce() -> [u32; N]) -> [u32; N] {
        struct PoisonOnUnwind<'a>(&'a AtomicU8);
        impl Drop for PoisonOnUnwind<'_> {
            fn drop(&mut self) {
                self.0.store(FAILED, Ordering::Release);
            }
        }
        let poison = PoisonOnUnwind(&self.state);
        let words = detect();
        #[expect(
            clippy::mem_forget,
            reason = "the guard holds only a reference to the cell's state, not a resource or a secret"
        )]
        core::mem::forget(poison);

        for (slot, word) in self.words.iter().zip(words) {
            slot.store(word, Ordering::Relaxed);
        }
        self.state.store(READY, Ordering::Release);
        words
    }

    #[cold]
    fn wait(&self) -> [u32; N] {
        loop {
            match self.state.load(Ordering::Acquire) {
                READY => return self.load_words(),
                FAILED => panic!(
                    "fastfrodo::cpu: CPU capability detection failed earlier in this process; refusing to continue"
                ),
                _ => relax(),
            }
        }
    }

    #[inline]
    fn load_words(&self) -> [u32; N] {
        // Relaxed suffices: callers have observed READY with Acquire.
        core::array::from_fn(|i| self.words[i].load(Ordering::Relaxed))
    }
}

#[inline]
fn relax() {
    std::thread::yield_now();
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::sync::atomic::AtomicUsize;

    #[test]
    fn initializer_runs_once_and_result_sticks() {
        let cell = CapabilityCell::<2>::new();
        assert!(!cell.is_ready());
        let calls = AtomicUsize::new(0);
        let first = cell.get_or_init(|| {
            calls.fetch_add(1, Ordering::SeqCst);
            [0xdead_beef, 7]
        });
        assert_eq!(first, [0xdead_beef, 7]);
        assert!(cell.is_ready());
        let second = cell.get_or_init(|| {
            calls.fetch_add(1, Ordering::SeqCst);
            [0, 0]
        });
        assert_eq!(second, [0xdead_beef, 7]);
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn racing_threads_run_one_initializer_and_agree() {
        let cell = Arc::new(CapabilityCell::<3>::new());
        let calls = Arc::new(AtomicUsize::new(0));
        let handles: std::vec::Vec<_> = (0..16)
            .map(|_| {
                let cell = Arc::clone(&cell);
                let calls = Arc::clone(&calls);
                std::thread::spawn(move || {
                    cell.get_or_init(|| {
                        calls.fetch_add(1, Ordering::SeqCst);
                        // Widen the race window so waiters really wait.
                        std::thread::sleep(std::time::Duration::from_millis(20));
                        [1, 2, 3]
                    })
                })
            })
            .collect();
        for h in handles {
            assert_eq!(h.join().unwrap(), [1, 2, 3]);
        }
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn panicking_initializer_poisons_the_cell() {
        let cell = CapabilityCell::<1>::new();
        let first = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            cell.get_or_init(|| panic!("no AES-NI"))
        }));
        assert!(first.is_err());
        assert!(!cell.is_ready());
        let second =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cell.get_or_init(|| [42])));
        assert!(
            second.is_err(),
            "a poisoned cell must not run a second initializer"
        );
        assert!(!cell.is_ready());
        assert_eq!(cell.try_init(|| [7]), Err(Occupied));
    }

    #[test]
    fn explicit_initializer_wins_only_when_first() {
        let cell = CapabilityCell::<2>::new();
        assert_eq!(cell.try_init(|| [5, 6]), Ok([5, 6]));
        assert!(cell.is_ready());
        assert_eq!(cell.try_init(|| [0, 0]), Err(Occupied));
        assert_eq!(cell.get_or_init(|| [0, 0]), [5, 6]);

        let cell = CapabilityCell::<2>::new();
        assert_eq!(cell.get_or_init(|| [1, 2]), [1, 2]);
        assert_eq!(cell.try_init(|| [3, 4]), Err(Occupied));
        assert_eq!(cell.get_or_init(|| [0, 0]), [1, 2]);
    }
}
