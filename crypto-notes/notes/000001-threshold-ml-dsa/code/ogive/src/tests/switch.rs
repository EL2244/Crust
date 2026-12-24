//! The switches as the crate's own tests set them, for one thread.
use super::Rule;
use std::cell::Cell;

thread_local!(static DROPPED: Cell<[Option<Rule>; 2]> = const { Cell::new([None; 2]) });

thread_local!(static LIE: Cell<(usize, usize, usize)> = const { Cell::new((3, 0, 0)) });

pub(crate) fn cheat(at: usize, round: usize, side: usize, message: &mut [u8]) {
    message[message.len() - 1] ^= u8::from(LIE.get() == (at, round, side));
}
/// Runs a test on this thread with one lie in a pool.
pub(crate) fn cheating<T>(lie: (usize, usize, usize), run: impl FnOnce() -> T) -> T {
    LIE.set(lie);
    let out = run();
    LIE.set((3, 0, 0));
    out
}
pub(crate) fn kept(rule: Rule) -> bool {
    !DROPPED.get().contains(&Some(rule))
}
/// Runs a test on this thread with a rule dropped, beside one that an outer call drops.
pub(crate) fn without<T>(rule: Rule, run: impl FnOnce() -> T) -> T {
    let old = DROPPED.get();
    DROPPED.set([Some(rule), old[0]]);
    let out = run();
    DROPPED.set(old);
    out
}

thread_local!(static SPOILT: Cell<(usize, usize)> = const { Cell::new((0, 0)) });

/// Stands for ct in the files that call a sampler, so that a test can turn the verdict on a draw to a failure.
pub(crate) mod draws {
    pub(crate) trait Opened: Copy {
        fn spoilt(self) -> Self {
            self
        }
    }
    impl Opened for u64 {}
    impl Opened for bool {
        fn spoilt(self) -> Self {
            let (skip, count) = super::SPOILT.get();
            super::SPOILT.set(if skip > 0 { (skip - 1, count) } else { (0, count.saturating_sub(1)) });
            self && (skip > 0 || count == 0)
        }
    }
    pub(crate) fn open<T: Opened>(value: T) -> T {
        ct::open(value).spoilt()
    }
}
/// Runs a test on this thread in which the draws of a sampler with these numbers fail, counted from 0.
pub(crate) fn failing<T>(draws: std::ops::Range<usize>, run: impl FnOnce() -> T) -> T {
    SPOILT.set((draws.start, draws.len()));
    let out = run();
    SPOILT.set((0, 0));
    out
}
/// The draws that are left before the first one that fails.
pub(crate) fn skipped() -> usize {
    SPOILT.get().0
}

/// An event that is too rare for a test to meet: a short ExpandA, no identity key, no signature, a fault in a box, and
/// a shift whose bytes hold this many values.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rare {
    Matrix,
    Identity,
    Signature,
    Box,
    Shift(usize),
}
thread_local!(static FORCED: Cell<Option<Rare>> = const { Cell::new(None) });

/// Runs a test on this thread in which the event happens at each chance.
pub(crate) fn forcing<T>(event: Rare, run: impl FnOnce() -> T) -> T {
    FORCED.set(Some(event));
    let out = run();
    FORCED.set(None);
    out
}
/// The value, or an empty one if the event is forced.
pub(crate) fn unless<T: Default>(event: Rare, value: T) -> T {
    if FORCED.get() == Some(event) { T::default() } else { value }
}
/// The bytes of a shift, or bytes that hold the forced number of values at their end.
pub(crate) fn starved(b: [u8; 1536]) -> [u8; 1536] {
    let Some(Rare::Shift(values)) = FORCED.get() else { return b };
    let half = |m: usize| if m + values >= 3072 { 8 } else { 9 };
    std::array::from_fn(|at| half(2 * at) | half(2 * at + 1) << 4)
}
