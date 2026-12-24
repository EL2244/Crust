//! Blocks that wait committed before the message, and the bytes that a party keeps for them.
use harness::meter::{Meter, Phase};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};

thread_local! {
    static HELD: Cell<isize> = const { Cell::new(0) };
}

/// An allocator that counts, for each thread, the bytes taken less the bytes freed.
pub struct Count;

fn add(bytes: isize) {
    HELD.with(|h| h.set(h.get() + bytes));
}

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        add(block.size() as isize);
        unsafe { System.alloc(block) }
    }

    unsafe fn alloc_zeroed(&self, block: Layout) -> *mut u8 {
        add(block.size() as isize);
        unsafe { System.alloc_zeroed(block) }
    }

    unsafe fn realloc(&self, at: *mut u8, block: Layout, size: usize) -> *mut u8 {
        add(size as isize - block.size() as isize);
        unsafe { System.realloc(at, block, size) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        add(-(block.size() as isize));
        unsafe { System.dealloc(at, block) }
    }
}

/// The committed blocks of a run.
pub struct Stock<C> {
    /// Blocks that are committed before each message. A commitment that a message waits for counts as online. With 0,
    /// as in tests and vectors, each block is committed at its turn and counts as offline.
    pub size: usize,
    pub waiting: VecDeque<(usize, C)>,
    kept: Vec<AtomicIsize>,
}

impl<C> Stock<C> {
    pub fn new(n: usize) -> Stock<C> {
        Stock { size: 0, waiting: VecDeque::new(), kept: (0..n).map(|_| AtomicIsize::new(0)).collect() }
    }

    /// Opens a commitment on the meter. One that comes at the turn of its block, past the stock, is booked as online.
    pub fn open(&self, meter: &mut Meter, at_turn: bool) {
        if at_turn && self.size > 0 {
            meter.restart(Phase::Offline);
            meter.book(Phase::Online);
        } else {
            meter.begin(Phase::Offline);
        }
    }

    /// Runs a call of party i, and notes what it keeps apart from its reply. This needs the allocator Count.
    pub fn keep<E>(&self, i: usize, call: impl FnOnce() -> Result<Vec<u8>, E>) -> Result<Vec<u8>, E> {
        let before = HELD.get();
        let out = call();
        let reply = out.as_ref().map_or(0, Vec::capacity);
        self.kept[i].fetch_add(HELD.get() - before - reply as isize, Relaxed);
        out
    }

    /// The most bytes of a party after the first commitments, from the bytes of each before them.
    pub fn most(&self, before: &[usize]) -> usize {
        let each = |i: usize| before[i].checked_add_signed(self.kept[i].load(Relaxed)).expect("a count");
        (0..before.len()).map(each).max().unwrap_or(0)
    }
}
