//! The row store-pool of the benchmarks: the bytes that a step frees.
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::Ordering::Relaxed;
use std::sync::atomic::{AtomicBool, AtomicIsize};

static WATCH: AtomicBool = AtomicBool::new(false);
static FREED: AtomicIsize = AtomicIsize::new(0);

/// The system's allocator. While WATCH is set it counts the bytes freed, less those taken.
struct Counted;

fn note(freed: usize, taken: usize) {
    if WATCH.load(Relaxed) {
        FREED.fetch_add(freed as isize - taken as isize, Relaxed);
    }
}

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Counted {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        note(0, block.size());
        unsafe { System.alloc(block) }
    }

    unsafe fn alloc_zeroed(&self, block: Layout) -> *mut u8 {
        note(0, block.size());
        unsafe { System.alloc_zeroed(block) }
    }

    unsafe fn realloc(&self, at: *mut u8, block: Layout, size: usize) -> *mut u8 {
        note(block.size(), size);
        unsafe { System.realloc(at, block, size) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        note(block.size(), 0);
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static COUNTED: Counted = Counted;

/// The bytes that this work frees, less those that it takes. No other thread may work beside it.
pub fn freed(work: impl FnOnce()) -> usize {
    FREED.store(0, Relaxed);
    WATCH.store(true, Relaxed);
    work();
    WATCH.store(false, Relaxed);
    FREED.load(Relaxed) as usize
}
