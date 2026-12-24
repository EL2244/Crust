//! A painted stack, and an allocator that seeks the paint in the blocks that go.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

const PAINT: u8 = 0xa5;
/// The padding of small values in vectors and plain boxes, which is shorter than a word.
pub const MOST: usize = 7;

thread_local! {
    /// The longest run of paint so far, while a call runs.
    static LONGEST: Cell<Option<usize>> = const { Cell::new(None) };
}

/// The allocator. A block starts as zeros, and one that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Ok(Some(most)) = LONGEST.try_with(Cell::get) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let longest = bytes.split(|&b| b != PAINT).map(<[u8]>::len).max();
            LONGEST.set(Some(most.max(longest.unwrap_or(0))));
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// Runs a call on a painted stack, and gives the longest run of paint in a block that it freed.
pub fn painted<T>(call: impl FnOnce() -> T) -> (T, usize) {
    #[inline(never)]
    fn paint() {
        black_box(&mut [PAINT; 1 << 18]);
    }
    #[inline(never)]
    fn below<T>(call: impl FnOnce() -> T) -> T {
        call()
    }
    paint();
    LONGEST.set(Some(0));
    let out = below(call);
    (out, LONGEST.take().unwrap())
}
