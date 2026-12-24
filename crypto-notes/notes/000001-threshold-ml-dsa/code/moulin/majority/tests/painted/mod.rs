//! A search for old bytes of the stack in states and freed blocks, for the tests of the crates above this one. Each
//! call runs on a painted stack, and an empty place in line or padding takes the paint along.
#![allow(dead_code, unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

const PAINT: u8 = 0xa5;
/// Padding, or one unused word.
pub const MOST: usize = 8;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    /// The longest run of paint so far, and the size of the value or block that held it.
    static LONGEST: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// The bytes that this thread has freed.
    static FREED: Cell<usize> = const { Cell::new(0) };
}

fn search(at: *const u8, size: usize) {
    let (mut run, mut longest) = (0, 0);
    for i in 0..size {
        // SAFETY: the callers give the start and the size of a live value or block.
        run = if unsafe { at.add(i).read_volatile() } == PAINT { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    LONGEST.set(LONGEST.get().max((longest, size)));
}

/// The allocator. A block starts as zeros, one that grows always moves, and small ones are searched when they go.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() <= 1 << 16 && ON.try_with(Cell::get) == Ok(true) {
            search(block, layout.size());
        }
        let _ = FREED.try_with(|freed| freed.set(freed.get() + layout.size()));
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// Runs a call on a painted stack.
pub fn painted<T>(call: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn paint() {
        black_box(&mut [PAINT; 1 << 18]);
    }
    #[inline(never)]
    fn below<T>(call: impl FnOnce() -> T) -> T {
        call()
    }
    paint();
    ON.set(true);
    let out = below(call);
    ON.set(false);
    out
}

/// The same on a state, whose own bytes are searched after the call.
pub fn step<S, T>(state: &mut S, call: impl FnOnce(&mut S) -> T) -> T {
    let out = painted(|| call(state));
    search((state as *const S).cast(), size_of::<S>());
    out
}

/// A state after its start, in a block of its own, and what else the start gives.
pub fn started<S, T>(start: impl FnOnce() -> (S, T)) -> (Box<S>, T) {
    let apart = |(state, rest)| (Box::new(state), rest);
    let (mut state, rest): (Box<S>, T) = painted(|| apart(start()));
    step(&mut *state, |_| ());
    (state, rest)
}

/// The bytes on the heap that a value holds.
pub fn heap<T>(value: T) -> usize {
    FREED.set(0);
    drop(value);
    FREED.take()
}

/// Fails if a run since the last call was longer than MOST.
pub fn few(what: &str) {
    within(MOST, what);
}

/// The same with another bound.
pub fn within(most: usize, what: &str) {
    let (longest, size) = LONGEST.take();
    assert!(longest <= most, "{what}: {longest} old bytes in a value or block of {size}");
}

#[test]
fn the_search_sees_an_empty_place() {
    let empty = || {
        let mut place: Option<[u8; 256]> = None;
        black_box(&mut place);
        black_box(Box::new(place))
    };
    step(&mut *painted(empty), |_| ());
    assert!(LONGEST.take().0 >= 128, "in a state");
    painted(|| drop(empty()));
    assert!(LONGEST.take().0 >= 128, "in a block that goes");
}
