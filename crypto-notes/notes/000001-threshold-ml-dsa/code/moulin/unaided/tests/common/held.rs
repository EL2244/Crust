//! An allocator that counts the bytes that each thread takes and gives back. A program that includes this file runs on it.
#![allow(unsafe_code, dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static HELD: Cell<isize> = const { Cell::new(0) };
    static TAKEN: Cell<Option<isize>> = const { Cell::new(None) };
}

fn count(bytes: isize) {
    let _ = HELD.try_with(|held| held.set(held.get() + bytes));
    if let (Some(taken), true) = (TAKEN.get(), bytes > 0) {
        TAKEN.set(Some(taken + bytes));
        harness::meter::charge((bytes as f64, 0.0));
    }
}

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size() as isize);
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count(layout.size() as isize);
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(size as isize - layout.size() as isize);
        unsafe { System.realloc(block, layout, size) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        count(-(layout.size() as isize));
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// The bytes of the heap that the result of a call holds.
pub fn by<T>(call: impl FnOnce() -> T) -> usize {
    let before = HELD.get();
    let _value = call();
    (HELD.get() - before) as usize
}

/// The bytes of the heap that a value gives back when it is dropped.
pub fn freed<T>(value: T) -> usize {
    let before = HELD.get();
    drop(value);
    (before - HELD.get()) as usize
}

/// Runs a call in which each byte that this thread takes costs one second on the meter, and gives the bytes taken. So a
/// test sees which work a meter timed.
pub fn priced(call: impl FnOnce()) -> f64 {
    TAKEN.set(Some(0));
    call();
    TAKEN.take().unwrap_or(0) as f64
}
