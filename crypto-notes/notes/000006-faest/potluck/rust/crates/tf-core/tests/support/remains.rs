//! What a value leaves in memory when it is dropped. Tests include this file by its path.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::mem::ManuallyDrop;
use std::ptr::null_mut;

/// The system's allocator, which also copies what a thread frees while [`remains`] runs on it.
struct Recorder;

#[global_allocator]
static ALLOCATOR: Recorder = Recorder;

thread_local! {
    static FREED: Cell<*mut Vec<u8>> = const { Cell::new(null_mut()) };
}

/// Appends `length` bytes from `start`, which must be readable.
unsafe fn copy(start: *const u8, length: usize, out: &mut Vec<u8>) {
    // SAFETY: the caller guarantees the range.
    out.extend_from_slice(unsafe { std::slice::from_raw_parts(std::hint::black_box(start), length) });
}

// SAFETY: every call goes to the system's allocator. The default `realloc` allocates, copies and frees.
unsafe impl GlobalAlloc for Recorder {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees are passed on. Zeros hide bytes the test itself freed earlier.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees are passed on.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let freed = FREED.replace(null_mut());
        // SAFETY: the pointer is null or set by `remains` on this thread, and the block is still allocated.
        unsafe {
            if let Some(freed) = freed.as_mut() {
                copy(block, layout.size(), freed);
            }
            System.dealloc(block, layout);
        }
        FREED.set(freed);
    }
}

/// The heap blocks that `call` frees on this thread, as they were left.
pub fn freed(call: impl FnOnce()) -> Vec<u8> {
    let mut left = Vec::new();
    FREED.set(&raw mut left);
    call();
    FREED.set(null_mut());
    left
}

/// Drops `value` in place. Returns the heap blocks that this frees and the place itself, as they were left.
pub fn remains<T>(value: T) -> Vec<u8> {
    let mut value = ManuallyDrop::new(value);
    // SAFETY: the value is dropped once, and only its bytes are read afterwards.
    unsafe {
        let mut left = freed(|| ManuallyDrop::drop(&mut value));
        copy((&raw const value).cast(), size_of::<T>(), &mut left);
        left
    }
}

/// Panics if eight bytes of one of the `secrets` outlast `value`.
pub fn assert_wiped<T>(value: T, secrets: &[&[u8]]) {
    let left = remains(value);
    let left: std::collections::HashSet<_> = left.windows(8).collect();
    for (index, secret) in secrets.iter().enumerate() {
        assert!(
            secret.len() >= 8 && secret.as_chunks::<8>().0.iter().all(|part| !left.contains(&part[..])),
            "secret {index}"
        );
    }
}
