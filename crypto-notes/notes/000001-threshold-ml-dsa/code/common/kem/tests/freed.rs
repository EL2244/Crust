//! The calls keep their working values on the stack, which they overwrite, so they free no block of the heap.
#![allow(unsafe_code)]
use kem::Set;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static FREED: Cell<usize> = const { Cell::new(0) };
}

struct Count;

// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let _ = FREED.try_with(|freed| freed.set(freed.get() + 1));
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// The result of a call, and the number of blocks that it freed.
fn freed<T>(call: impl FnOnce() -> T) -> (T, usize) {
    let before = FREED.get();
    let value = call();
    (value, FREED.get() - before)
}

#[test]
fn no_call_frees_a_block() {
    for set in [Set::MlKem768, Set::MlKem1024] {
        let (seed, coins) = ([9; 64], [5; 32]);
        let (ek, first) = freed(|| kem::public_key(set, &seed));
        let (dk, second) = freed(|| kem::expanded_key(set, &seed));
        let (sent, third) = freed(|| kem::encapsulate(set, &ek, &coins).unwrap());
        let rest = [
            freed(|| kem::valid_key(set, &ek)),
            freed(|| kem::decapsulate(set, &seed, &sent.0).is_some()),
            freed(|| kem::decapsulate_expanded(set, &dk, &sent.0).is_some()),
        ];
        assert_eq!(([first, second, third], rest), ([0; 3], [(true, 0); 3]));
        // The control: a freed block is counted.
        assert_eq!(freed(|| drop(ek)).1, 1);
    }
}
