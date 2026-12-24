//! The zeros that a scrub of dead stack leaves, read on a stack of the test's own
//! (`super::stack`), above a guard page (`super::guarded`).
//!
//! A frame counts as scrubbed where the deepest bytes that the call writes are zeros, as many as
//! the frame has. A test fails for a scrub that is left out or does not reach as deep as the
//! routine writes. It passes for a scrub that lies lower than the frame, as in a function that is
//! not inlined, and it does not see whether the routine runs. In an unoptimized build it also
//! fails where Rust code reaches below the frame before the routine, or writes over it after the
//! scrub.

use core::ffi::c_void;

use super::guarded::{PROT_NONE, PROT_READ_WRITE, mprotect, page};
use super::stack::PrivateStack;

const CANARY: u8 = 0x5c;

extern "C" fn call(f: *mut &mut dyn FnMut()) {
    // SAFETY: `stack_behind` passes a pointer to a live reference that nothing else uses.
    unsafe { (*f)() };
}

/// A stack of canaries that `f` ran on, from `start` bytes below its top. A panic of `f` ends the
/// process, since `call` is `extern "C"`. A call that runs off the stack meets the guard page.
fn stack_behind(start: usize, mut f: &mut dyn FnMut()) -> PrivateStack {
    assert!(start.is_multiple_of(16) && start < 4096);
    let mut stack = PrivateStack::new(64 * 1024 + 2 * page());
    stack.fill(CANARY);
    let top = stack.top() - start;
    let guard = stack.base().next_multiple_of(page()) as *mut c_void;
    // SAFETY: the page is the stack's own, and nothing uses it until it is given back. What `start`
    // leaves of 64 KiB above it holds the frames of a wrapper and of its routine, and the page
    // stops others.
    unsafe {
        assert_eq!(mprotect(guard, page(), PROT_NONE), 0);
        stack.run_from(top, call, &raw mut f);
        assert_eq!(mprotect(guard, page(), PROT_READ_WRITE), 0);
    }
    stack
}

/// How many zeros lie from the deepest byte that `f` writes of its stack, at the fewest of eight
/// places of the stack pointer: a routine that aligns part of its frame is deepest at one of them.
pub(crate) fn zeros_at_deepest(f: &mut dyn FnMut()) -> usize {
    let mut fewest = usize::MAX;
    for start in (0..128).step_by(16) {
        let stack = stack_behind(start, f);
        let written = stack.bytes().iter().skip_while(|&&b| b == CANARY);
        fewest = fewest.min(written.take_while(|&&b| b == 0).count());
    }
    fewest
}
