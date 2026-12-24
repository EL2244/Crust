//! A mark on the stack before a call, and a read of the dead frames after it.
use std::hint::black_box;

pub const MARK: u8 = 0xA5;
/// The bytes of stack that are read, more than these calls use.
pub const DEPTH: usize = 1 << 20;

#[inline(never)]
pub fn fill() {
    black_box(&mut [MARK; 2 * DEPTH]);
}

/// Runs a call below some room, which the read of the stack takes for its own frames.
#[inline(never)]
pub fn below<T>(call: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn inner<T>(call: impl FnOnce() -> T) -> T {
        call()
    }
    let room = black_box([0u8; 1024]);
    let out = inner(call);
    black_box(&room);
    out
}

/// The dead frames below the caller, from the lowest byte up, but for the room.
#[inline(never)]
pub fn dead(stack: &mut [u8]) {
    let here = 0u64;
    let top = black_box(&raw const here).cast::<u8>();
    for i in 0..stack.len() {
        // The mark has touched these addresses, and nothing lives there now.
        stack[i] = unsafe { top.wrapping_sub(DEPTH - i).read_volatile() };
    }
}
