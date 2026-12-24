//! Reads the dead frames of the calling thread through /proc/self/mem.
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Bytes of stack that the test reads, more than any call of the tests uses.
const DEPTH: usize = 1 << 17;

/// An address just below the frame of the caller.
#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn call(f: &mut dyn FnMut()) {
    let room = [0u8; 1024];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// Fills the stack below the caller with a byte other than zero.
#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 4096]);
}

/// What f leaves on a filled stack, from the deepest byte that it wrote.
#[inline(never)]
pub fn left(f: &mut dyn FnMut()) -> Vec<u8> {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    fill();
    call(f);
    memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
    let unused = stack.iter().take_while(|&&byte| byte == 0xa5).count();
    stack.split_off(unused)
}

/// Whether the bytes hold half of one of the secrets.
pub fn holds(stack: &[u8], secrets: &[[u8; 32]]) -> bool {
    stack.array_windows::<16>().any(|bytes| secrets.as_flattened().as_chunks::<16>().0.contains(bytes))
}
