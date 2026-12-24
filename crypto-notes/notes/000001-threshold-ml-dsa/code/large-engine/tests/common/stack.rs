//! A reader of the own stack.
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// Bytes of stack that the test reads, more than any step uses.
const DEPTH: usize = 1 << 21;
/// The calls of a wipe leave a few bytes of their own. Addresses on AArch64 have more bytes other than zero.
pub const FEW: usize = if cfg!(target_arch = "aarch64") { 320 } else { 256 };

#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn call(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 4096]);
}

/// The bytes that f wrote and left other than zero, below the first frames.
#[inline(never)]
pub fn left(f: &mut dyn FnMut()) -> usize {
    dump(f).iter().filter(|&&b| b != 0 && b != 0xa5).count()
}

/// The stack after f, below the first frames.
#[inline(never)]
pub fn dump(f: &mut dyn FnMut()) -> Vec<u8> {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    fill();
    call(f);
    memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
    stack.truncate(DEPTH - 4096);
    stack
}

/// Runs a test on a thread with room for the reads.
pub fn deep(run: fn()) {
    std::thread::Builder::new().stack_size(8 * DEPTH).spawn(run).unwrap().join().unwrap();
}
