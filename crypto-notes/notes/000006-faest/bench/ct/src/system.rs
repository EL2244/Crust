//! Replaces the system's randomness, clocks and process number, so that a call can be repeated with chosen secrets
//! and makes no system call.

use std::alloc::{GlobalAlloc, Layout};
use std::cell::Cell;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use tf_core::{alloc::WipingAllocator, prg::os_random};

type Source<'a> = &'a mut dyn FnMut(usize, &mut [u8]);

thread_local! {
    static SOURCE: Cell<Option<Source<'static>>> = const { Cell::new(None) };
    static CALLS: Cell<usize> = const { Cell::new(0) };
}

/// What `os_random` adds to its draw, given the constant clock and a pad key of zeros.
static PAD: OnceLock<[u8; 256]> = OnceLock::new();

/// Runs `call`, in which draw `i` of `os_random` on this thread returns what `source(i, _)` writes.
pub fn drawing<T>(source: Source, call: impl FnOnce() -> T) -> T {
    PAD.get_or_init(os_random);
    // SAFETY: the reference is removed before the borrow ends.
    SOURCE.set(Some(unsafe { std::mem::transmute::<Source, Source<'static>>(source) }));
    CALLS.set(0);
    let result = call();
    SOURCE.set(None);
    result
}

/// A source that hands out `bytes` in order.
pub fn from(mut bytes: &[u8]) -> impl FnMut(usize, &mut [u8]) {
    move |_, draw| draw.copy_from_slice(bytes.split_off(..draw.len()).expect("enough randomness"))
}

/// `os_random` asks first for the draw and then for the key of its pad.
#[unsafe(no_mangle)]
unsafe extern "C" fn getentropy(buffer: *mut u8, length: usize) -> i32 {
    // SAFETY: the caller passes a writable buffer of this length.
    let buffer = unsafe { std::slice::from_raw_parts_mut(buffer, length) };
    buffer.fill(0);
    if let Some(source) = SOURCE.take() {
        let calls = CALLS.replace(CALLS.get() + 1);
        if calls % 2 == 0 {
            source(calls / 2, buffer);
            buffer.iter_mut().zip(PAD.get().expect("set by drawing")).for_each(|(byte, pad)| *byte ^= pad);
        }
        SOURCE.set(Some(source));
    }
    0
}

#[unsafe(no_mangle)]
unsafe extern "C" fn clock_gettime(_: i32, time: *mut [i64; 2]) -> i32 {
    // SAFETY: the caller passes a writable structure.
    unsafe { time.write([1, 0]) };
    0
}

#[unsafe(no_mangle)]
extern "C" fn getpid() -> i32 {
    1
}

/// If set before the first allocation, all blocks come from `malloc`, where steptaint and scan follow them.
pub static FROM_MALLOC: AtomicBool = AtomicBool::new(false);

/// The wiping allocator. It takes no block from its pool whose alignment exceeds a cache line.
struct Allocator;

#[global_allocator]
static ALLOCATOR: Allocator = Allocator;

#[inline]
fn adjusted(layout: Layout) -> Layout {
    if FROM_MALLOC.load(Relaxed) && layout.size() >= 4096 { layout.align_to(128).unwrap() } else { layout }
}

// SAFETY: all three calls pass on the same layout for a block.
unsafe impl GlobalAlloc for Allocator {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { WipingAllocator.alloc(adjusted(layout)) }
    }
    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe { WipingAllocator.alloc_zeroed(adjusted(layout)) }
    }
    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe { WipingAllocator.dealloc(block, adjusted(layout)) }
    }
}
