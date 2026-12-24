//! An allocator that counts, over all threads, the bytes asked for less the bytes freed, and the most of these.
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::SeqCst;

static HELD: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);

fn take(bytes: usize) {
    MOST.fetch_max(HELD.fetch_add(bytes, SeqCst) + bytes, SeqCst);
}

struct Count;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        take(block.size());
        unsafe { System.alloc(block) }
    }

    unsafe fn alloc_zeroed(&self, block: Layout) -> *mut u8 {
        take(block.size());
        unsafe { System.alloc_zeroed(block) }
    }

    /// A block that grows counts beside its old place, as if it always moved.
    unsafe fn realloc(&self, at: *mut u8, block: Layout, size: usize) -> *mut u8 {
        take(size);
        HELD.fetch_sub(block.size(), SeqCst);
        unsafe { System.realloc(at, block, size) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        HELD.fetch_sub(block.size(), SeqCst);
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// The bytes that the process holds.
pub fn held() -> usize {
    HELD.load(SeqCst)
}

/// The most bytes held since the last call.
pub fn most() -> usize {
    MOST.swap(held(), SeqCst)
}

/// The control: lists of known sizes give their bytes, also on another thread, and a list that is freed or has moved
/// counts in the peak alone. No other thread may work beside it.
pub fn control() {
    let (mut kept, before) = (Vec::<u8>::new(), (most(), held()).1);
    drop(std::hint::black_box(vec![1u8; 5000]));
    kept.reserve_exact(1000);
    assert_eq!((held() - before, most() - before), (1000, 5000));
    kept.reserve_exact(6000);
    assert_eq!((held() - before, most() - before), (6000, 7000));
    drop(std::hint::black_box(kept));
    assert_eq!(held(), before);
    let far = std::thread::spawn(|| std::hint::black_box(vec![1u8; 1 << 20])).join().expect("a thread");
    assert!((1 << 20..(1 << 20) + 4096).contains(&(held() - before)));
    drop(far);
    most();
}
