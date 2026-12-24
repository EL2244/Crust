use crate::guard::drain;
use core::alloc::{GlobalAlloc, Layout};

/// An allocator that zeroes each block before freeing it. The core frees temporary vectors that hold
/// secrets without wiping them, so programs install this as their global allocator. The inner allocator loads addresses
/// just after the core has stored secrets, so it runs after [`drain`].
pub struct Wiping<A>(pub A);

/// Unused bytes before a block; eight more follow it. An allocator keeps its links at the ends of free blocks and may load them
/// before it has tested whether a neighbour is free, so no secret lies there.
#[inline(always)]
fn head(layout: Layout) -> usize {
    layout.align().max(32)
}

#[inline(always)]
fn wider(layout: Layout) -> Option<Layout> {
    Layout::from_size_align(layout.size().checked_add(head(layout) + 8)?, layout.align()).ok()
}

#[inline(always)]
fn inside(layout: Layout, get: impl FnOnce(Layout) -> *mut u8) -> *mut u8 {
    let p = wider(layout).map_or(core::ptr::null_mut(), get);
    if p.is_null() { p } else { p.wrapping_add(head(layout)) }
}

// SAFETY: a block lies inside one of the inner allocator, at a multiple of its alignment. realloc keeps its default, which copies and frees.
unsafe impl<A: GlobalAlloc> GlobalAlloc for Wiping<A> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        drain();
        inside(layout, |l| unsafe { self.0.alloc(l) })
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        drain();
        inside(layout, |l| unsafe { self.0.alloc_zeroed(l) })
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        drain();
        unsafe {
            let (p, layout) = (p.sub(head(layout)), wider(layout).unwrap_unchecked());
            p.write_bytes(0, layout.size());
            // The optimiser must assume that the zeros are read.
            core::hint::black_box(p);
            self.0.dealloc(p, layout)
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

    static DIRTY: AtomicBool = AtomicBool::new(false);
    struct Spy;
    unsafe impl GlobalAlloc for Spy {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            unsafe { std::alloc::System.alloc(l) }
        }
        unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
            let dirty = unsafe { core::slice::from_raw_parts(p, l.size()) }.iter().any(|&b| b != 0);
            DIRTY.fetch_or(dirty, Relaxed);
            unsafe { std::alloc::System.dealloc(p, l) }
        }
    }
    #[global_allocator]
    static A: Wiping<Spy> = Wiping(Spy);

    #[test]
    fn freed_and_moved_blocks_are_zero() {
        let mut v = std::vec![7u8; 100];
        v.extend_from_slice(&[9; 5000]);
        drop(core::hint::black_box(v));
        assert!(!DIRTY.load(Relaxed));
    }
}
