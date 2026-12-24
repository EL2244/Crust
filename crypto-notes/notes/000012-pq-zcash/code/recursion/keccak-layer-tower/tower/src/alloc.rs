//! The allocator: blocks of 256 bytes or more are aligned to cache lines, and large ones come from the kernel in huge pages.
use std::alloc::{GlobalAlloc, Layout, System};

extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn munmap(addr: *mut u8, len: usize) -> i32;
    fn madvise(addr: *mut u8, len: usize, advice: i32) -> i32;
}
const LARGE: usize = 1 << 22;
const HUGE_PAGE: usize = 1 << 21;
fn lines(l: Layout) -> Layout {
    if l.size() >= 256 {
        l.align_to(64).unwrap()
    } else {
        l
    }
}

pub struct Aligned;
unsafe impl GlobalAlloc for Aligned {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if l.size() < LARGE {
            return System.alloc(lines(l));
        }
        let n = l.size().next_multiple_of(HUGE_PAGE);
        // read and write, private and anonymous; then MADV_HUGEPAGE
        let p = mmap(std::ptr::null_mut(), n, 3, 0x22, -1, 0);
        if p as isize == -1 {
            return std::ptr::null_mut();
        }
        madvise(p, n, 14);
        p
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if l.size() < LARGE {
            System.alloc_zeroed(lines(l))
        } else {
            self.alloc(l)
        }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if l.size() < LARGE {
            System.dealloc(p, lines(l))
        } else {
            munmap(p, l.size().next_multiple_of(HUGE_PAGE));
        }
    }
}
#[global_allocator]
static ALLOCATOR: Aligned = Aligned;
