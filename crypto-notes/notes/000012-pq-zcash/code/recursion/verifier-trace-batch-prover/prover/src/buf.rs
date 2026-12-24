//! Large buffers on huge pages, kept from one proof to the next.
extern "C" { fn mmap(a: *mut u8, n: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8; fn madvise(a: *mut u8, n: usize, adv: i32) -> i32; fn munmap(a: *mut u8, n: usize) -> i32; }
/// Zero-filled memory for a type of which any bit pattern is a value.
pub struct Buf<T: Copy> { base: *mut u8, bytes: usize, p: *mut T, n: usize }
impl<T: Copy> Buf<T> { pub fn new(n: usize) -> Self { let bytes = n * size_of::<T>() + (4 << 20);
    unsafe { let base = mmap(std::ptr::null_mut(), bytes, 3, 0x22, -1, 0); assert!(base as isize != -1); madvise(base, bytes, 14);
        Buf { base, bytes, p: base.add(base.align_offset(1 << 21)) as *mut T, n } } } }
impl<T: Copy> Drop for Buf<T> { fn drop(&mut self) { unsafe { munmap(self.base, self.bytes); } } }
impl<T: Copy> std::ops::Deref for Buf<T> { type Target = [T]; fn deref(&self) -> &[T] { unsafe { std::slice::from_raw_parts(self.p, self.n) } } }
impl<T: Copy> std::ops::DerefMut for Buf<T> { fn deref_mut(&mut self) -> &mut [T] { unsafe { std::slice::from_raw_parts_mut(self.p, self.n) } } }
