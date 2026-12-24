//! Large zeroed buffers on huge pages.

use prover::pcs::Plain;
use std::ops::{Deref, DerefMut};

/// A fixed-size buffer of plain values. Pages are taken from the system when first written.
pub struct Arena<T: Plain> {
    base: *mut T,
    len: usize,
}

impl<T: Plain> Arena<T> {
    /// Reserves room for `len` values, all of whose bytes are zero.
    pub fn new(len: usize) -> Self {
        let bytes = Self::bytes(len);
        let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE;
        let access = libc::PROT_READ | libc::PROT_WRITE;
        let base = unsafe { libc::mmap(std::ptr::null_mut(), bytes, access, flags, -1, 0) };
        assert!(base != libc::MAP_FAILED, "cannot reserve {bytes} bytes");
        unsafe { libc::madvise(base, bytes, libc::MADV_HUGEPAGE) };
        Arena { base: base.cast(), len }
    }

    fn bytes(len: usize) -> usize {
        len.checked_mul(size_of::<T>()).unwrap().max(1)
    }
}

impl<T: Plain> Deref for Arena<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        unsafe { std::slice::from_raw_parts(self.base, self.len) }
    }
}

impl<T: Plain> DerefMut for Arena<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        unsafe { std::slice::from_raw_parts_mut(self.base, self.len) }
    }
}

impl<T: Plain> Drop for Arena<T> {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.base.cast(), Self::bytes(self.len)) };
    }
}

/// The most memory that this process has held, in bytes.
pub fn peak_memory() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let line = status.lines().find(|l| l.starts_with("VmHWM:")).unwrap();
    let kib: u64 = line.split_whitespace().nth(1).unwrap().parse().unwrap();
    kib * 1024
}
