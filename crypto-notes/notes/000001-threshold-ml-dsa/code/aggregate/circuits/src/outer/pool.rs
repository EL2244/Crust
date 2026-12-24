//! Buffers of plain data, and a pointer through which parallel tasks write disjoint places.
use crate::outer::simd::E8;
use crate::outer::simd::K8;
pub use aggregate_buffers::Buf;
pub use aggregate_buffers::Pod;

// SAFETY: K8, E8 and E are arrays of words: every bit pattern is a value, and none holds a pointer or a Drop.
unsafe impl Pod for K8 {}
unsafe impl Pod for E8 {}
unsafe impl Pod for crate::outer::field::E {}

/// A pointer that parallel tasks share to write disjoint places.
#[derive(Clone, Copy)]
pub struct Shared<T>(pub *mut T);
// SAFETY: Shared carries an address alone. Each read or write through it is unsafe code under a contract of its own (at
// below), so sending or sharing the address is harmless.
unsafe impl<T> Send for Shared<T> {}
unsafe impl<T> Sync for Shared<T> {}
impl<T> Shared<T> {
    /// The address of place i of the block that self.0 points into.
    ///
    /// # Safety
    /// self.0 must point into a live block that holds more than i values of T, or i must be the block's length. A
    /// caller that writes through the result while other tasks hold the same Shared must write a place that no other
    /// task reads or writes at the same time.
    #[inline(always)]
    pub unsafe fn at(self, i: usize) -> *mut T {
        // SAFETY: by the caller's duty, i stays inside the block or one past its end, as pointer::add requires.
        unsafe { self.0.add(i) }
    }
}
