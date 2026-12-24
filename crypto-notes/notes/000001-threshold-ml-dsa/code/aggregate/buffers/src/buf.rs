//! Page-aligned buffers of plain data (`Buf`) and the trait `Pod` that names the types they may hold.
//! A buffer takes its memory from the crate's `arena` and gives it back when dropped.
use crate::arena;
use aggregate_simd::isa::{__m128i, __m256i, __m512i};

/// Plain data: every bit pattern of its size is a value of the type, zeros included.
/// A `Buf` may hand out memory that holds the bytes of an earlier use, so it holds only such types.
/// A reference is not plain data, since zero bytes make a null reference.
///
/// # Safety
/// Every bit pattern of `size_of::<Self>()` bytes must be a valid `Self`.
/// `Self` must have no padding bytes, so that memory a `Buf` hands out again holds only initialised bytes.
pub unsafe trait Pod: Copy + Send + Sync {}
// SAFETY: this impl and the nine below cover integers and floats, which take every bit pattern and have no
// padding.
unsafe impl Pod for u8 {}
unsafe impl Pod for u16 {}
unsafe impl Pod for u32 {}
unsafe impl Pod for u64 {}
unsafe impl Pod for i8 {}
unsafe impl Pod for i16 {}
unsafe impl Pod for i32 {}
unsafe impl Pod for i64 {}
unsafe impl Pod for f32 {}
unsafe impl Pod for f64 {}
// SAFETY: this impl and the two below cover SIMD vectors, which take every bit pattern and have no padding.
unsafe impl Pod for __m128i {}
unsafe impl Pod for __m256i {}
unsafe impl Pod for __m512i {}
// SAFETY: an array of plain data has no bytes between its elements, and each element takes any bit pattern.
unsafe impl<T: Pod, const N: usize> Pod for [T; N] {}
/// Bytes taken by `len` values of `T`. It panics if the count overflows or passes `isize::MAX`.
fn bytes_of<T>(len: usize) -> usize {
    len.checked_mul(size_of::<T>())
        .filter(|&b| b <= isize::MAX as usize)
        .expect("buffer larger than the address space")
}

/// A buffer of `len` values of plain data.
/// Its memory is aligned to 4,096 bytes, and goes back on drop to the arena or to the system.
/// A buffer from `none` holds no memory, and its pointer is only dangling.
pub struct Buf<T: Copy> {
    ptr: *mut T,
    len: usize,
    /// Bytes held. It is zero when the buffer holds no memory.
    bytes: usize,
}
// SAFETY: a `Buf` owns its memory alone, as a `Box<[T]>` does, so it may move to another thread when `T` is
// Send.
unsafe impl<T: Copy + Send> Send for Buf<T> {}
// SAFETY: a shared `Buf` gives only `&[T]`, and raw access through `ptr` is unsafe code bound by that
// method's doc.
unsafe impl<T: Copy + Sync> Sync for Buf<T> {}
impl<T: Pod> Buf<T> {
    /// A buffer of `len` zeros in a mapping of its own. Pages that nothing touches cost no memory.
    pub fn zeroed(len: usize) -> Self {
        const { assert!(align_of::<T>() <= 4096, "mappings align to 4,096 bytes") };
        let bytes = bytes_of::<T>(len)
            .max(1)
            .checked_next_multiple_of(4096)
            .expect("buffer larger than the address space");
        Self { ptr: arena::fresh(bytes) as *mut T, len, bytes }
    }
    /// A buffer from the arena's pool, aligned to 4,096 bytes, whose contents are left by an earlier use.
    /// `T: Pod` makes any such bytes valid values of `T`.
    pub fn pooled(len: usize) -> Self {
        const { assert!(align_of::<T>() <= 4096, "the arena aligns to 4,096 bytes") };
        let (p, bytes) = arena::take(bytes_of::<T>(len));
        Self { ptr: p as *mut T, len, bytes }
    }
    /// A buffer of no element, which holds no memory.
    pub fn none() -> Self {
        Self { ptr: core::ptr::NonNull::dangling().as_ptr(), len: 0, bytes: 0 }
    }
    /// As `pooled`, with its `len` values cleared to zero in parallel.
    pub fn pooled_zeroed(len: usize) -> Self {
        use rayon::prelude::*;
        let b = Self::pooled(len);
        // SAFETY: `Buf::pooled` gave `b.ptr`, non-null and aligned to 4,096 bytes. It is valid for
        // `len * size_of::<T>()` bytes, and `bytes_of` kept that count within `isize::MAX`. These bytes are
        // initialised, as `pooled` gives initialised memory. `b` owns the memory alone, and no other
        // reference into it is live.
        unsafe { core::slice::from_raw_parts_mut(b.ptr as *mut u8, len * size_of::<T>()) }
            .par_chunks_mut(1 << 18)
            .for_each(|c| c.fill(0));
        b
    }
}
impl<T: Copy> Buf<T> {
    /// The buffer's own pointer, valid for `len` values of `T`. Code that writes through a raw pointer takes
    /// it here, since a pointer from the slice of `Deref` may only read. A caller keeps each access in bounds
    /// and within the life of this `Buf`. A write through it must not meet a live reference into the buffer
    /// or an access on another thread. What it writes must leave every byte initialised, since the arena
    /// hands the memory to later users.
    pub fn ptr(&self) -> *mut T {
        self.ptr
    }
}
impl<T: Copy> Drop for Buf<T> {
    fn drop(&mut self) {
        if self.bytes > 0 {
            // SAFETY: the pair came from `arena::take` or `arena::fresh`, and nothing uses the memory after
            // the buffer.
            unsafe { arena::give(self.ptr as *mut u8, self.bytes) }
        }
    }
}
impl<T: Copy> core::ops::Deref for Buf<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        // SAFETY: `ptr` is aligned and valid for `len` initialised values of `T`, or dangling with `len`
        // zero. `bytes_of` kept their size within `isize::MAX`. The `Buf` owns the memory, and the slice
        // borrows the `Buf`. The doc of `ptr` bars a write through the raw pointer while this slice lives.
        unsafe { core::slice::from_raw_parts(self.ptr, self.len) }
    }
}
impl<T: Copy> core::ops::DerefMut for Buf<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: as in `deref`, and the slice borrows the `Buf` mutably, so it is the only reference.
        unsafe { core::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One test, since all buffers of the process share the arena. Where the system refuses the arena its space,
    /// each buffer has a mapping of its own, and no memory is used again.
    #[test]
    fn memory_is_aligned_used_again_and_cleared_on_request() {
        let (small, large) = (1000, 1 << 18);
        for len in [small, large] {
            let mut first = Buf::<u64>::pooled(len);
            let (at, alone) = (first.ptr(), !arena::stands());
            assert!(first.len() == len && (at as usize).is_multiple_of(4096));
            first.fill(7);
            let beside = Buf::<u64>::pooled(len);
            assert!((beside.ptr() as usize).abs_diff(at as usize) >= 8 * len);
            drop(first);
            let again = Buf::<u64>::pooled(len);
            assert!(alone || again.ptr() == at && again.iter().all(|x| *x == 7));
            drop(again);
            let cleared = Buf::<u64>::pooled_zeroed(len);
            assert!((alone || cleared.ptr() == at) && cleared.iter().all(|x| *x == 0));
            assert!(Buf::<u64>::zeroed(len).iter().all(|x| *x == 0));
            drop((cleared, beside));
            assert!(alone || Buf::<u64>::pooled(2 * len + 512).ptr() == at, "free neighbours join");
        }
        assert!(Buf::<u64>::none().is_empty());
    }
    #[test]
    #[should_panic(expected = "larger than the address space")]
    fn a_length_that_wraps_is_refused() {
        Buf::<u64>::pooled(usize::MAX / 4);
    }
}
