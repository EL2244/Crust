//! Typed scratch memory for Bottom's buffers, kept between calls so that pages are touched once.

use crate::boolean::simd::*;

// The small buffers that each thread keeps between calls. Their contents are unspecified.
thread_local! { static POOL: core::cell::RefCell<Vec<Buf<V>>> = const { core::cell::RefCell::new(Vec::new()) }; }
/// Buffers from this many vectors up come from the shared arena.
const BIG: usize = 1 << 14;
/// len values of plain data T, in a buffer of at least len * size_of::<T>() bytes aligned to 4,096 that holds
/// zeros or an earlier use's bytes. Deref relies on that, and new is its only constructor.
pub(crate) struct Scratch<T> {
    /// The buffer, which drop gives back.
    buf: Option<Buf<V>>,
    /// The values.
    len: usize,
    /// The type of the values.
    t: core::marker::PhantomData<T>,
}
impl<T: Pod> Scratch<T> {
    /// Room for len values. T is plain data, since a buffer holds any bytes, and the size is checked, so that
    /// it cannot wrap.
    pub(crate) fn new(len: usize) -> Scratch<T> {
        const { assert!(align_of::<T>() <= 4096, "Buf and the arena align to 4,096 bytes") };
        let bytes = len
            .checked_mul(size_of::<T>())
            .filter(|&b| b <= isize::MAX as usize)
            .expect("Scratch larger than the address space");
        let n = bytes.div_ceil(64);
        if n >= BIG {
            return Scratch { buf: Some(Buf::pooled(n)), len, t: Default::default() };
        }
        POOL.with_borrow_mut(|p| {
            let i = (0..p.len()).filter(|i| p[*i].len() >= n).min_by_key(|i| p[*i].len());
            Scratch {
                buf: Some(match i {
                    Some(i) if p[i].len() <= 8 * n.max(1 << 12) => p.swap_remove(i),
                    _ => Buf::zeroed(n.max(1 << 12)),
                }),
                len,
                t: Default::default(),
            }
        })
    }
}
impl<T> Scratch<T> {
    /// The buffer's own pointer as T. Writes through it are allowed, and it stays valid while references into
    /// the Scratch are made and dropped, unlike a pointer taken through DerefMut, which the next DerefMut
    /// invalidates. Callers keep Buf::ptr's contract: each access below len and only while this Scratch
    /// lives, and two accesses to one place kept apart when either writes.
    #[inline]
    pub(crate) fn ptr(&self) -> *mut T {
        self.buf.as_ref().unwrap().ptr() as *mut T
    }
}
impl<T> Drop for Scratch<T> {
    fn drop(&mut self) {
        let b = self.buf.take().unwrap();
        if b.len() < BIG {
            POOL.with_borrow_mut(|p| p.push(b))
        }
    }
}
impl<T> core::ops::Deref for Scratch<T> {
    type Target = [T];
    #[inline]
    fn deref(&self) -> &[T] {
        // SAFETY: new, the only constructor, made buf at least len * size_of::<T>() bytes, aligned to 4,096,
        // which is at least T's alignment, and initialised. T: Pod makes any such bytes valid values, and the
        // slice borrows self.
        unsafe { core::slice::from_raw_parts(self.buf.as_ref().unwrap().as_ptr() as *const T, self.len) }
    }
}
impl<T> core::ops::DerefMut for Scratch<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: as in deref, and the slice borrows self mutably, so it is the only reference.
        unsafe {
            core::slice::from_raw_parts_mut(self.buf.as_mut().unwrap().as_mut_ptr() as *mut T, self.len)
        }
    }
}
