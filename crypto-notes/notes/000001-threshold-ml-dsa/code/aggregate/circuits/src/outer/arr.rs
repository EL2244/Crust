//! Array constructors for hot kernels.
//!
//! They do what core::array::from_fn and <[T; N]>::map do, but they are always inlined. The standard versions are not
//! marked inline, so a kernel in another code unit would call them once for each element of the array it builds. The
//! elements must be Copy: a panic in f then leaves nothing to drop.
/// As core::array::from_fn: element i is f(i), and f is called for i = 0, 1, ..., N - 1 in that order.
#[inline(always)]
pub fn from_fn<T: Copy, const N: usize, F: FnMut(usize) -> T>(mut f: F) -> [T; N] {
    let mut a = [const { core::mem::MaybeUninit::<T>::uninit() }; N];
    let mut i = 0;
    while i < N {
        a[i].write(f(i));
        i += 1;
    }
    // SAFETY: the loop has written every element, and [MaybeUninit<T>; N] has the size and alignment of [T; N].
    unsafe { core::mem::transmute_copy(&a) }
}

/// As <[T; N]>::map: element i is f(`a[i]`), and f is called in index order.
#[inline(always)]
pub fn map<T: Copy, U: Copy, const N: usize>(a: [T; N], mut f: impl FnMut(T) -> U) -> [U; N] {
    from_fn(|i| f(a[i]))
}
