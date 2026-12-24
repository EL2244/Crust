//! Parallel passes on the current rayon pool, and pooled buffers, which repeated proofs reuse without
//! faulting their pages in again.

use crate::boolean::simd::Buf;
use crate::boolean::simd::E8;

/// The number of threads of the pool that runs the passes.
pub fn threads() -> usize {
    rayon::current_num_threads()
}
/// Runs f(k) for each k below n: on the pool if big is set and n > 1, else in order on this thread. A panic
/// in f reaches the caller.
pub fn run(n: usize, big: bool, f: &(dyn Fn(usize) + Sync)) {
    use rayon::prelude::*;
    if big && n > 1 { (0..n).into_par_iter().for_each(f) } else { (0..n).for_each(f) }
}
/// The values f(k) for k below n, computed as run computes them.
pub fn map<T: Send, F: Fn(usize) -> T + Sync>(n: usize, big: bool, f: F) -> Vec<T> {
    use rayon::prelude::*;
    if big && n > 1 { (0..n).into_par_iter().map(&f).collect() } else { (0..n).map(f).collect() }
}

/// A pooled buffer of E8 values. Its contents are unspecified until they are written.
pub struct Scratch(Buf<E8>);
impl Scratch {
    /// A buffer of len values from the process-wide pool.
    pub fn new(len: usize) -> Scratch {
        Scratch(Buf::pooled(len))
    }
    /// The buffer's own pointer, through which writes are allowed. A caller keeps each access in bounds and
    /// inside the buffer's life, and keeps two accesses to one place apart when either of them writes.
    pub(crate) fn ptr(&self) -> *mut E8 {
        self.0.ptr()
    }
}
impl core::ops::Deref for Scratch {
    type Target = [E8];
    fn deref(&self) -> &[E8] {
        &self.0
    }
}
impl core::ops::DerefMut for Scratch {
    fn deref_mut(&mut self) -> &mut [E8] {
        &mut self.0
    }
}
