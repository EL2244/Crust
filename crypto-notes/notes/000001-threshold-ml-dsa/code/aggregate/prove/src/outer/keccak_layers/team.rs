//! The passes of the Keccak layers on the thread pool. with(max, f) runs f inside the pool with the width of its passes
//! set to at most max + 1; map, map_chunks and fill hand the tasks of a pass out one by one and return when every task
//! is done.
use rayon::prelude::*;
use std::cell::Cell;

thread_local! {
    /// The width of the passes that with set on this thread, or 0 outside with.
    static WIDTH: Cell<usize> = const { Cell::new(0) };
}
/// Runs f with passes cut for at most max + 1 threads, and at most the pool's.
pub fn with<R: Send>(max: usize, f: impl FnOnce() -> R + Send) -> R {
    let th = rayon::current_num_threads().min(max.saturating_add(1));
    /// Sets the width back when dropped, also on unwind.
    struct Back(usize);
    impl Drop for Back {
        fn drop(&mut self) {
            WIDTH.set(self.0)
        }
    }
    if th == 1 || rayon::current_thread_index().is_some() {
        let _back = Back(WIDTH.replace(th));
        return f();
    }
    rayon::scope(|_| {
        let _back = Back(WIDTH.replace(th));
        f()
    })
}
/// The values task(0) to task(n - 1), computed in parallel.
pub fn map<T: Send>(n: usize, task: impl Fn(usize) -> T + Sync) -> Vec<T> {
    (0..n).into_par_iter().with_max_len(1).map(&task).collect()
}
/// Calls f(c, part) for each part of v of the given length, the last maybe shorter, and returns the results in order.
pub fn map_chunks<T: Send, R: Send>(
    v: &mut [T],
    chunk: usize,
    f: impl Fn(usize, &mut [T]) -> R + Sync,
) -> Vec<R> {
    v.par_chunks_mut(chunk.max(1)).enumerate().with_max_len(1).map(|(c, part)| f(c, part)).collect()
}
/// Sets `v[k]` = f(k) for every k, in tasks of the given number of entries.
pub fn fill<T: Send>(v: &mut [T], chunk: usize, f: impl Fn(usize) -> T + Sync) {
    let chunk = chunk.max(1);
    map_chunks(v, chunk, |c, o| {
        for (k, x) in o.iter_mut().enumerate() {
            *x = f(c * chunk + k)
        }
    });
}
/// The number of threads that a pass is cut for: with's, or the pool's.
pub fn width() -> usize {
    match WIDTH.get() {
        0 => rayon::current_num_threads(),
        w => w,
    }
}
