//! Parallel loops. The variable THREADS gives the number of threads, one if it is not set.
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::{Condvar, Mutex, OnceLock};

/// The values that searches tried, the mean of that number, and their time in nanoseconds.
pub static SEARCH: [AtomicU64; 3] = [const { AtomicU64::new(0) }; 3];
/// Runs a search from start on for a value that is found once in mean tries. It is timed apart, so that its luck can be taken out.
pub fn search(start: u64, mean: u64, f: impl FnOnce() -> Option<u64>) -> Option<u64> {
    let t = std::time::Instant::now();
    let r = f();
    for (s, x) in SEARCH.iter().zip([r.map_or(0, |x| x - start + 1), mean, t.elapsed().as_nanos() as u64]) {
        s.fetch_add(x, SeqCst);
    }
    r
}

type Job = &'static (dyn Fn() + Sync);
struct Pool {
    threads: usize,
    /// set while a loop has the workers
    busy: AtomicBool,
    /// the number of the job, the job, and the workers still on it
    state: Mutex<(usize, Option<Job>, usize)>,
    start: Condvar,
    end: Condvar,
}
fn pool() -> &'static Pool {
    static P: OnceLock<Pool> = OnceLock::new();
    P.get_or_init(|| {
        let threads = std::env::var("THREADS").map_or(1, |t| t.parse().unwrap()).max(1);
        for _ in 1..threads {
            let work = || {
                let (p, mut seen) = (pool(), 0);
                loop {
                    let s = p.start.wait_while(p.state.lock().unwrap(), |s| s.0 == seen).unwrap();
                    let job = s.1.unwrap();
                    seen = s.0;
                    drop(s);
                    job();
                    p.state.lock().unwrap().2 -= 1;
                    p.end.notify_one();
                }
            };
            std::thread::Builder::new().stack_size(16 << 20).spawn(work).unwrap();
        }
        Pool {
            threads,
            busy: AtomicBool::new(false),
            state: Mutex::new((0, None, 0)),
            start: Condvar::new(),
            end: Condvar::new(),
        }
    })
}
/// Calls f(scratch, i) for all i < n, in any order. Each thread makes its own scratch.
/// A loop that starts while another has the workers runs on its caller's thread alone.
#[inline(always)]
pub fn each_with<S>(n: usize, scratch: impl Fn() -> S + Sync, f: impl Fn(&mut S, usize) + Sync) {
    let p = pool();
    if p.threads == 1 || n < 2 || p.busy.swap(true, SeqCst) {
        let mut s = scratch();
        for i in 0..n {
            f(&mut s, i);
        }
        return;
    }
    let (next, panic) = (AtomicUsize::new(0), Mutex::new(None));
    let work = || {
        let mut s = None;
        loop {
            let i = next.fetch_add(1, SeqCst);
            if i >= n {
                return;
            }
            f(s.get_or_insert_with(&scratch), i);
        }
    };
    // a panic ends the loop, and is raised again once the workers are done
    let job = || {
        if let Err(e) = catch_unwind(AssertUnwindSafe(work)) {
            next.store(n, SeqCst);
            *panic.lock().unwrap() = Some(e);
        }
    };
    let job: &(dyn Fn() + Sync) = &job;
    {
        let mut s = p.state.lock().unwrap();
        // the workers are done with the job before this function returns
        *s = (s.0 + 1, Some(unsafe { std::mem::transmute::<&(dyn Fn() + Sync), Job>(job) }), p.threads - 1);
    }
    p.start.notify_all();
    job();
    drop(p.end.wait_while(p.state.lock().unwrap(), |s| s.2 > 0).unwrap());
    p.busy.store(false, SeqCst);
    if let Some(e) = panic.into_inner().unwrap() {
        resume_unwind(e)
    }
}
/// Calls f(i, piece i) for the pieces of v of the given size.
#[inline(always)]
pub fn pieces<T: Send>(v: &mut [T], size: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    pieces_with(v, size, || (), |_, i, p| f(i, p))
}
#[inline(always)]
pub fn pieces_with<T: Send, S>(
    v: &mut [T],
    size: usize,
    scratch: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize, &mut [T]) + Sync,
) {
    let (at, n) = (v.as_mut_ptr() as usize, v.len());
    // each index is handed out once, so the pieces do not overlap
    each_with(n.div_ceil(size), scratch, |s, i| {
        f(s, i, unsafe { std::slice::from_raw_parts_mut((at as *mut T).add(i * size), size.min(n - i * size)) })
    })
}
/// The values f(i) for i < n.
#[inline(always)]
pub fn map<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let mut v: Vec<Option<T>> = (0..n).map(|_| None).collect();
    pieces(&mut v, 1, |i, o| o[0] = Some(f(i)));
    v.into_iter().map(Option::unwrap).collect()
}
/// The values f(i, piece i) for the pieces of v of the given size.
#[inline(always)]
pub fn map_pieces<T: Send, R: Send>(v: &mut [T], size: usize, f: impl Fn(usize, &mut [T]) -> R + Sync) -> Vec<R> {
    let mut all: Vec<(&mut [T], Option<R>)> = v.chunks_mut(size).map(|p| (p, None)).collect();
    pieces(&mut all, 1, |i, o| o[0].1 = Some(f(i, o[0].0)));
    all.into_iter().map(|x| x.1.unwrap()).collect()
}
