//! Runs the verifier's independent jobs. The default build, which the proofs read, runs them in turn: `spread` is a
//! loop, and `both` is two checks that each run to their end. So a refused object can cost as much as an accepted one.
//! With feature threads a caller's runner decides where the jobs run. A runner in safe Rust cannot turn a verdict:
//! the crate tests what `map` and `both` give back, and runs the jobs that are missing. If both checks refuse, the
//! runner picks which refusal is named.
use crate::Res;
#[cfg(feature = "threads")]
use alloc::vec::Vec;

/// `spread!(run, jobs, |i| value)` lists the values for each i below jobs. The value holds no `?` and no return.
#[cfg(feature = "threads")]
macro_rules! spread {
    ($run:expr, $jobs:expr, |$i:ident| $value:expr) => {
        $crate::run::Runner::map($run, $jobs, |$i| $value)
    };
}
#[cfg(not(feature = "threads"))]
macro_rules! spread {
    ($run:expr, $jobs:expr, |$i:ident| $value:expr) => {{
        let mut all = alloc::vec::Vec::new();
        for $i in 0..$jobs {
            all.push($value)
        }
        all
    }};
}
/// `both!(run, a, b)` gives the values of two checks that share nothing. Neither holds `?` or a return.
#[cfg(feature = "threads")]
macro_rules! both {
    ($run:expr, $a:expr, $b:expr) => {
        $crate::run::Runner::both($run, || $a, || $b)
    };
}
#[cfg(not(feature = "threads"))]
macro_rules! both {
    ($run:expr, $a:expr, $b:expr) => {
        $crate::run::paired($a, $b)
    };
}
/// Both values, or the first refusal.
#[cfg(not(feature = "threads"))]
pub(crate) fn paired<A, B>(a: Res<A>, b: Res<B>) -> Res<(A, B)> {
    Ok((a?, b?))
}

/// A caller's way to run independent jobs. The methods exist with feature threads alone, and without it each job
/// runs on the caller's thread.
pub trait Runner: Sync {
    /// Computes `f(i)` for each `i` below `jobs` and returns the values in order of `i`.
    /// The crate checks that order, so a runner decides only where each job runs.
    #[cfg(feature = "threads")]
    fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        (0..jobs).map(f).collect()
    }
    /// Runs two checks that share nothing and returns both values.
    /// On one thread, a refusal by the first check saves the work of the second.
    #[cfg(feature = "threads")]
    fn both<A: Send, B: Send>(
        &self,
        a: impl FnOnce() -> Res<A> + Send,
        b: impl FnOnce() -> Res<B> + Send,
    ) -> Res<(A, B)> {
        Ok((a()?, b()?))
    }
    /// Returns the count of threads that share the jobs.
    /// The crate cuts work finer for more threads, and no value depends on the count.
    #[cfg(feature = "threads")]
    fn threads(&self) -> usize {
        1
    }
}
/// A runner that runs every job on the caller's thread.
pub struct Serial;
impl Runner for Serial {}
/// A check that a runner may run, and what it gave.
#[cfg(feature = "threads")]
struct Job<F, T> {
    due: Option<F>,
    gave: Option<Res<T>>,
}
#[cfg(feature = "threads")]
impl<F: FnOnce() -> Res<T>, T> Job<F, T> {
    fn new(check: F) -> Self {
        Self { due: Some(check), gave: None }
    }
    fn refusal(&self) -> Option<crate::Refusal> {
        self.gave.as_ref()?.as_ref().err().copied()
    }
    /// Runs the check if it is still due, and gives its verdict.
    fn run(&mut self) -> Res<()> {
        if let Some(check) = self.due.take() {
            self.gave = Some(check())
        }
        self.refusal().map_or(Ok(()), Err)
    }
    /// What the check gives. It panics if the check panicked before and the runner caught that.
    fn end(mut self) -> Res<T> {
        self.run()?;
        self.gave.expect("a check that began has ended")
    }
}
/// A caller's runner whose answers the crate checks.
/// If a list does not hold each job's value in its place, the jobs run again on this thread.
pub(crate) struct Checked<'a, R>(
    /// The caller's runner.
    #[cfg_attr(not(feature = "threads"), expect(dead_code, reason = "the loops call no runner"))]
    pub &'a R,
);
impl<R: Runner> Runner for Checked<'_, R> {
    #[cfg(feature = "threads")]
    fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        // Each value carries its index, so a misplaced value shows. An index from `jobs` on never reaches `f`.
        let tagged = self.0.map(jobs, |i| (i < jobs).then(|| (i, f(i))));
        let placed = |(at, x): (usize, &Option<(usize, T)>)| x.as_ref().is_some_and(|x| x.0 == at);
        if tagged.len() == jobs && tagged.iter().enumerate().all(placed) {
            tagged.into_iter().flatten().map(|x| x.1).collect()
        } else {
            Serial.map(jobs, f)
        }
    }
    #[cfg(feature = "threads")]
    fn both<A: Send, B: Send>(
        &self,
        a: impl FnOnce() -> Res<A> + Send,
        b: impl FnOnce() -> Res<B> + Send,
    ) -> Res<(A, B)> {
        let (mut a, mut b) = (Job::new(a), Job::new(b));
        let named = self.0.both(|| a.run(), || b.run()).err();
        // A refusal counts only if one of the checks gave it.
        match named {
            Some(refusal) if named == a.refusal() || named == b.refusal() => Err(refusal),
            _ => Ok((a.end()?, b.end()?)),
        }
    }
    #[cfg(feature = "threads")]
    fn threads(&self) -> usize {
        // The count is held to 1 to 256, so a runner's answer cannot make the cut of work empty or huge.
        self.0.threads().clamp(1, 256)
    }
}
