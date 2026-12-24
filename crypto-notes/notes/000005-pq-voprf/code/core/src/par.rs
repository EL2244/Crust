//! Independent jobs, run one after the other.

/// Jobs with results of type T that are collected in an A. A result must not depend on what earlier jobs
/// left in the scratch space S.
pub trait Job<S, T, A> {
    fn scratch(&self) -> S;
    fn run(&self, s: &mut S, i: usize) -> T;
    fn put(&self, acc: &mut A, i: usize, x: T);
}

/// Runs jobs 0..n and puts their results in this order.
pub fn each<S, T, A, J: Job<S, T, A>>(job: &J, n: usize, acc: &mut A) {
    let mut s = job.scratch();
    let mut i = 0;
    while i < n {
        let x = job.run(&mut s, i);
        job.put(acc, i, x);
        i += 1;
    }
}

/// Jobs that may find a T.
pub trait Search<T> {
    fn find(&self, i: usize) -> Option<T>;
}

/// The result of the first job in 0..n that has one.
pub fn first<T, J: Search<T>>(job: &J, n: usize) -> Option<T> {
    let mut r = None;
    let mut i = 0;
    while i < n {
        match job.find(i) {
            Some(x) => {
                r = Some(x);
                i = n;
            }
            None => i += 1,
        }
    }
    r
}
