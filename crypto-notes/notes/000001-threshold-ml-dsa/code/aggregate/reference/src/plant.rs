//! For tests: words that take the place of a transcript's draws, and a record of what a run draws and reaches.
use std::cell::RefCell;

/// The record of a run.
#[derive(Default)]
pub struct Record {
    given: Vec<u64>,
    /// The words drawn, in order.
    pub drawn: Vec<u64>,
    reached: Vec<(&'static str, usize)>,
}

impl Record {
    /// The count of words drawn before each arrival at this test.
    pub fn before(&self, test: &str) -> Vec<usize> {
        self.reached.iter().filter(|x| x.0 == test).map(|x| x.1).collect()
    }
}

thread_local!(static NOW: RefCell<Record> = RefCell::default());

/// The given word at this place of the run's draws, or else the drawn one.
pub fn word(drawn: u64) -> u64 {
    NOW.with_borrow_mut(|r| {
        let w = r.given.get(r.drawn.len()).copied().unwrap_or(drawn);
        r.drawn.push(w);
        w
    })
}

/// Notes the arrival at a test.
pub fn reached(test: &'static str) {
    NOW.with_borrow_mut(|r| r.reached.push((test, r.drawn.len())))
}

/// Runs f with these words as its first draws. The states of its transcripts do not read them.
pub fn under<T>(given: &[u64], f: impl FnOnce() -> T) -> (T, Record) {
    NOW.set(Record { given: given.to_vec(), ..Record::default() });
    (f(), NOW.take())
}
