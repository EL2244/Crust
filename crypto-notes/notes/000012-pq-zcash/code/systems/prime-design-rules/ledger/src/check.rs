//! Named checks. Every rule of the ledger passes through [`need`], so that a test can delete it by name.
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::fmt;

/// The name of the check that refused an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal(pub &'static str);

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(self.0)
    }
}

pub type Checked<T> = Result<T, Refusal>;

thread_local! {
    static DELETED: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
    static RECORDING: Cell<bool> = const { Cell::new(false) };
    static REACHED: RefCell<BTreeSet<&'static str>> = const { RefCell::new(BTreeSet::new()) };
}

/// Whether the check `name` is in force on this thread.
pub fn active(name: &'static str) -> bool {
    if RECORDING.get() {
        REACHED.with_borrow_mut(|r| r.insert(name));
    }
    DELETED.with_borrow(|d| !d.contains(&name))
}

/// Refuses under `name` unless `ok` holds or the check is deleted.
pub fn need(name: &'static str, ok: bool) -> Checked<()> {
    if RECORDING.get() {
        REACHED.with_borrow_mut(|r| r.insert(name));
    }
    if ok || !active(name) {
        Ok(())
    } else {
        Err(Refusal(name))
    }
}

/// Runs `f` with the named checks deleted on this thread.
pub fn without<T>(names: &[&'static str], f: impl FnOnce() -> T) -> T {
    let old = DELETED.replace(names.to_vec());
    let r = f();
    DELETED.set(old);
    r
}

/// Runs `f`, and gives the checks that it ran on this thread.
pub fn reached<T>(f: impl FnOnce() -> T) -> (T, BTreeSet<&'static str>) {
    RECORDING.set(true);
    let r = f();
    RECORDING.set(false);
    (r, REACHED.take())
}
