//! Deals and checks for the tests and the examples. Pools and runs are those of glaze-joined's tests.
#[path = "../../../joined/tests/common/bound.rs"]
pub mod bound;
#[path = "../../../joined/tests/common/keys.rs"]
pub mod keys;
#[path = "../../../joined/tests/common/pool.rs"]
pub mod pool;
#[path = "../../../joined/tests/common/run.rs"]
pub mod run;

use glaze::centred::Passed;
use glaze_groups::class::Class;
use glaze_groups::deal::Deal;
use glaze_groups::rests::{self, Pass, Table};
use glaze_groups::store::{Record, Store};
use glaze_joined::form::Form;
use glaze_joined::keys::{Group, Key, List};
use glaze_joined::sign::Signer;
use harness::seed::Seeds;
pub use keys::REDUCED;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// The row of the short runs: 7 of 10.
pub const SMALL: u8 = 148;

pub fn class(rows: &[u8], sets: &[u32]) -> Class {
    class_in(Form::PLAIN, rows, sets)
}

/// The same in a form.
pub fn class_in(form: Form, rows: &[u8], sets: &[u32]) -> Class {
    Class::of(&List::formed(form, rows, sets).expect("a list")).expect("a class")
}

/// The check on each step-th job of a party, on some threads: the passes, or None if one fails.
pub fn check(
    class: &Class,
    table: &Table,
    i: usize,
    depth: usize,
    step: usize,
    threads: usize,
) -> Option<Vec<Pass>> {
    let (jobs, next, seen) = (rests::jobs(class, i, depth), AtomicUsize::new(0), Mutex::new(Vec::new()));
    let from = (i * 37 + step / 2) % step;
    let work = || loop {
        let Some(&job) = jobs.get(from + step * next.fetch_add(1, Ordering::Relaxed)) else { return true };
        let made = table.check(job);
        assert!(made != Err(rests::Fail::Memory), "no memory for a job");
        let Ok(pass) = made else { return false };
        seen.lock().expect("a lock").push(pass);
    };
    let passed = std::thread::scope(|s| {
        let start =
            |_| std::thread::Builder::new().stack_size(1 << 22).spawn_scoped(s, work).expect("a thread");
        let running: Vec<_> = (0..threads).map(start).collect();
        running.into_iter().all(|t| t.join().expect("a worker ends"))
    });
    passed.then(|| seen.into_inner().expect("a lock"))
}

/// The stores of a deal whose rests were not all checked here: only the keys that are formed meet the check.
pub fn unchecked(deal: Deal) -> Vec<Store> {
    deal.unchecked().expect("stores")
}

pub fn count(passes: &[Pass]) -> u64 {
    passes.iter().map(Pass::count).sum()
}

/// The first deal under the matrix of the file REDUCED that passes on all its sets.
pub fn dealt(class: &Class, seeds: Seeds) -> Vec<Store> {
    let deal = |s| {
        let deal = Deal::under(class, &[5; 64], &seeds.get("deal", 0, s), [1; 32])?;
        let each = |i| check(class, &deal.table(i).ok()?, i, 1, 1, 4);
        let passed: Option<Vec<Vec<Pass>>> = (0..class.n()).map(each).collect();
        deal.finish(&passed?.concat())
    };
    (0..4).find_map(deal).expect("a key passes its check")
}

/// A pass that was not run.
pub fn assumed(record: &Record, row: u8, file: &[u8]) -> Passed {
    let (listed, bd) = (record.class().list().row(row), glaze::centred::digest(&record.public().rho, file));
    Passed { row, bd: glaze_joined::install::kept_digest(&listed.expect("a row"), &bd), pd: [0; 64] }
}

/// The group at a row under the file REDUCED, on a pass that was not run.
pub fn group(record: &Record, row: u8) -> Group {
    record.group(row, REDUCED, Some(assumed(record, row, REDUCED))).expect("a group").0
}

pub fn keys(stores: &[Store], row: u8, set: &[usize]) -> Vec<Key> {
    set.iter().map(|&i| stores[i].drawn().expect("a table").key(row, set).expect("a key")).collect()
}

/// One signer for each number up to the greatest of the set. Those outside the set hold nothing.
#[allow(clippy::vec_box)]
pub fn seated(group: &Arc<Group>, keys: Vec<Key>, ready: Vec<Box<glaze_joined::pool::Ready>>) -> Vec<Signer> {
    let set = keys[0].set.clone();
    let mut inside = run::signers(group, keys, ready).into_iter();
    let seat =
        |i| if set.contains(&i) { inside.next() } else { Some(Signer::new(group.clone(), Key::empty(i))) };
    (0..set[set.len() - 1] + 1).map(seat).collect::<Option<_>>().expect("signers")
}
