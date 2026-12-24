//! Committees, stored keys, reports and tasks of the fuller library of majority Moulin. Honest bytes are read. No file
//! but the honest one gives a key.
#![no_main]
#![allow(dead_code)]
#[path = "../../moulin/majority-full/tests/support/mod.rs"]
mod support;

use moulin_majority_full::signer::{Committee, GroupKey, Report, Reported, Task};

type State = Committee;

/// Keeps the task of each run.
struct Tasks(Vec<Vec<u8>>);

impl support::Tap for Tasks {
    fn opened(&mut self, task: &[u8]) {
        self.0.push(task.to_vec());
    }
}

fn valid() -> (State, Vec<Vec<u8>>) {
    let (mut group, meter) = (support::Group::replayable(3, 5, "fuzz"), &mut harness::Meter::new(5));
    let key = group.key(meter);
    let mut all =
        Tasks(vec![key.committee().as_bytes().to_vec(), key.to_stored(), key.report().as_bytes().to_vec()]);
    group.preprocess(meter, &key, &[1, 2, 4, 5], 4, None, &mut all).unwrap();
    group.preprocess(meter, &key, &[1, 2, 3, 4, 5], 4, Some([2, 3]), &mut all).unwrap();
    (key.committee().clone(), all.0)
}

fn test(committee: &State, all: &[Vec<u8>], k: usize, b: Vec<u8>) {
    let (same, task, report) = (b == all[k], Task::received(b.clone()), Report::received(b.clone()));
    match k {
        0 => assert!(Committee::from_bytes(&b).is_ok() || !same),
        1 => assert_eq!(GroupKey::from_stored(&b).is_ok(), same),
        2 => assert!(
            Reported::on(committee, &report).is_some() <= report.name().is_some()
                && (report.name().is_some() || !same)
        ),
        _ => assert!(task.packing().is_some() <= task.asks().is_some() && (task.asks().is_some() || !same)),
    }
}

crates_fuzz::target!(valid, test);
