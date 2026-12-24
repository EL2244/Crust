//! Bytes of a false form that pass the outer tests.
#![allow(clippy::result_large_err)]
mod common;
use common::*;
use moulin_core::hash::{encode_owned, spans};
use moulin_core::secret::Secret;
use moulin_majority::Abort;
use moulin_majority::committee::{KEY, Share, Task};
use moulin_majority::sealed::{inner_task, sealed_task};

/// Each share is written anew, so its hash holds.
#[test]
fn a_stored_share_needs_an_index_of_its_committee_and_a_pair_key_for_each() {
    let (world, _) = keyed("forms", 3, 3);
    let stored = world.nodes[0].share.as_ref().unwrap().write();
    let reads = |index: u8, keys: usize| {
        let mut share = Share::read(&stored).unwrap();
        (share.index, share.pair_keys) = (index, Secret::new(vec![1; keys]));
        Share::read(&share.write()).is_some()
    };
    assert!(reads(1, 3 * KEY) && reads(3, 3 * KEY));
    assert!(!reads(0, 3 * KEY) && !reads(4, 3 * KEY));
    assert!(!reads(1, 3 * KEY - 1) && !reads(1, 3 * KEY + 1) && !reads(1, 0));
}

#[test]
fn a_batch_task_with_few_or_empty_parts_is_refused() {
    let (_, on) = keyed("forms", 3, 3);
    let parts = plain(&on, &[1, 2, 3]).parts;
    let reads = |parts: &[Vec<u8>]| Task::read_batch(&encode_owned(parts), &on).is_some();
    assert!(reads(&parts));
    assert!((0..parts.len()).all(|count| !reads(&parts[..count])));
    for n in 0..parts.len() {
        let mut emptied = parts.clone();
        emptied[n].clear();
        assert!(!reads(&emptied), "part {n}");
    }
}

#[test]
fn the_last_part_of_a_sealed_task_goes_whole() {
    let (_, on) = keyed("forms", 3, 3);
    let (task, sealed) = (plain(&on, &[1, 2, 3]).write(), sealed_task(plain(&on, &[1, 2, 3])).write());
    assert!(spans(&sealed, 8).is_some() && inner_task(&sealed) == Ok(&task[..]));
    assert_eq!(inner_task(&sealed[task.len()..]), Ok(&[][..]));
    assert_eq!(inner_task(&sealed[task.len() + 1..]), Err(Abort::Task));
    assert_eq!(inner_task(&task), Err(Abort::Task));
}
