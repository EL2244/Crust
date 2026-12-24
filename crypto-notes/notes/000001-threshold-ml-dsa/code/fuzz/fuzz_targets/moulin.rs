//! Committees, stored shares, tasks and key files of majority, helped and unaided Moulin. Honest bytes are
//! read; any value read writes the same bytes back. Stored shares get the matching hash.
#![no_main]
#![allow(dead_code)]
#[path = "../../moulin/helped/support/run.rs"]
mod helped_run;
#[path = "../../moulin/majority/support/run.rs"]
mod majority_run;
#[path = "../../moulin/unaided/tests/common/mod.rs"]
mod unaided_run;

use harness::Meter;
use harness::seed::Seeds;
use moulin_core::hash::hash;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::key_file;
use moulin_unaided::engine::Plain;
use {moulin_helped::committee as helped, moulin_unaided as unaided};

/// A sharing of majority Moulin with the next committee, one of helped Moulin, and a group of unaided Moulin.
type State = (Shared, Committee, Shared, unaided_run::Group);

fn valid() -> (State, Vec<Vec<u8>>) {
    let (seeds, meter) = (Seeds::Fixed("fuzz"), || Meter::new(10));
    let mut world = majority_run::World::new(10, seeds);
    let (old, new) = (world.committee(3, 0, 5), world.committee(3, 5, 5));
    let on = world.keygen(&mut meter(), &old, 0).ok().unwrap();
    let task = Task::batch(&on, &[1, 2, 3, 4], 8, 0, 0).unwrap();
    let mut batch = world.prepare(&mut meter(), &on, 0, task.clone()).ok().unwrap();
    let signed = world.sign_key_file(&mut meter(), &mut batch, 0, &task, (&on, &[])).ok().unwrap();
    let mut all =
        vec![old.bytes().to_vec(), world.nodes[0].share.as_ref().unwrap().write().to_vec(), task.write()];
    all.push(Task::batch(&on, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap().write());
    all.push(Task::reshare(&on, &[1, 2, 3], &new).unwrap().write());
    all.push(key_file::write(&on, &[], &signed[0]));

    let mut world = helped_run::World::new(5, seeds);
    let committee = world.committee(2, 1, 0, 5);
    let held = world.keygen(&mut meter(), &committee, 0).ok().unwrap();
    all.extend([committee.bytes().to_vec(), world.nodes[0].share.as_ref().unwrap().write().to_vec()]);
    all.push(helped::batch(&held, &[1, 2, 3, 4, 5], &[4, 5], 4, 2, 3).unwrap().write());

    let mut crs = unaided::Crs::new();
    let made =
        |n| unaided_run::keygen::<Plain>(&mut meter(), &mut crs, (2, 3), unaided_run::STANDARD, seeds, n);
    let group = unaided_run::lucky(made).unwrap();
    all.extend([group.committee.bytes().to_vec(), group.key.write(), group.shares[0].write().to_vec()]);
    all.push(group.marks[0].write(&group.identities[0]));
    ((on, new, held, group), all)
}

fn ended(label: &str, mut bytes: Vec<u8>) -> Vec<u8> {
    let end = bytes.len().saturating_sub(64);
    bytes.truncate(end);
    [&bytes[..], &hash(label, &[&bytes])].concat()
}

fn test((on, new, held, group): &State, all: &[Vec<u8>], k: usize, mut b: Vec<u8>) {
    let record = moulin_majority::suite::RECORD;
    // Bytes under a signature or a tag are read only if they are honest.
    let known = |b: &Vec<u8>| if all.contains(b) { b.clone() } else { Vec::new() };
    let again = match k {
        0 => Committee::read(&b).map(|x| x.bytes().to_vec()),
        1 | 7 => {
            b = ended(record, b);
            [Share::read, helped::read_share][k / 7](&b).map(|x| x.write().to_vec())
        }
        2 | 3 => Task::read_batch(&b, on).map(|x| x.write()),
        4 => Task::read_reshare(&b, on, new).map(|x| x.write()),
        5 => key_file::read(&b).map(|_| known(&b)),
        6 => helped::read(&b).map(|x| x.bytes().to_vec()),
        8 => helped::read_batch(&b, held).map(|x| x.write()),
        9 => unaided::Committee::read(&b).map(|x| x.bytes().to_vec()),
        10 => unaided::GroupKey::read(&b).map(|x| x.write()),
        11 => {
            b = ended(unaided::labels::STORED, b);
            unaided::Share::read(&group.committee, &b).map(|x| x.write().to_vec())
        }
        _ => unaided::Mark::read(&group.identities[0], &b).map(|_| known(&b)),
    };
    assert!(again.as_ref().is_none_or(|again| *again == b));
    assert!(again.is_some() || b != all[k]);
}

crates_fuzz::target!(valid, test);
