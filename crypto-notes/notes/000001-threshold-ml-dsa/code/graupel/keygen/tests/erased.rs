//! An uploader erases the key of its errors once it has drawn them. The test reads the memory of its own process.
#![cfg(target_os = "linux")]
mod common;

use common::{committee, identity};
use graupel_keygen::engine::Plain;
use graupel_keygen::rounds::UPLOAD;
use graupel_keygen::{Coordinator, Party, Step, reference_string};
use harness::seed::Seeds;
use moulin_mpc::hash::prf;
use moulin_mpc::labels;
use moulin_mpc::task::Task;
use std::os::unix::fs::FileExt;

/// Whether writable memory holds the bytes whose complement this is, so that the value sought is no copy.
fn in_memory(turned: &[u8; 64]) -> bool {
    let (memory, mut room) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; 1 << 20]);
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    maps.lines().filter(|line| line.contains(" rw")).any(|line| {
        let (from, to) = line.split(' ').next().unwrap().split_once('-').unwrap();
        let [from, to] = [from, to].map(|x| u64::from_str_radix(x, 16).unwrap());
        (from..to).step_by((1 << 20) - 64).any(|at| {
            let read = memory.read_at(&mut room[..(to - at).min(1 << 20) as usize], at).unwrap_or(0);
            let found = room[..read]
                .windows(64)
                .any(|x| x[0] == !turned[0] && x.iter().zip(turned).all(|(a, b)| *a == !b));
            room.fill(0);
            found
        })
    })
}

#[test]
fn the_dither_key_ends_with_the_upload() {
    let seeds = Seeds::Fixed("vectors");
    let (told, fresh) = (committee(seeds, 2, 2), |i| seeds.get::<64>("fresh", i, 0));
    let crs = reference_string(&told);
    let (mut coordinator, task) = Coordinator::<Plain>::start(&told).unwrap();
    let start = |i| Party::<Plain>::start(&crs, &identity(seeds, i), &told, &[], &task, &fresh(i)).unwrap();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..2).map(start).unzip();
    let mut turned = [0; 64];
    for round in 0..UPLOAD {
        for place in coordinator.owing() {
            coordinator.take(place, &messages[place]).unwrap();
        }
        let replies = coordinator.close(&crs).unwrap();
        if round == 0 {
            let sid = Task::read(*b"graupel1", &task).unwrap().sid(&replies.common);
            let key = || prf(&identity(seeds, 0).lasting[..], labels::COINS, &[&fresh(0), &sid, b"dither"]);
            turned = ct::wiping::<{ 1 << 16 }, _>(|| key().bytes::<64>().map(|x| !x));
        }
        if round == UPLOAD - 1 {
            assert!(in_memory(&turned), "the control is found");
        }
        for place in 0..2 {
            messages[place] = match parties[place].round(&crs, &replies.to(place)).unwrap() {
                Step::Send(message) => message,
                _ => Vec::new(),
            };
        }
    }
    assert!(!in_memory(&turned));
}
