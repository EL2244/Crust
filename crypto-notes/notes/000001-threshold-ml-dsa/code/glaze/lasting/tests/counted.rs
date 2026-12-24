//! What the benchmarks count beside the meter's own rows: the last reply of a pool, writes and the memory of a pool.
#[allow(dead_code)]
mod common;
#[path = "support/held.rs"]
mod held;

use common::host::WRITES;
use common::keys::{Signing, Source};
use common::run::{Counts, Desk, cut};
use glaze_joined::form::Form as Kind;
use harness::meter::Meter;
use harness::meter::Phase::Online;
use harness::seed::Seeds;
use std::sync::atomic::Ordering::Relaxed;

/// One test alone, since the counts of writes and of freed bytes are those of the process.
#[test]
fn replies_writes_and_pools_are_counted() {
    assert_eq!(held::freed(|| drop(std::hint::black_box(vec![1u8; 40]))), 0);
    let (list, seeds) = (vec![1u8; 40], Seeds::Fixed("counted"));
    assert_eq!(held::freed(|| drop(list)), 40);
    let (group, mut hosts) = common::five(Kind::PLAIN, 5, 4, common::SMALL, 0);
    let (request, mut meter) = (common::request(&group, &hosts, 3, 2), Meter::new(5));
    meter.begin(Online);
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    let mut open = desk.open(&request, 0).expect("a start");
    desk.finish(&mut open).expect("a session");
    let (before, due) = (desk.meter.of(Online).clone(), open.waiting.clone().expect("a reply"));
    desk.settle(&mut open).expect("the last reply");
    let after = desk.meter.of(Online);
    assert_eq!((after.rounds, &after.sent), (before.rounds, &before.sent));
    assert!(
        (0..5).all(|i| !due[i].is_empty() && after.received[i] - before.received[i] == due[i].len() as u64)
    );
    assert!(held::freed(|| desk.hosts[0].signer.end()) > 0);
    assert_eq!(held::freed(|| desk.hosts[0].signer.end()), 0);
    // The count at a start, the marks at the early test and the marks at each Answer.
    let (writes, mut counts) = (WRITES.load(Relaxed), Counts::default());
    desk.first(&request, b"m", 1, 0, &mut counts).expect("a signature");
    assert_eq!(WRITES.load(Relaxed) - writes, 5 * (2 * counts.pools + counts.calls));
    // A message of another size than the one sent can reach a member with a first part or a second part of this size.
    let first = |bytes: &[u8]| cut(bytes, [1, 2]).map(|x| x.0.len());
    assert_eq!([first(&[1, 0, 0]), first(&[1, 0, 0, 0]), first(&[2, 0, 0, 0])], [Some(1), Some(2), Some(1)]);
    // These two seeds would deal one key.
    let equal = [Seeds::Fixed("counted"); 2];
    let keys = Signing::several(207, Kind::PLAIN, Source::Quick, &equal);
    assert_ne!(keys[0].group.public.pk, keys[1].group.public.pk);
}
