//! Altered messages cause no panic and no false signature.
#![allow(clippy::result_large_err)]
mod common;
use common::opened;
use common::run::{World, framed};
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_majority::committee::Task;

#[global_allocator]
static WATCH: Watch = Watch;

fn keying(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let mut world = World::new(6, seeds);
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let shared = world.keygen(meter, &old, 0).map_err(|_| "key generation")?;
    world.reshare(meter, &shared, 0, &[1, 2, 3], &new, 3).map_err(|_| "resharing")?;
    // A change that is borne leaves all new parties with shares of the same secrets.
    let secrets = |from: usize| {
        let shares = Vec::from_iter((from..from + 3).map(|i| world.nodes[i].share.as_ref().unwrap()));
        let p = opened(&[1, 2, 3], 1, &Vec::from_iter(shares.iter().map(|share| &share.mod_p[..])));
        (p, opened(&[1, 2, 3], 1, &Vec::from_iter(shares.iter().map(|share| &share.mod_q[..]))))
    };
    assert!(secrets(0) == secrets(3));
    Ok(())
}

/// One batch of four attempts on n parties that packs k values, spent in one online phase. The key comes from a run off the meter.
fn signing(meter: &mut Meter, seeds: Seeds, n: usize, k: usize) -> Result<usize, &'static str> {
    let mut world = World::new(n, seeds);
    let committee = world.committee(3, 0, n);
    let shared = world.keygen(&mut Meter::new(n), &committee, 0).map_err(|_| "key generation")?;
    let task = Task::batch(&shared, &Vec::from_iter(1..=n as u8), 4, k, if k > 0 { 3 } else { 0 }).unwrap();
    let mut batch = world.prepare(meter, &shared, 0, task.clone()).map_err(|_| "batch")?;
    let numbers = batch.left();
    let signatures =
        world.sign(meter, &mut batch, 0, &task, &numbers, &framed(b"", b"m")).map_err(|_| "online phase")?;
    signatures.iter().for_each(|signature| stock::assert_verifies(shared.key.bytes(), b"", b"m", signature));
    Ok(signatures.len())
}

#[test]
fn key_generation_and_resharing_refuse_or_bear_each_change() {
    campaign(|| Meter::new(6), keying).assert_clean();
}

/// The campaign's honest run must reach round 6, so that its messages are altered too.
fn signing_campaign(n: usize, k: usize) {
    assert!(signing(&mut Meter::new(n), Seeds::Fixed("hostile/first"), n, k).unwrap() > 0);
    campaign(|| Meter::new(n), |meter, seeds| signing(meter, seeds, n, k)).assert_clean();
}

#[test]
fn plain_signing_refuses_or_bears_each_change() {
    signing_campaign(4, 0);
}

#[test]
fn packed_signing_refuses_or_bears_each_change() {
    signing_campaign(5, 2);
}
