//! Altered messages cause no panic and no false signature.
#[path = "../support/run.rs"]
mod run;

use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_helped::committee::batch;
use moulin_majority::key_file::{read_on, write};

#[global_allocator]
static WATCH: Watch = Watch;

/// Key generation at 2 of 3, resharing, a batch, and both kinds of online phase.
fn life(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let (mut world, message) = (run::World::new(6, seeds), run::framed(b"", b"m"));
    let (first, second) = (world.committee(2, 1, 0, 3), world.committee(2, 1, 3, 3));
    let shared = world.keygen_once(meter, &first, 0).map_err(|_| "key generation")?;
    let moved = world.reshare(meter, &shared, 0, &[1, 2], &second, 3).map_err(|_| "resharing")?;
    let task = batch(&moved, &[1, 2, 3], &[2, 3], 4, 0, 0).ok_or("task")?;
    let mut ready = world.prepare(meter, &moved, 3, &task).map_err(|_| "batch")?;
    let left = ready.batch().left();
    let four =
        world.sign_short(meter, &mut ready, 3, &task, &left[..2], &message).map_err(|_| "four rounds")?;
    let six = world.sign_long(meter, &mut ready, 3, &task, &left[2..], &message).map_err(|_| "six rounds")?;
    four.iter().chain(&six).for_each(|s| stock::assert_verifies(shared.key.bytes(), b"", b"m", s));
    Ok(())
}

#[test]
fn each_change_is_refused_or_borne() {
    campaign(|| Meter::new(6), life).assert_clean();
}

/// The key file of a fresh key in four rounds and in six.
fn filed(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let mut world = run::World::new(3, seeds);
    let committee = world.committee(2, 1, 0, 3);
    let shared = world.keygen(&mut Meter::new(3), &committee, 0).map_err(|_| "key generation")?;
    let task = batch(&shared, &[1, 2, 3], &[2, 3], 4, 0, 0).ok_or("task")?;
    let mut ready = world.prepare(&mut Meter::new(3), &shared, 0, &task).map_err(|_| "batch")?;
    let left = ready.batch().left();
    let (a, b) = left.split_at(2);
    let four =
        world.sign_file_short(meter, &mut ready, 0, &task, a, &shared, &[]).map_err(|_| "four rounds")?;
    let six = world.sign_file_long(meter, &mut ready, 0, &task, b, &shared, &[]).map_err(|_| "six rounds")?;
    let reads = |s: &Vec<u8>| read_on(&write(&shared, &[], s), committee.clone()).is_some();
    assert!(four.iter().chain(&six).all(reads), "a false key file");
    Ok(())
}

#[test]
fn each_change_on_a_key_file_is_refused_or_borne() {
    campaign(|| Meter::new(3), filed).assert_clean();
}

/// A packed batch at 2 of 5 whose signers are the last parties, and both kinds of online phase.
fn packed(meter: &mut Meter, seeds: Seeds) -> Result<(), &'static str> {
    let (mut world, message) = (run::World::new(5, seeds), run::framed(b"", b"m"));
    let committee = world.committee(2, 1, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).map_err(|_| "key generation")?;
    let task = batch(&shared, &[1, 2, 3, 4, 5], &[4, 5], 4, 2, 3).ok_or("task")?;
    let mut ready = world.prepare(meter, &shared, 0, &task).map_err(|_| "batch")?;
    let left = ready.batch().left();
    let four =
        world.sign_short(meter, &mut ready, 0, &task, &left[..2], &message).map_err(|_| "four rounds")?;
    let six = world.sign_long(meter, &mut ready, 0, &task, &left[2..], &message).map_err(|_| "six rounds")?;
    four.iter().chain(&six).for_each(|s| stock::assert_verifies(shared.key.bytes(), b"", b"m", s));
    Ok(())
}

#[test]
fn each_change_in_a_packed_batch_is_refused_or_borne() {
    campaign(|| Meter::new(5), packed).assert_clean();
}
