//! A seed that outlives its batch, on the variant with tags under link keys. There a copy beside one corrupt party
//! lies within the budget at 3 of 3, so the key is safe under all rules.
use attacks_gyre::outcome::{dropped_on, line, under};
use attacks_gyre::switch::Switch;
use attacks_gyre::variant as gyre;
use gyre::deal::PARCEL_HEAD;
use gyre::desk::Side;
use gyre::hash;
use gyre::transport::SEAL_BYTES;
use tape::{begin, from_seeds, own_seeds, second_start};

mod tape;

/// Party 1 is copied after its hello. One process joins a batch that the coordinator ends by votes, and the other
/// joins a batch that signs, beside the corrupt party 3.
fn two_batches() -> String {
    let (mut world, record, sharing, task, processes) = begin(3, 3, 1, &[3], "two batches");
    let mut again = world.join_all(&record, &task);
    again[0] = world.copy(&processes[0]);
    let mut failed = Side::open(&mut world, &task, processes).unwrap();
    let votes = failed.vote(&mut world);
    let mut seeds = failed.disclose(&mut world, &votes)[..1].to_vec();
    let mut side = Side::open(&mut world, &task, again).unwrap();
    let session = side.batch.shape.session;
    let name = hash::key_name(&hash::dealt_key(&seeds[0].1, &session, 1, 2), &session, 1, 2);
    if side.batch.parcel(1, 2)[SEAL_BYTES..PARCEL_HEAD] != name {
        return world.outcome("the seed that was shown does not give the other dealing");
    }
    seeds.extend(own_seeds(&world, &mut side, &[3]));
    assert_eq!(side.lock(&mut world), 3);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    from_seeds(&world, &sharing.key, &side, &shown, &seeds)
}

#[test]
fn a_seed_that_outlives_its_batch() {
    dropped_on(
        "products",
        "session-seed",
        &[Switch::LinkTags],
        &[Switch::SessionSeed],
        "forgery",
        two_batches,
    );
}

/// A repeated draw gives the process that a copy after the hello gives. In the same batch it gives the key under the
/// tags of the specification, and nothing under link keys.
#[test]
fn a_second_process_in_the_same_batch() {
    let play = |tags| under(&[(Switch::LinkTags, tags)], || second_start(3, 3, 1, 1, true));
    let (batch, links) = (play(0), play(1));
    line("products", "session-seed kept, same batch", &format!("batch tags: {batch} | link tags: {links}"));
    assert!(batch.starts_with("forgery") && !links.starts_with("forgery"));
}
