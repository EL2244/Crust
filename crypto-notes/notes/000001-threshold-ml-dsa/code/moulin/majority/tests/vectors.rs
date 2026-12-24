//! Whole runs from fixed seeds, pinned by digests of all messages.
#![allow(clippy::result_large_err)]
mod common;
use common::run::{World, framed};
use harness::seed::Seeds;
use harness::{Meter, Vectors, stock};
use moulin_majority::committee::{Shared, Task};
use moulin_majority::group::Kind;
use moulin_majority::sealed::Source;

fn phase<T>(vectors: &mut Vectors, name: &str, run: impl FnOnce(&mut Meter) -> T) -> T {
    let mut meter = Meter::new(8).with_transcript();
    let out = run(&mut meter);
    vectors.bytes(&format!("{name} transcript"), &meter.transcript());
    out
}

fn batch(vectors: &mut Vectors, name: &str, world: &mut World, on: &Shared, first: usize, task: Task) {
    vectors.bytes(&format!("{name} task"), &task.write());
    let mut batch = phase(vectors, name, |meter| world.prepare(meter, on, first, task.clone())).ok().unwrap();
    let numbers = batch.left();
    let sign = |meter: &mut Meter| {
        world.sign(meter, &mut batch, first, &task, &numbers, &framed(b"context", b"message"))
    };
    let signatures = phase(vectors, &format!("{name} online"), sign).ok().unwrap();
    vectors.text(&format!("{name} signatures"), &signatures.len().to_string());
    stock::assert_verifies(on.key.bytes(), b"context", b"message", &signatures[0]);
    vectors.bytes(&format!("{name} first signature"), &signatures[0]);
}

/// The draws of the plain batch at machine 0 and of the resharing at machine 5, in a period whose eight bytes differ.
fn draws(vectors: &mut Vectors, world: &World, keys: [&[u8]; 2]) {
    let seats = [("plain", Kind::Plain, "prepare", 0, 2), ("reshare", Kind::Reshare, "reshare", 5, 12)];
    for ((name, kind, purpose, machine, count), key) in seats.into_iter().zip(keys) {
        let hedge = world.nodes[machine].hedge[..].try_into().unwrap();
        let source = Source::new(&world.seeds.get(purpose, machine, count), hedge, 0x0807_0605_0403_0201);
        vectors.bytes(&format!("{name} draw in a later period"), &source.draw(kind, machine == 5, key));
    }
}

fn runs(file: &str, mut world: World) {
    let head = "Runs of support/run.rs on Seeds::Fixed(\"vectors\"): a key at 3 of 5, a plain and a packed batch of four\nattempts, each spent in one online phase, and a resharing to 3 of 3. A transcript is harness::Meter's digest.";
    let mut vectors = Vectors::open(format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR")), head);
    let (old, new) = (world.committee(3, 0, 5), world.committee(3, 5, 3));
    vectors.bytes("committee hash", &old.hash());
    let shared = phase(&mut vectors, "keygen", |meter| world.keygen(meter, &old, 0)).ok().unwrap();
    vectors.bytes("public key", shared.key.bytes());
    vectors.bytes("name", &shared.name);
    vectors.digest("share 1", &world.nodes[0].share.as_ref().unwrap().write());
    batch(&mut vectors, "plain", &mut world, &shared, 0, Task::batch(&shared, &[1, 3, 4], 4, 0, 0).unwrap());
    batch(
        &mut vectors,
        "packed",
        &mut world,
        &shared,
        0,
        Task::batch(&shared, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap(),
    );
    let moved = phase(&mut vectors, "reshare", |meter| world.reshare(meter, &shared, 0, &[2, 4, 5], &new, 5))
        .ok()
        .unwrap();
    vectors.bytes("new name", &moved.name);
    vectors.digest("new share 1", &world.nodes[5].share.as_ref().unwrap().write());
    if world.sealed {
        draws(&mut vectors, &world, [old.key(1), new.key(1)]);
    }
    vectors.finish();
}

/// The form of the Lean model.
#[test]
fn runs_from_fixed_seeds_repeat() {
    runs("runs.txt", World::unsealed(8, Seeds::Fixed("vectors")));
}

#[test]
fn sealed_runs_from_fixed_seeds_repeat() {
    runs("sealed.txt", World::new(8, Seeds::Fixed("vectors")));
}
