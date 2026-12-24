//! The runs of vectors.rs, wide runs, rare and failing paths, pinned by message for a second implementation
//! in ../reference.
#![allow(clippy::result_large_err)]
mod common;

use common::run::{World, framed};
use common::told;
use harness::seed::Seeds;
use harness::vectors::digest;
use harness::{Meter, Phase, Vectors, hex};
use moulin_majority::committee::{Shared, Task};
use std::sync::{Arc, Mutex};

/// The place of a byte, from the length of a message.
type Place = fn(usize) -> usize;

/// Runs a phase and pins its messages: one line for each step and direction, with machine, length and digest.
/// The message of machine lie.1 at step lie.0 has the low bit of one byte turned, whose place lie.2 gives from the length.
fn phase<T>(
    vectors: &mut Vectors,
    name: &str,
    lie: Option<(usize, usize, Place)>,
    run: impl FnOnce(&mut Meter) -> T,
) -> T {
    let (mut meter, seen) = (Meter::new(15), Arc::new(Mutex::new(Vec::<(String, String)>::new())));
    let (log, name, mut last, mut again) = (seen.clone(), name.to_string(), 0, 0);
    let dump = std::env::var("DUMP_MESSAGES").ok();
    meter.tamper(move |hop, mut message| {
        if let Some((_, _, place)) =
            lie.filter(|lie| hop.from_party && (lie.0, lie.1) == (hop.step, hop.party))
        {
            let at = place(message.len());
            message[at] ^= 1;
        }
        again += (hop.step < last) as usize;
        last = hop.step;
        let way = if hop.from_party { "up" } else { "down" };
        let line = format!("{name} run {again} step {} {way}", hop.step);
        if let Some(folder) = &dump {
            let file = format!("{folder}/{}-{}", line.replace(' ', "-"), hop.party);
            std::fs::write(file, &message).unwrap();
        }
        let entry = format!("{}:{}:{}", hop.party, message.len(), hex(&digest(&message)[..8]));
        let mut log = log.lock().unwrap();
        match log.last_mut() {
            Some(end) if end.0 == line => end.1 += &format!(" {entry}"),
            _ => log.push((line, entry)),
        }
        Some(message)
    });
    let out = run(&mut meter);
    seen.lock().unwrap().iter().for_each(|(line, entries)| vectors.text(line, entries));
    out
}

/// A batch and a phase on all its attempts, on the committee whose machines start at first.
fn batch(vectors: &mut Vectors, name: &str, world: &mut World, (on, first): (&Shared, usize), task: Task) {
    let mut batch =
        phase(vectors, name, None, |meter| world.prepare(meter, on, first, task.clone())).ok().unwrap();
    let (numbers, message) = (batch.left(), framed(b"context", b"message"));
    let sign = |meter: &mut Meter| world.sign(meter, &mut batch, first, &task, &numbers, &message);
    let signatures = phase(vectors, &format!("{name} online"), None, sign).ok().unwrap();
    signatures.iter().for_each(|signature| vectors.digest(&format!("{name} signature"), signature));
}

/// Rare and failing paths. The two numbers of runs give a refused key and a void attempt.
fn extra(vectors: &mut Vectors, mut world: World, [refused, void]: [u64; 2]) {
    let committee = world.committee(3, 0, 8);
    world.count = refused - 1;
    let shared =
        phase(vectors, "extra keygen", None, |meter| world.keygen(meter, &committee, 0)).ok().unwrap();
    assert_eq!(world.count, refused + 1);
    let plain = Task::batch(&shared, &[2, 3, 5, 8], 8, 0, 0).unwrap();
    let packed = Task::batch(&shared, &[1, 2, 4, 5, 6, 7, 8], 8, 3, 4).unwrap();
    world.count = void - 1;
    batch(vectors, "extra plain", &mut world, (&shared, 0), plain);
    batch(vectors, "extra packed", &mut world, (&shared, 0), packed);
    let task = Task::batch(&shared, &[2, 3, 5, 8], 4, 0, 0).unwrap();
    let lies: [(&str, usize, Place); 2] = [("last byte", 16, |length| length - 1), ("first byte", 2, |_| 0)];
    for (name, step, place) in lies {
        let (name, lie) =
            (format!("extra {name}"), |meter: &mut Meter| world.prepare(meter, &shared, 0, task.clone()));
        let found = phase(vectors, &name, Some((step, 2, place)), lie).err().unwrap();
        vectors.text(&format!("{name} findings"), &told(&found));
    }
    let mut batch =
        phase(vectors, "extra last", None, |meter| world.prepare(meter, &shared, 0, task.clone()))
            .ok()
            .unwrap();
    let (numbers, message) = (batch.left(), framed(b"context", b"message"));
    let sign = |meter: &mut Meter| world.sign(meter, &mut batch, 0, &task, &numbers, &message);
    let found = phase(vectors, "extra last online", Some((3, 2, |_| 0)), sign).err().unwrap();
    vectors.text("extra last online findings", &told(&found));
}

/// Even thresholds, and a move to a committee of lower degree that then signs.
fn even(vectors: &mut Vectors, mut world: World) {
    let (old, new) = (world.committee(6, 0, 7), world.committee(4, 7, 5));
    let shared = phase(vectors, "even keygen", None, |meter| world.keygen(meter, &old, 0)).ok().unwrap();
    let plain = Task::batch(&shared, &[1, 2, 3, 5, 6, 7], 4, 0, 0).unwrap();
    batch(vectors, "even plain", &mut world, (&shared, 0), plain);
    let reshare = |meter: &mut Meter| world.reshare(meter, &shared, 0, &[1, 2, 4, 5, 6, 7], &new, 7);
    let moved = phase(vectors, "even reshare", None, reshare).ok().unwrap();
    let plain = Task::batch(&moved, &[1, 2, 4, 5], 4, 0, 0).unwrap();
    batch(vectors, "even moved", &mut world, (&moved, 7), plain);
    assert_eq!(world.count, 6);
}

/// The plain batch again, and a phase on a message on which attempt 3 has no pick. A search of some 10^8 tries gave it.
fn no_pick(vectors: &mut Vectors, world: &mut World, on: &Shared, task: &Task) {
    world.count = 1;
    let mut batch = world.prepare(&mut Meter::new(15), on, 0, task.clone()).ok().unwrap();
    let (numbers, message) = (batch.left(), framed(b"context", &22_014_705u64.to_le_bytes()));
    let signatures = phase(vectors, "no pick online", None, |meter| {
        let signatures = world.sign(meter, &mut batch, 0, task, &numbers, &message).ok().unwrap();
        let sent = meter.of(Phase::Online).sent[0] as usize;
        assert_eq!(sent, 26_688 + 2 * 81 + 3_680 * signatures.len(), "rounds 4 and 5 hold three values");
        signatures
    });
    signatures.iter().for_each(|signature| vectors.digest("no pick signature", signature));
}

fn runs(file: &str, mut world: World, [mut wide, rare, paired]: [World; 3], numbers: [u64; 2]) {
    let head = "The runs of runs.txt or sealed.txt, and then a plain and a packed batch in which machine 2 lies at step 4.\nThe wide runs hold a key at 5 of 7, both batches and a resharing to 7 of 8, and the extra runs take rare and failing paths.\nThe even runs hold a key at 6 of 7 and a resharing to 4 of 5, each with a plain batch.\nEach entry is machine:length:the first 8 bytes of SHAKE256 of the message. The specification of the bytes gives the seeds.";
    let mut vectors = Vectors::open(format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR")), head);
    let (old, new) = (world.committee(3, 0, 5), world.committee(3, 5, 3));
    let shared = phase(&mut vectors, "keygen", None, |meter| world.keygen(meter, &old, 0)).ok().unwrap();
    let plain = Task::batch(&shared, &[1, 3, 4], 4, 0, 0).unwrap();
    let packed = Task::batch(&shared, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap();
    batch(&mut vectors, "plain", &mut world, (&shared, 0), plain.clone());
    batch(&mut vectors, "packed", &mut world, (&shared, 0), packed.clone());
    let reshare = |meter: &mut Meter| world.reshare(meter, &shared, 0, &[2, 4, 5], &new, 5);
    phase(&mut vectors, "reshare", None, reshare).ok().unwrap();
    for (name, task) in [("failed plain", plain.clone()), ("failed packed", packed)] {
        let lie = |meter: &mut Meter| world.prepare(meter, &shared, 0, task);
        let found = phase(&mut vectors, name, Some((4, 2, |length| length / 2)), lie).err().unwrap();
        vectors.text(&format!("{name} findings"), &told(&found));
    }
    if !world.sealed {
        no_pick(&mut vectors, &mut world, &shared, &plain);
    }
    let (old, new) = (wide.committee(5, 0, 7), wide.committee(7, 7, 8));
    let shared = phase(&mut vectors, "wide keygen", None, |meter| wide.keygen(meter, &old, 0)).ok().unwrap();
    let plain = Task::batch(&shared, &[1, 2, 4, 5, 6, 7], 4, 0, 0).unwrap();
    let packed = Task::batch(&shared, &[1, 2, 3, 4, 5, 6, 7], 4, 2, 6).unwrap();
    batch(&mut vectors, "wide plain", &mut wide, (&shared, 0), plain);
    batch(&mut vectors, "wide packed", &mut wide, (&shared, 0), packed);
    let reshare = |meter: &mut Meter| wide.reshare(meter, &shared, 0, &[1, 3, 4, 5, 6, 7], &new, 7);
    phase(&mut vectors, "wide reshare", None, reshare).ok().unwrap();
    extra(&mut vectors, rare, numbers);
    even(&mut vectors, paired);
    vectors.finish();
}

#[test]
fn each_message_repeats() {
    let world = |machines, label| World::unsealed(machines, Seeds::Fixed(label));
    let more = [world(15, "wide"), world(8, "extra"), world(12, "even")];
    runs("messages.txt", world(8, "vectors"), more, [37, 43]);
}

#[test]
fn each_sealed_message_repeats() {
    let world = |machines, label| World::new(machines, Seeds::Fixed(label));
    let more = [world(15, "wide"), world(8, "extra"), world(12, "even")];
    runs("messages-sealed.txt", world(8, "vectors"), more, [22, 24]);
}
