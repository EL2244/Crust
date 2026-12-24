//! What the test files share.
#![allow(dead_code)]
#[path = "../../support/run.rs"]
pub mod run;

use harness::seed::Seeds;
use harness::{Hop, Meter, Phase};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::pack::{Vector, len, read_values, write_values};
use moulin_core::shamir::Fit;
use moulin_majority::committee::{Shared, Task};
use moulin_majority::prepare::Prepare;
use moulin_majority::select::Findings;
use moulin_majority::sign::Batch;
use moulin_majority::suite::D;
use moulin_majority::wire::{Cut, Field, Route, reply};
use moulin_majority::{Abort, Step};
use run::World;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// A key on the first n machines, with as many spare machines, from fixed seeds.
pub fn keyed(label: &'static str, t: usize, n: usize) -> (World, Shared) {
    let mut world = World::unsealed(2 * n, Seeds::Fixed(label));
    let committee = world.committee(t, 0, n);
    let shared = world.keygen(&mut Meter::new(2 * n), &committee, 0).ok().expect("key generation");
    (world, shared)
}

/// A plain batch of four attempts on this set.
pub fn plain(on: &Shared, set: &[u8]) -> Task {
    Task::batch(on, set, 4, 0, 0).unwrap()
}

/// The values at 0 of one row of points for each index, which must fit degree f.
pub fn opened<F: Scalar>(indices: &[u8], f: usize, rows: &[&[F]]) -> Vec<F> {
    Fit::at_zero(indices, f).open(&rows.concat()).expect("honest points fit")
}

/// A meter that flips the low bit of one byte in one message, where a negative place counts from the end, and a flag
/// that says whether it did.
pub fn flipping(
    n: usize,
    phase: Phase,
    step: usize,
    party: usize,
    from_party: bool,
    place: isize,
) -> (Meter, Arc<AtomicBool>) {
    let (mut meter, flipped) = (Meter::new(n), Arc::new(AtomicBool::new(false)));
    let mark = flipped.clone();
    meter.tamper(move |hop, mut message| {
        if hop == (Hop { phase, step, party, from_party }) && !message.is_empty() {
            let at = place.rem_euclid(message.len() as isize) as usize;
            message[at] ^= 1;
            mark.store(true, Ordering::Relaxed);
        }
        Some(message)
    });
    (meter, flipped)
}

/// A meter that drops every message of one party from some step of a phase on.
pub fn silencing(n: usize, phase: Phase, from: usize, party: usize) -> Meter {
    let mut meter = Meter::new(n);
    meter.tamper(move |hop, message| {
        if hop.phase == phase && hop.step >= from && hop.party == party && hop.from_party {
            None
        } else {
            Some(message)
        }
    });
    meter
}

/// Findings in a short form.
pub fn told(found: &Findings) -> String {
    let misfit = if found.misfit.is_some() { " misfit" } else { "" };
    format!("named {:?} disputes {:?} silent {:?}{misfit}", found.cheaters, found.disputes, found.silent)
}

/// Panics unless the findings are not empty and blame none but these parties.
pub fn assert_sound(found: &Findings, corrupt: &[u8]) {
    let some = !found.cheaters.is_empty()
        || !found.disputes.is_empty()
        || !found.silent.is_empty()
        || found.misfit.is_some();
    assert!(some, "a failure leaves a finding");
    assert!(found.cheaters.iter().chain(&found.silent).all(|i| corrupt.contains(i)), "{}", told(found));
    assert!(
        found.disputes.iter().all(|(i, j)| corrupt.contains(i) || corrupt.contains(j)),
        "{}",
        told(found)
    );
}

/// A party under the blind coordinator: its state, its last message, and how it ended, if it did.
pub struct Relayed {
    pub party: Prepare,
    pub sent: Vec<u8>,
    pub end: Option<Result<Option<Batch>, Abort>>,
}

/// A coordinator that makes no test. It runs a plain batch at 3 of 3 up to its reply to round last, and passes the reply
/// of each round to each party through change. A party that has refused counts as sending zeros.
pub fn relay(
    world: &World,
    on: &Shared,
    last: usize,
    change: &dyn Fn(usize, usize, &mut Vec<u8>),
) -> Vec<Relayed> {
    let task = plain(on, &[1, 2, 3]).write();
    let start =
        |i: usize| Prepare::start(world.nodes[i].share.as_ref().unwrap(), &task, &[i as u8 + 1; 64]).unwrap();
    let mut all = Vec::from_iter((0..3).map(start).map(|(party, sent)| Relayed { party, sent, end: None }));
    for round in 1..=last {
        let Some(lead) = all.iter().find(|one| one.end.is_none()) else { break };
        let (fields, group) = (lead.party.early().ch.fields().to_vec(), lead.party.early().ch.group.clone());
        let zeros = |i| vec![0; fields.iter().map(|field| len(&field.sent(i)) + field.tags(i)).sum()];
        let cut =
            |i: usize| Cut::message(&fields, i, &all[i].sent).or_else(|| Cut::message(&fields, i, &zeros(i)));
        let words = fields
            .iter()
            .filter(|field| field.route == Route::Word)
            .map(|field| vec![0; len(&field.entry[0])]);
        let out = reply(&fields, &group, &Vec::from_iter((0..3).flat_map(cut)), &Vec::from_iter(words), &[]);
        for (i, one) in all.iter_mut().enumerate().filter(|(_, one)| one.end.is_none()) {
            let mut bytes = out.to(i);
            change(round, i, &mut bytes);
            (one.sent, one.end) = match one.party.round(&bytes) {
                Ok(Step::Send(message)) => (message, None),
                Ok(Step::Done(batch, message)) => (message, Some(Ok(batch))),
                Err(abort) => (Vec::new(), Some(Err(abort))),
            };
        }
    }
    all
}

/// Adds 1 to the first value of a machine's share mod P, or mod q.
pub fn shift_share(world: &mut World, machine: usize, mod_q: bool) {
    let share = world.nodes[machine].share.as_mut().unwrap();
    if mod_q {
        share.mod_q[0] = share.mod_q[0] + Fq::ONE;
    } else {
        share.mod_p[0] = share.mod_p[0] + Fp::ONE;
    }
}

/// The world after these machines have lost their shares, so that they take part in a new key generation or resharing.
pub fn forget(world: &mut World, machines: std::ops::Range<usize>) -> &mut World {
    world.nodes[machines].iter_mut().for_each(|node| node.share = None);
    world
}

/// Sets the first value of 44 bits in the reply to x. It follows the four bytes of the common part's length.
pub fn first_value(message: &mut [u8], x: u8) {
    message[4..9].copy_from_slice(&[x, 0, 0, 0, 0]);
    message[9] &= 0xf0;
}

/// Sets the listed points of parties from first to 3 on the line through party 1's point and the coin x, or with first
/// = 1 on the constant line. Three entries fill the reply after its four bytes of length, and each holds its point of the coin from byte at on.
pub fn choose_coin(reply: &mut [u8], at: usize, first: usize, x: i64) {
    let bytes = &mut reply[4..];
    let (entry, size) = (bytes.len() / 3, Vector::values(D).len());
    let (own, coin) =
        (read_values::<Fp>(&bytes[at..at + size]), |c| Fp::from_i64(if c == 0 { x } else { 0 }));
    for i in first..4 {
        let slope = |c: usize| if first == 1 { Fp::ZERO } else { own[c] - coin(c) };
        let line = Vec::from_iter((0..D).map(|c| coin(c) + slope(c) * Fp::from_i64(i as i64)));
        bytes[entry * (i - 1) + at..][..size].copy_from_slice(&write_values(&line));
    }
}

/// The fields of round 2 of a batch on the first machines.
pub fn deal_fields(world: &World, task: &Task) -> Vec<Field> {
    let start =
        |i: usize| Prepare::start(world.nodes[i].share.as_ref().unwrap(), &task.write(), &[0; 64]).unwrap();
    let (mut parties, sent): (Vec<_>, Vec<_>) = (0..task.group.size()).map(start).unzip();
    let fields = parties[0].early().ch.fields().to_vec();
    let cuts =
        Vec::from_iter(sent.iter().enumerate().flat_map(|(i, message)| Cut::message(&fields, i, message)));
    parties[0].round(&reply(&fields, &task.group, &cuts, &[], &[]).to(0)).unwrap();
    parties[0].early().ch.fields().to_vec()
}

/// The steps of a sweep, each with the first and the last byte of its message. Unless the variable FULL is set, a step
/// takes one of the two: the first byte, or with turns set the first and the last in turn.
pub fn sweep(steps: std::ops::Range<usize>, turns: bool) -> Vec<(usize, isize)> {
    let taken = |&(step, place): &(usize, isize)| {
        std::env::var_os("FULL").is_some() || place == -((turns && step % 2 == 0) as isize)
    };
    steps.flat_map(|step| [(step, 0), (step, -1)]).filter(taken).collect()
}
