//! Sessions of honest parties on the harness's meter: key generation and the online rounds from the driver of moulin-unaided,
//! and this crate's block. The demo, the tests and the benchmark share them.
#![allow(dead_code)]

#[path = "../../../unaided/tests/common/mod.rs"]
pub mod unaided;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_block::{BLOCKS, Block, Suite, Tables, WIDE_BLOCKS};
use moulin_mpc::hash::encode_owned;
use moulin_unaided::engine::Engine;
use moulin_unaided::engine::long::Serves;
use moulin_unaided::{Abort, Committee, Crs, GroupKey, Kind, NAME, Task};
use unaided::{
    Ended, Group, Outcome, Ready, Slot, carry, expanded, last_signers, lucky, numbers, results, sign,
};

/// One block on these rising indices of the committee, from 1, on tables that are prepared for it.
pub fn block<E: Serves + Send, S: Suite>(
    meter: &mut Meter,
    tables: &Tables<S>,
    group: &Group,
    signers: &[u8],
    seeds: Seeds,
    number: u64,
) -> Result<Ready, Ended> {
    meter.begin(Phase::Offline);
    begun_block::<E, S>(meter, tables, group, signers, seeds, number)
}

fn begun_block<E: Serves + Send, S: Suite>(
    meter: &mut Meter,
    tables: &Tables<S>,
    group: &Group,
    signers: &[u8],
    seeds: Seeds,
    number: u64,
) -> Result<Ready, Ended> {
    let opened =
        meter.coordinator(|| Block::<E, S>::coordinator(tables, &group.committee, &group.key, signers));
    let (coordinator, task) = opened.map_err(Ended::Coordinator)?;
    let numbers = numbers(group, signers);
    let mut slots: Vec<Slot<Block<E, S>>> = signers.iter().map(|_| Slot::empty()).collect();
    let start = |place: usize, slot: &mut Slot<Block<E, S>>, task: &[u8]| {
        let (i, seed) = (signers[place] as usize - 1, seeds.get("block", numbers[place], number));
        slot.begin(Block::party(tables, &group.identities[i], &group.shares[i], task, seed))
    };
    let step = |_, slot: &mut Slot<Block<E, S>>, incoming: &[u8]| slot.step(tables, incoming);
    let done = carry(meter, coordinator, tables, &task, &numbers, &mut slots, start, step)?;
    Ok(Ready { coordinator: done, signers: results(slots)?, numbers, sharing: group.shares[0].key_file() })
}

/// The task of this kind and count of attempts on the parties 1 and 2, as a coordinator can write it on any key.
pub fn forged(group: &Group, kind: u8, attempts: u8) -> Vec<u8> {
    let (committee, name, signers) = (group.key.committee, Some(group.key.name), vec![1, 2]);
    let task = Task { design: NAME, kind: Kind::Batch, attempts, committee, signers, name, resharing: None };
    let mut parts = task.parts();
    parts[1] = vec![kind];
    encode_owned(&parts).to_vec()
}

/// Spends this many whole blocks, one attempt at a time. Stock verifiers check each signature.
pub fn spend<E: Serves + Send, S: Suite>(
    meter: &mut Meter,
    tables: &mut Tables<S>,
    group: &Group,
    blocks: u64,
    seeds: Seeds,
) -> Result<Outcome, Ended> {
    tables.prepare(&group.committee, &group.key, &last_signers(group)).map_err(Ended::Coordinator)?;
    spend_on::<E, S>(meter, tables, false, group, blocks, seeds)
}

/// The same on prepared tables, where the first block may have begun.
fn spend_on<E: Serves + Send, S: Suite>(
    meter: &mut Meter,
    tables: &Tables<S>,
    mut begun: bool,
    group: &Group,
    blocks: u64,
    seeds: Seeds,
) -> Result<Outcome, Ended> {
    let (signers, mut outcome) = (last_signers(group), Outcome::new(group));
    while outcome.batches < blocks {
        let base = 16 * outcome.batches;
        let mut ready = lucky(|number| {
            outcome.begin(meter, &mut begun, S::PROFILE.attempts);
            begun_block::<E, S>(meter, tables, group, &signers, seeds, base + number)
        })?;
        outcome.prepared(meter, S::PROFILE.attempts, ready.coordinator.left().len());
        for number in ready.coordinator.left() {
            let signed = sign(meter, &mut ready, &[number], &outcome.message())?;
            outcome.tried(meter, signed);
        }
    }
    Ok(outcome)
}

/// The tables that blocks of these signers read.
pub fn tables<S: Suite>(committee: &Committee, key: &GroupKey, signers: &[u8]) -> Result<Tables<S>, Abort> {
    let mut tables = Tables::new(Crs::new());
    tables.prepare(committee, key, signers).map(|()| tables)
}

/// A whole run from fresh identities: a key on the engine K, and then whole blocks on the engine E. The signers and the
/// coordinator form new tables for their blocks.
pub fn run<K: Engine + Send, E: Serves + Send, S: Suite>(
    meter: &mut Meter,
    (t, n): (usize, usize),
    blocks: u64,
    seeds: Seeds,
) -> Result<Outcome, Ended> {
    let set = if t <= 40 { BLOCKS } else { WIDE_BLOCKS };
    let group = unaided::key::<K>(meter, (t, n), set, seeds)?;
    let signers = last_signers(&group);
    meter.begin(Phase::Offline);
    meter.coordinator(|| Tables::<S>::new(Crs::new()));
    let (tables, expansion) =
        expanded(meter, &numbers(&group, &signers), || tables(&group.committee, &group.key, &signers))?;
    Ok(Outcome { expansion, ..spend_on::<E, S>(meter, &tables, true, &group, blocks, seeds)? })
}
