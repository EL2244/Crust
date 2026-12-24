//! Runs of both phases on the simulated network, shared by demo, tests and benchmark.
#![allow(dead_code)]
#[path = "../../../varve/tests/common/mod.rs"]
mod seed;
use harness::{Meter, Phase, To};
pub use seed::*;
use varve::{Carry, Table};
use varve_keys::{End, Keys, Member, Step};

/// The table, and what each party carries on.
pub fn prepare(world: &World, late: &[u16]) -> (Table, Vec<Option<Carry>>) {
    prepare_on(&mut Meter::new(world.setup.n), world, late)
}

/// The same, with the seed's session as the offline phase of this meter.
pub fn prepare_on(meter: &mut Meter, world: &World, late: &[u16]) -> (Table, Vec<Option<Carry>>) {
    let mut done = session(meter, world, late, &mut Calm);
    let carries = done.iter_mut().map(|d| d.as_mut().and_then(|d| d.carry.take())).collect();
    (done.into_iter().flatten().next().unwrap().table, carries)
}

/// Runs one batch. The result has one entry for each party.
pub fn batch(
    meter: &mut Meter,
    world: &World,
    table: &Table,
    carries: Vec<Option<Carry>>,
    faults: &mut dyn Faults,
) -> Vec<Option<End>> {
    let setup = &world.setup;
    let mut members: Vec<(Option<Carry>, Option<Member>)> = carries.into_iter().map(|c| (c, None)).collect();
    let mut active: Vec<usize> = (0..setup.n).filter(|&i| members[i].0.is_some()).collect();
    let mut messages = vec![Vec::new(); active.len()];
    let mut ends: Vec<_> = (0..setup.n).map(|_| None).collect();
    meter.begin(Phase::Keygen);
    while !active.is_empty() {
        // A party starts within its first round, so that the meter counts this work.
        let replies = meter.round(&active, &mut members, To::Each(&messages), |i, (carry, m), incoming| {
            if let Some(carry) = carry.take() {
                *m = Member::new(setup, i as u16 + 1, table, carry).ok();
            }
            m.as_mut().ok_or(())?.round(setup, &world.identities[i], incoming).map_err(|_| ())
        });
        let posted = |i: usize| members[i].1.as_ref().unwrap().posted();
        let posts: Vec<_> =
            active.iter().zip(replies).filter_map(|(&i, r)| r.ok().map(|r| (i, posted(i).1, r))).collect();
        let readers: Vec<_> = posts.iter().map(|p| p.0).collect();
        let delivered = relay(meter, world, faults, posts, &readers);
        let last = |i: usize| matches!(posted(i).0, Some(Step::Show | Step::Reveal));
        let (over, on): (Vec<_>, Vec<_>) = readers.into_iter().zip(delivered).partition(|p| last(p.0));
        (active, messages) = on.into_iter().unzip();
        let (ids, last_messages): (Vec<_>, Vec<_>) = over.into_iter().unzip();
        let states: Vec<_> = ids.iter().map(|&i| members[i].1.take().unwrap()).collect();
        if !ids.is_empty() {
            let done = meter
                .deliver_by_value(&ids, states, To::Each(&last_messages), |_, mut m, x| m.finish(setup, x));
            ids.iter().zip(done).for_each(|(&i, end)| ends[i] = end.ok());
        }
    }
    ends
}

/// What party 1 saw of a void batch.
pub type Void = (Vec<u16>, Vec<u16>);

/// Runs batches until one gives keys to party 1. A party that party 1 leaves out stops.
pub fn keys(
    meter: &mut Meter,
    world: &World,
    table: &Table,
    mut carries: Vec<Option<Carry>>,
    faults: &mut dyn Faults,
) -> Option<(Keys, Vec<u8>, Vec<Void>)> {
    let mut voids = Vec::new();
    while carries[0].is_some() {
        assert!(voids.len() <= world.setup.f + 1, "a phase has f + 1 batches at most");
        let ends = batch(meter, world, table, carries, faults);
        carries = Vec::new();
        for (j, end) in (1..).zip(ends) {
            match end {
                Some(End::Keys(keys, proof)) if j == 1 => return Some((keys, proof, voids)),
                Some(End::Void { named, silent, carry }) => {
                    voids.extend((j == 1).then_some((named, silent)));
                    carries.push(Some(carry));
                }
                _ => carries.push(None),
            }
        }
        let faulty = carries[0].as_ref().map_or(Vec::new(), |carry| carry.faulty().to_vec());
        faulty.iter().for_each(|&j| carries[j as usize - 1] = None);
    }
    None
}

/// The fields of these voters on a view.
pub fn fields(world: &World, table: &Table, view: usize, voters: &[u16]) -> Vec<Vec<u8>> {
    let field = |&j: &u16| {
        let voter = world.voter(j, table).unwrap();
        voter.field(&world.setup, &table.head, &table.rows[view - 1], view as u64).unwrap()
    };
    voters.iter().map(field).collect()
}

/// P_u(0), from the votes of these T parties.
pub fn value(world: &World, table: &Table, view: usize, voters: &[u16]) -> Vec<u16> {
    table.rows[view - 1]
        .open(&world.setup, &table.head, view as u64, voters, &fields(world, table, view, voters))
        .unwrap()
}
