//! Small runs of both phases for the check on secrets (ct.sh), beside cheaters and late posts.
#[path = "../tests/common/mod.rs"]
mod common;
use common::*;
use harness::seed::Seeds;
use harness::{Meter, To};
use std::cell::RefCell;
use varve::{Plan, count::COMPLAINT, deal::ROWS, ext::CAPSULE, hash::DIGEST};
use varve_keys::{End, Member, Step, certified, from_path, key::leaf};

const TIMELY: Plan = Plan { views: 2, spare: 0, first: 2, every: 1, count: 1, timely: true };

/// Party 2 edits its posts of these steps.
fn cheat<'a>(steps: &'a [Step], edit: impl Fn(&mut Draft) + 'a) -> With<'a> {
    With::change(move |draft| {
        let hit = draft.sender == 2 && steps.iter().any(|&step| draft.step == step as u8);
        if hit {
            edit(draft);
        }
        hit
    })
}

fn false_points(draft: &mut Draft) {
    draft
        .parts
        .iter_mut()
        .chain([&mut draft.body])
        .filter(|bytes| !bytes.is_empty())
        .for_each(|b| bump(b, 0));
}

/// The parties that party 1 names in the first batch.
fn named(world: &World, faults: &mut dyn Faults) -> Vec<u16> {
    let (table, carries) = prepare(world, &[]);
    match batch(&mut Meter::new(4), world, &table, carries, faults).swap_remove(0) {
        Some(End::Void { named, .. }) => named,
        _ => panic!("the batch is void"),
    }
}

/// A batch on a log that keeps all posts. Party 4 gets those of one round three rounds late.
fn late(world: &World, round: usize, faults: &mut dyn Faults) -> Vec<Option<End>> {
    let (table, carries) = prepare(world, &[]);
    let new = |(j, carry): (u16, Option<_>)| {
        (Member::new(&world.setup, j, &table, carry.unwrap()).ok().unwrap(), None)
    };
    let (mut all, mut log, mut meter) =
        ((1..).zip(carries).map(new).collect::<Vec<_>>(), Vec::new(), Meter::new(4));
    for now in 0..16 {
        let seen = |i: usize| -> Vec<u8> {
            let came = log.iter().enumerate().filter(|(at, _)| i < 3 || *at != round || now > round + 3);
            came.flat_map(|(_, each): (_, &Vec<Vec<u8>>)| each[i].clone()).collect()
        };
        let seen: Vec<_> = (0..4).map(seen).collect();
        let replies = meter.round(&[0, 1, 2, 3], &mut all, To::Each(&seen), |i, (member, end), incoming| {
            if matches!(member.posted().0, Some(Step::Show | Step::Reveal)) {
                *end = end.take().or_else(|| member.finish(&world.setup, incoming).ok());
                return Err(varve::Abort::Order);
            }
            member.round(&world.setup, &world.identities[i], incoming)
        });
        let posts = (0..).zip(replies).filter_map(|(i, r)| Some((i, all[i].0.posted().1, r.ok()?))).collect();
        log.push(relay(&mut meter, world, faults, posts, &[0, 1, 2, 3]));
    }
    all.into_iter().map(|(member, end)| end.filter(|_| member.erased())).collect()
}

fn main() {
    let world = World::new(4, TIMELY, Seeds::Fixed("ct"));
    let setup = &world.setup;

    // False squares void the first batch, and the second gives a key without their maker.
    let (table, carries) = prepare(&world, &[]);
    let mut liar = cheat(&[Step::Spread], false_points);
    let (keys, proof, voids) = keys(&mut Meter::new(4), &world, &table, carries, &mut liar).unwrap();
    assert!(voids == [(vec![2], vec![])] && certified(setup, &table.root(), &keys.root(), &proof));
    let key = from_path(setup, &keys.root(), &table.head.run, 2, &leaf(&keys.keys[0]), &keys.path(0));
    let key = key.unwrap().unwrap();
    let message = world.seeds.get("message", 0, 0);
    let sealed = key.seal(setup, b"", &message, 0, &world.seeds.get("coins", 0, 0)).unwrap();
    ct::open_slice(&sealed);
    let opened = key.open(&key.released(&value(&world, &table, 2, &[1, 2, 4])).unwrap()).unwrap();
    assert!(opened.unseal(b"", &sealed).is_some());

    // A false capsule, a false sum on the zeros and a false complaint. Then a false result beside a lost one.
    assert_eq!(named(&world, &mut cheat(&[Step::Deal], |d| d.parts[2][7] ^= 1)), [2]);
    assert_eq!(named(&world, &mut cheat(&[Step::Deal], |d| bump(&mut d.body, 2 * ROWS))), [2]);
    assert_eq!(named(&world, &mut cheat(&[Step::State], |d| d.body[0] = COMPLAINT)), [2]);
    let mut result = cheat(&[Step::Gather], |d| bump(&mut d.body[DIGEST..], 0));
    result.show = Box::new(|_, reader, replies| {
        let mut shown = replies.to_vec();
        if reader != 3 && shown[2].get(4) == Some(&(Step::Gather as u8)) {
            shown[2].clear();
        }
        Some(shown)
    });
    assert_eq!(named(&world, &mut result), [2]);

    // On a timely log, a party that gets the joins late is left out.
    let ends = late(&world, 0, &mut Calm);
    assert!(matches!(&ends[0], Some(End::Void { silent, .. }) if silent[..] == [4]));

    // On another log, party 4 waits for joins, statements or slices, and follows the voids or the goes. In the
    // first run party 2 signs a second, malformed join, which the others get in place of the first.
    let world = World::new(4, Plan { timely: false, ..TIMELY }, Seeds::Fixed("ct"));
    let second = RefCell::new(Vec::new());
    let mut twice = With::change(|d| {
        if d.sender == 2 && d.step == Step::Join as u8 {
            second.replace(Draft { body: vec![255; CAPSULE], parts: Vec::new(), ..*d }.seal(&world));
        }
        false
    });
    twice.show = Box::new(|_, reader, replies| {
        let mut other = replies.to_vec();
        if other[1].get(4).map_or(reader == 4, |&step| reader < 4 && step == Step::Join as u8) {
            other[1] = second.borrow().clone();
        }
        Some(other)
    });
    let ends = late(&world, 0, &mut twice);
    assert!(matches!(&ends[3], Some(End::Void { named, .. }) if named[..] == [2]));
    let ends = late(&world, 2, &mut cheat(&[Step::State], |d| d.body[0] = COMPLAINT));
    assert!(matches!(&ends[3], Some(End::Void { named, .. }) if named[..] == [2]));
    let ends = late(&world, 3, &mut cheat(&[Step::Digits, Step::SpreadKeys, Step::GatherKeys], false_points));
    assert!(matches!(&ends[3], Some(End::Keys(..))));
}
