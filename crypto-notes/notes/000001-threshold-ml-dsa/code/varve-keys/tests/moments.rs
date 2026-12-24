//! A timely log on which members read results and decisions at moments of their own. All leave out the same parties.
mod common;
use common::*;
use harness::seed::Seeds;
use varve::{Carry, Plan, Table, log};
use varve_keys::{End, Member, Step};

const TIMELY: Plan = Plan { views: 1, spare: 0, first: 1, every: 1, count: 1, timely: true };
type Log = Vec<(u16, Vec<u8>)>;

fn prefix(log: &Log, upto: usize, reader: u16) -> Vec<u8> {
    let mut out = Vec::new();
    for (s, p) in &log[..upto] {
        assert!(log::whole(p));
        let (a, b) = log::cut(p, reader).unwrap();
        log::entry(*s, &p[a.from..a.to], &p[b.from..b.to], &mut out);
    }
    out
}

fn start(world: &World, table: &Table, carries: Vec<Option<Carry>>) -> Vec<Option<Member>> {
    (1..)
        .zip(carries)
        .map(|(j, c): (u16, Option<Carry>)| Member::new(&world.setup, j, table, c?).ok())
        .collect()
}

/// All live members read the log up to one position, the deadline, and post.
fn deadline(world: &World, m: &mut [Option<Member>], log: &mut Log, edit: &mut dyn FnMut(&mut Vec<Draft>)) {
    let at = log.len();
    let mut drafts = Vec::new();
    for (j, x) in (1..).zip(m.iter_mut()) {
        let Some(x) = x else { continue };
        if let Ok(r) = x.round(&world.setup, world.of(j), &prefix(log, at, j)) {
            drafts.push(Draft::of(j, x.posted().1, &r));
        }
    }
    edit(&mut drafts);
    log.extend(drafts.iter().map(|d| (d.sender, d.seal(world))));
}

fn finish(world: &World, m: &mut [Option<Member>], log: &Log) -> Vec<Option<End>> {
    (1..)
        .zip(m.iter_mut())
        .map(|(j, x)| x.as_mut()?.finish(&world.setup, &prefix(log, log.len(), j)).ok())
        .collect()
}

fn carries(ends: Vec<Option<End>>) -> Vec<Option<Carry>> {
    ends.into_iter()
        .map(|e| match e {
            Some(End::Void { carry, .. }) => Some(carry),
            _ => None,
        })
        .collect()
}

fn left_out(world: &World, m: &mut [Option<Member>], log: &Log) -> Vec<Vec<u16>> {
    let next = carries(finish(world, m, log));
    [1, 3, 4, 5, 6].iter().map(|&j| next[j - 1].as_ref().unwrap().faulty().to_vec()).collect()
}

/// Party 7 lies on its slices. Party 2 posts void and go after four members have followed the voids.
#[test]
fn two_decisions_name_their_maker_for_all() {
    for eager in [false, true] {
        let world = World::new(7, TIMELY, Seeds::Fixed("moments"));
        let (table, first) = prepare(&world, &[]);
        let (mut m, mut log) = (start(&world, &table, first), Log::new());
        let base = m[0].as_ref().unwrap().posted().1;
        while m[0].as_ref().unwrap().posted().0 != Some(Step::Decide) {
            deadline(&world, &mut m, &mut log, &mut |ds| {
                let lies = ds.iter_mut().filter(|d| d.sender == 7 && d.step == Step::Spread as u8);
                lies.for_each(|d| d.parts.iter_mut().for_each(|p| bump(p, 0)));
                ds.retain(|d| !(d.step == Step::Decide as u8 && [2, 7].contains(&d.sender)));
            });
        }
        let five = log.len();
        for body in [vec![], vec![7; 48]] {
            log.push((
                2,
                Draft { sender: 2, step: Step::Decide as u8, context: base, body, parts: vec![] }
                    .seal(&world),
            ));
        }
        let later = log.len();
        for (j, x) in (1..).zip(m.iter_mut()) {
            let at = if eager && j != 6 { five } else { later };
            let reply = x.as_mut().unwrap().round(&world.setup, world.of(j), &prefix(&log, at, j)).unwrap();
            log.push((j, reply));
        }
        assert_eq!(left_out(&world, &mut m, &log), vec![vec![2]; 5]);
    }
}

/// Members read the results at different places, too early for most, and party 2's result is false.
#[test]
fn results_are_replayed_alike_for_all() {
    let world = World::new(7, TIMELY, Seeds::Fixed("moments"));
    let (table, first) = prepare(&world, &[]);
    let (mut m, mut log) = (start(&world, &table, first), Log::new());
    while m[0].as_ref().unwrap().posted().0 != Some(Step::Gather) {
        deadline(&world, &mut m, &mut log, &mut |ds| {
            let lies = ds.iter_mut().filter(|d| d.sender == 2 && d.step == Step::Gather as u8);
            lies.for_each(|d| bump(&mut d.body[48..], 0));
        });
    }
    let all = log.len();
    for (j, x) in (1..).zip(m.iter_mut()) {
        let at = if j == 6 { all } else { all - 7 + j as usize % 3 };
        let seen = [&log[..at], &log[all - 8 + j as usize..all - 7 + j as usize]].concat();
        let read = prefix(&seen, seen.len(), j);
        let reply = x.as_mut().unwrap().round(&world.setup, world.of(j), &read).unwrap();
        log.push((j, reply));
    }
    deadline(&world, &mut m, &mut log, &mut |_| {});
    assert_eq!(left_out(&world, &mut m, &log), vec![vec![2]; 5]);
}
