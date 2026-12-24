//! Calls after the last post, and a replay with a party left out.
mod common;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use varve::{Abort, Carry, Plan, hash::DIGEST, log};
use varve_keys::{End, Member, Step};

const TIMELY: Plan = Plan { views: 1, spare: 0, first: 1, every: 1, count: 1, timely: true };

/// After its last post a member waits for nothing: a further round is out of order, on any delivery.
#[test]
fn no_round_follows_the_last_post() {
    let world = World::new(4, TIMELY, Seeds::Fixed("last"));
    for last in [Step::Show, Step::Reveal] {
        let (setup, (table, carries)) = (&world.setup, prepare(&world, &[]));
        let new = |(j, c): (u16, Option<Carry>)| Member::new(setup, j, &table, c.unwrap()).ok().unwrap();
        let (mut members, mut replies): (Vec<_>, Vec<Vec<u8>>) =
            ((1..).zip(carries).map(new).collect(), vec![]);
        while members[0].posted().0 != Some(last) {
            // A member that sees its own result alone signs void.
            let alone = last == Step::Reveal && members[0].posted().0 == Some(Step::Gather);
            let shown = |j: u16| {
                let keep = |(i, x): (u16, &Vec<u8>)| if alone && i != j { Vec::new() } else { x.clone() };
                log::deliver(&Vec::from_iter((1..).zip(&replies).map(keep)), j)
            };
            let next = |(j, m): (u16, &mut Member)| m.round(setup, world.of(j), &shown(j)).unwrap();
            replies = (1..).zip(&mut members).map(next).collect();
        }
        for delivery in [Vec::new(), log::deliver(&replies, 1)] {
            assert_eq!(members[0].round(setup, world.of(1), &delivery), Err(Abort::Order), "{last:?}");
        }
    }
}

struct FalseResults;
impl Faults for FalseResults {
    fn change(&mut self, draft: &mut Draft) -> bool {
        let hit = draft.step == Step::Gather as u8 && [2, 3, 4].contains(&draft.sender);
        if hit {
            bump(&mut draft.body[DIGEST..], 0);
        }
        hit
    }
}

/// Nine members of ten still fix the true values, so that false results are named and true ones are no lack.
#[test]
fn the_replay_reads_results_with_a_party_left_out() {
    let world = World::new(10, TIMELY, Seeds::Fixed("last"));
    let (table, carries) = prepare(&world, &[10]);
    let ends = batch(&mut Meter::new(10), &world, &table, carries, &mut FalseResults);
    let Some(End::Void { named, silent, .. }) = &ends[0] else { panic!("the batch is void") };
    assert_eq!((&named[..], &silent[..]), (&[2, 3, 4][..], &[][..]));
}
