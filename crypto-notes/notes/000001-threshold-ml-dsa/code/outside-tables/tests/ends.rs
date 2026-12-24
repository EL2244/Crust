//! A position with no pick ends its list, at a signer and at the coordinator, each beside a twin that goes on.
//! A Spend ends a list wherever it stands.
#![cfg(feature = "lab")]
#[path = "common/play.rs"]
#[allow(dead_code)]
mod play;

use outside_tables::Abort::{Order, Test};
use outside_tables::coordinator::{Schedule, Turn};
use outside_tables::rule;
use outside_tables::view::{CLOSE, LIST, MASK, SEEDS, SPEND};
use play::Play;

const S: u64 = 0b011;

#[test]
fn a_signer_closes_a_list_with_no_pick() {
    let mut x = Play::new(0, 21);
    x.batch(S, [4, 4, 2]);
    let positions: Vec<_> = (0..3).map(|i| [x.name(0, 0, i), x.name(0, 1, i)]).collect();
    let mut run = x.plan(x.name(0, 2, 0), &positions);
    x.signer(4).leave_out(rule::PICK);
    [LIST, SEEDS, MASK].into_iter().for_each(|kind| x.all(&mut run, kind, 0).unwrap());
    let mask = x.entry(&run, MASK, 1);
    assert_eq!((x.raw(4, None, &mask), x.signer(4).held()), (Err(Test), [1, 1, 1, 0]));
    x.signer(4).leave_out(0);
    assert_eq!(x.raw(4, None, &mask), Err(Order));
    assert!(x.raw(5, None, &mask).is_ok() && x.signer(5).held() == [1; 4]);
}

#[test]
fn the_coordinator_starts_a_new_list_after_no_pick() {
    // The first step masks three positions, or the pipeline masks position 1 in the second step.
    for (width, steps, masked) in [(3, 1, 2), (0, 2, 1)] {
        for without in [rule::PICK, 0] {
            let mut x = Play::new(0, 22);
            x.w.coordinator.reschedule(Schedule { width, early: false, length: 3, least: 1 }).unwrap();
            x.batch(S, [30, 60, 16]);
            x.w.coordinator.leave_out(without);
            let next = |x: &mut Play, turn: Turn| {
                let (Turn::List(b) | Turn::Step(b)) = turn else { panic!("a message") };
                let answers: Vec<_> = (4..6).map(|j| x.raw(j, Some(S), &b).unwrap()).collect();
                x.w.coordinator.round(&answers).unwrap()
            };
            let first = x.w.coordinator.begin(S, b"", b"m").unwrap();
            let mut turn = (0..steps).fold(first, |turn, _| next(&mut x, turn));
            let counts = x.w.coordinator.counts;
            if without == 0 {
                assert!(matches!(turn, Turn::Step(_)) && counts.lists == 1 && counts.masked == masked + 1);
                continue;
            }
            let close = [&[CLOSE], &x.name(0, 2, 0).short()[..], &[0, LIST]].concat();
            assert!(matches!(&turn, Turn::List(b) if b[..13] == close));
            assert_eq!((counts.lists, counts.masked, counts.spent), (2, masked, [3, 3, 1]));
            x.w.coordinator.leave_out(0);
            turn = next(&mut x, turn);
            assert_eq!(x.signer(4).held(), [24, 54, 14, 1]);
            while !matches!(turn, Turn::Signed(_)) {
                turn = next(&mut x, turn);
            }
            let Turn::Signed(signature) = turn else { unreachable!() };
            harness::stock::assert_verifies(x.w.record.group().pk(), b"", b"m", &signature);
        }
    }
}

#[test]
fn a_spend_closes_a_list_at_any_place() {
    for at in 0..3 {
        let mut x = Play::new(0, 21);
        x.batch(S, [4; 3]);
        for i in 0..3 {
            let mut run = x.plan(x.name(0, 2, i), &[[x.name(0, 0, i), x.name(0, 1, i)]]);
            x.all(&mut run, LIST, 0).unwrap();
        }
        let spend = [&[SPEND], &x.name(0, 0, at).short()[..], &[0]].concat();
        assert!(x.raw(4, None, &spend).is_ok() && x.signer(4).held()[3] == 2);
    }
}
