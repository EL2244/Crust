//! Plays in which the network hands in an old reply or an old outcome again, beside the true one, which comes in
//! time. Each runs beside a twin with no repeat; tests/drive says when a play ends well.
mod common;
mod drive;

use drive::*;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::wire::Request;

/// All parties end, party 3 draws anew, and its caller has it repaired once.
#[test]
fn an_old_hello_that_comes_again_does_not_hide_a_new_draw() {
    for repeats in [false, true] {
        let mut d = Drive::new(&[]);
        d.repeats = if repeats { |r| *r == Request::Start } else { |_| false };
        must(d.settle(0, &mut ask));
        redraw(&d.purpose.clone(), 3, 1, 5, &mut d.parties);
        assert!(d.c.repair(3));
        d.run(&mut ask);
        assert!(d.parties[3].stored().is_some(), "repeats {repeats}: {}", d.summary());
        must(d.settle(0, &mut ask));
    }
}

/// A coordinator takes over or restarts at the start, so that all parties show empty marks, and the parties end. The
/// next one takes over, or this one restarts, and finds the key in the first replies to Marks.
#[test]
fn old_marks_that_come_again_do_not_hide_a_key() {
    let start = |d: &mut Drive, restarts| if restarts { d.restart_coordinator() } else { d.take_over() };
    for case in 0..8 {
        let mut d = Drive::new(&[]);
        d.repeats = if case & 1 == 1 { |r| *r == Request::Marks } else { |_| false };
        start(&mut d, case & 2 == 2);
        must(d.settle(0, &mut ask));
        let key = d.c.published().unwrap().kd;
        start(&mut d, case & 4 == 4);
        d.until(&mut ask, |r| *r == Request::Marks);
        d.step(&mut ask);
        let found = d.c.published().map(|x| x.kd);
        assert_eq!((d.c.status(), found), (Status::Done, Some(key)), "case {case}: {}", d.summary());
    }
}

/// All parties end and party 0 falls silent. Party 3 draws anew, so it lacks the key tags of party 0, and refuses the
/// first delivery of its repair.
#[test]
fn an_old_outcome_that_comes_again_does_not_end_a_delivery() {
    for repeats in [false, true] {
        let mut d = Drive::new(&[]);
        d.repeats_outcomes = repeats;
        must(d.settle(0, &mut ask));
        redraw(&d.purpose.clone(), 3, 1, 5, &mut d.parties);
        assert!(d.c.repair(3));
        d.run(&mut dropping(|p, _| p == 0));
        assert!(d.parties[3].stored().is_some(), "repeats {repeats}: {}", d.summary());
    }
}
