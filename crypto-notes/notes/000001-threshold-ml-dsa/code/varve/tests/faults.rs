//! A member whose machine fails in the check of the dealings stops, so that no honest dealer opens its point.
mod common;
use common::{Draft, With, World, all_but, one_table, redeal, run, small};
use varve::count::{COMPLAINT, GOOD};
use varve::{Abort, Member, Step, lab, log};

/// The statement of the last member, after a fault, false parts from the first dealers and posts that did not come.
fn statement(
    world: &World,
    fault: Option<usize>,
    liars: usize,
    lost: usize,
) -> (Result<Vec<u8>, Abort>, bool) {
    let (s, n) = (&world.setup, world.setup.n);
    let new = |j: u16| Member::at(s, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let mut members: Vec<Member> = (1..=n as u16).map(new).collect();
    let joins: Vec<_> = (1..).zip(&mut members).map(|(j, m)| m.round(s, world.of(j), &[]).unwrap()).collect();
    let deal = |(j, m): (u16, &mut Member)| m.round(s, world.of(j), &log::deliver(&joins, j)).unwrap();
    let mut posts: Vec<_> = (1..).zip(&mut members).map(deal).collect();
    let run = varve::hash::run(&s.sid, members[0].joins().unwrap());
    for j in 1..=liars {
        let mut draft = Draft::of(j as u16, run, &posts[j - 1]);
        redeal(world, &all_but(n, &[]), &mut draft, |p| p[n - 1].push(0));
        posts[j - 1] = draft.seal(world);
    }
    posts[liars..liars + lost].iter_mut().for_each(Vec::clear);
    let (me, last) = (n as u16, &mut members[n - 1]);
    fault.into_iter().for_each(|what| lab::spoil(last, what));
    let said = last.round(s, world.of(me), &log::deliver(&posts, me));
    if said.is_err() {
        assert!(last.erased());
        assert_eq!(last.round(s, world.of(me), &log::deliver(&posts, me)), Err(Abort::Order));
    }
    (said, last.take_carry().is_some())
}

#[test]
fn a_fault_draws_no_complaint() {
    for n in [4, 7, 10] {
        let world = small(n);
        assert!(statement(&world, None, 0, 0).0.is_ok());
        assert!(statement(&world, None, world.setup.f, 0).0.is_ok());
        for (what, liars) in [(0, 0), (1, 1), (2, 1)] {
            assert_eq!(statement(&world, Some(what), liars, 0), (Err(Abort::Signing), false));
        }
    }
}

#[test]
fn a_complaint_needs_t_goods_and_the_carry_stays() {
    for n in [4, 7, 10] {
        let (world, f) = (small(n), small(n).setup.f);
        assert!(statement(&world, None, 0, f + 1).0.is_ok());
        assert_eq!(statement(&world, None, f, 1), (Err(Abort::TooFew), world.setup.plan.count > 0));
    }
}

#[test]
fn f_false_parts_to_one_member_do_not_stop_it() {
    for n in [4, 7, 10] {
        let (world, all) = (small(n), all_but(n, &[]));
        let liars: Vec<u16> = (1..=world.setup.f as u16).collect();
        let mut faults =
            With::edit(&liars, Step::Deal, |d: &mut Draft| redeal(&world, &all, d, |p| p[n - 1].push(0)));
        let done = run(&world, &[], &mut faults);
        drop(faults);
        assert_eq!(one_table(&world, done, &all_but(n, &liars), &all).head.dealers, all_but(n, &liars));
    }
}

#[test]
fn a_complaint_must_stand_on_a_second_reading() {
    for n in [4, 7, 10] {
        let world = small(n);
        let s = &world.setup;
        let new = |j: u16| Member::at(s, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
        let mut members: Vec<Member> = (1..=n as u16).map(new).collect();
        let mut posts = vec![Vec::new(); n];
        for _ in 0..2 {
            let round =
                |(j, m): (u16, &mut Member)| m.round(s, world.of(j), &log::deliver(&posts, j)).unwrap();
            posts = (1..).zip(&mut members).map(round).collect();
        }
        let (me, last) = (n as u16, &mut members[n - 1]);
        let incoming = log::deliver(&posts, me);
        let mut said = last.round(s, world.of(me), &incoming).unwrap();
        assert_eq!((said[6], lab::again(last, s, &incoming, &said)), (GOOD, Ok(())));
        said[6] = COMPLAINT;
        assert_eq!(lab::again(last, s, &incoming, &said), Err(Abort::Signing));
    }
}
