//! Faults of a caller's firm program give Order, and given vectors lose their fill.
mod common;

use common::firm::{some, terms};
use common::ran::*;
use common::rings_firm::Star;
use seed_engine::firm::account::{self, Record, Sheet};
use seed_engine::firm::mirror::Mirror;
use seed_engine::k::K;
use seed_engine::keys::deal;
use seed_engine::program::{Dot, Family, Form, Program, Ring};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, hash, name};

#[test]
fn set_fill_bits_of_given_public_bits_leave_honest_accounts_clear() {
    for fill in [(1u64 << 40) - 1, !0] {
        let (t, s) = (terms(1), &mut hash::oracle("fill", &[]));
        let mut p = Program::firm_run(&t, 15);
        p.named(0, 0);
        let (top, flags) = (p.given(Ring::Bit, 40, 0, 0), p.given_public(40, 0));
        let flipped = p.flip(top, flags);
        p.pack(true);
        p.open(Form::linear(flipped), 15, 0);
        let checks = vec![p.tally(1, 1)];
        let (items, names) = (vec![item(&t, top, Ring::Bit, 40, 0, s)], vec![name::item(&[1; 64], 0)]);
        let p = Play { t, online: 15, plan: p.grow().unwrap(), checks, items, names };
        let (mut w, g) = (World::new(&t), name::run(&[0]));
        let open =
            |j: usize| Run::open_firm(&w.keys[j], &g, &p.names, p.plan.clone(), &[j as u8; 64]).unwrap();
        let mut relay = Relay::open(p.plan.clone(), &g);
        relay.give_public(flags, vec![fill]);
        let ran = Ran { runs: (0..4).map(open).collect(), relay, failed: None, done: p.plan.rounds() };
        let gives = |run: &mut Run, j| {
            give(&p, run, j);
            if run.done() == 0 {
                run.give_public(flags, vec![fill]);
            }
        };
        let mut ran = drive(&w.keys, 15, ran, &gives, &none).unwrap();
        assert_eq!(ran.failed, None);
        ran.failed = Some(0);
        let out = accounts(&mut w, &[(&p, &ran)], None, 31, Way::True, 0);
        assert_eq!(out, (0, 0));
    }
}

fn play(after: usize) -> Play {
    let (t, s) = (terms(1), &mut hash::oracle("late", &[]));
    let (mut p, mut items) = (Program::firm_run(&t, 15), Vec::<Item>::new());
    p.named(0, 0);
    let mut give = |p: &mut Program, ring, count, ready| {
        let wire = p.given(ring, count, ready, 0);
        items.push(item(&t, wire, ring, count, 0, s));
        wire
    };
    let top = give(&mut p, Ring::Bit, 21, 0);
    p.pack(true);
    p.open(Form::linear(top), 15, 0);
    let [e, b, x, zeta] = [20, 15, 12, 3].map(|n| give(&mut p, Ring::Short, n, 1));
    let fetch = Dot { left: view(e, 5, 1), right: view(b, 5, 1), outer: 1, rows: 4, cols: 3, inner: 5 };
    let early = p.early(view(x, 0, 1), fetch, zeta, 2).0;
    p.late(early, after);
    let (plan, names) = (p.grow().unwrap(), vec![name::item(&[1; 64], 0)]);
    Play { t, online: 15, plan, checks: Vec::new(), items, names }
}

#[test]
fn an_early_place_in_round_zero_gives_order() {
    let mut p = Program::firm_run(&terms(1), 15);
    let [e, b, x, zeta] = [20, 15, 12, 3].map(|n| p.given(Ring::Short, n, 0, 0));
    let fetch = Dot { left: view(e, 5, 1), right: view(b, 5, 1), outer: 1, rows: 4, cols: 3, inner: 5 };
    let early = p.early(view(x, 0, 1), fetch, zeta, 0).0;
    p.late(early, 0);
    assert_eq!(p.grow().err(), Some(Abort::Order));
}

#[test]
fn an_audit_after_the_early_round_opens() {
    for after in [1, 2] {
        let p = play(after);
        let w = World::new(&p.t);
        let ran = upto(&w.keys, &p, 0, 2, &none).unwrap();
        let audit = audit_of(&p.plan, &[(&p.plan, 2, 0)]).unwrap();
        let open = |runs: &[&Run]| opened(&audit, &w.keys[0], (&[3; 64], &p.names[0]), runs, &[4; 64]);
        assert!(open(&[&ran.runs[0]]).is_ok() && open(&[&ran.runs[0]; 2]).is_err());
        assert_eq!(open(&[]).unwrap().send(&w.keys[0]), Err(Abort::Order));
    }
}

#[test]
fn an_early_dot_that_another_place_reads_keeps_true_rows() {
    let (t, s) = (terms(1), &mut hash::oracle("twice", &[]));
    let (mut p, mut items) = (Program::firm_run(&t, 15), Vec::<Item>::new());
    p.named(0, 0);
    let [e, b, x, mu, y, nu] = [20, 5, 4, 1, 1, 1].map(|n| {
        let wire = p.given(Ring::Short, n, 1, 0);
        items.push(item(&t, wire, Ring::Short, n, 0, s));
        wire
    });
    let fetch = Dot { left: view(e, 5, 1), right: view(b, 5, 1), outer: 1, rows: 4, cols: 1, inner: 5 };
    let outer = Dot { left: view(x, 0, 1), right: view(mu, 0, 1), outer: 1, rows: 1, cols: 1, inner: 4 };
    let early = [p.early(outer.left, fetch, mu, 2).0, p.early(view(y, 0, 1), outer, nu, 2).0];
    early.into_iter().for_each(|a| _ = p.late(a, 1));
    p.named(0, 1);
    let checks = vec![p.tally(2, 2)];
    let (plan, names) = (p.grow().unwrap(), vec![name::item(&[1; 64], 0)]);
    let p = Play { t, online: 15, plan, checks, items, names };
    let mut w = World::new(&p.t);
    let ran = upto(&w.keys, &p, 0, p.plan.rounds(), &none).unwrap();
    let at = |role| sheet(&w.keys, &[(&p, &ran)], None, 0, role, 0).unwrap();
    let (own, shadow) = (at(Role::Holder(0)), at(Role::Own));
    assert!(account::prove(&mut w.signers[0], &w.keys[0], &KID, b"c", own, shadow).is_ok());
}

#[test]
fn an_audit_of_a_star_gives_order() {
    let t = terms(1);
    let keys = deal(&t, &[5; 64], &[1; 64]).unwrap();
    let star = Star::new(&keys, some(&t, 3), 1, 1);
    assert!(audit_of(&star.plan, &[(&star.plan, 1, 0)]).is_err());
}

fn account_on(ring: Ring) -> (bool, Option<usize>, Option<Abort>) {
    let (t, g, names) = (terms(1), name::run(&[1]), vec![name::item(&[9; 64], 0)]);
    let (w, mut p, m) = (World::new(&t), Program::firm_run(&t, 15), t.small().m);
    if let Ring::Z(n) = ring {
        p.check_ring(n.max(17));
        p.pack(true);
    }
    let x = p.given(ring, 256, 0, 0);
    p.open(Form::linear(x), 15, 0);
    let check = p.tally(1, 1);
    let Ok(plan) = p.grow() else { return (false, None, Some(Abort::Order)) };
    let give = |run: &mut Run, _: usize| match ring {
        _ if run.done() > 0 => {}
        Ring::K => run.give_k(x, vec![K::ZERO; 256]),
        _ => run.give_wide(x, vec![0; m * 256]),
    };
    let play = |lie| {
        let runs =
            (0..4).map(|j| Run::open_firm(&w.keys[j], &g, &names, plan.clone(), &[j as u8; 64]).unwrap());
        let relay = Relay::open(plan.clone(), &g);
        drive(&w.keys, 15, Ran { runs: runs.collect(), relay, failed: None, done: plan.rounds() }, &give, lie)
            .unwrap()
    };
    let (honest, ran) = (play(&none), play(&flip(1, 2)));
    let mut mirror = Mirror::of_relay(&ran.relay);
    if let Ring::Z(_) = ring {
        mirror.give_wide(x, vec![0; m * 256]);
    }
    let record = Record::of_relay(&ran.relay, plan.commit(check)).unwrap();
    let end = Sheet::new(&t, 2, None).check(None, &mut mirror, (&names, &record), &ran.relay, check);
    (honest.failed.is_none(), ran.failed, end.err())
}

#[test]
fn each_admitted_place_has_an_account() {
    let all = [Ring::Z(17), Ring::K, Ring::Z(16), Ring::Z(22)].map(|r| (r, account_on(r)));
    assert!(
        all[0].1 == (true, Some(0), None)
            && all[1..].iter().all(|x| x.1 == (false, None, Some(Abort::Order)))
    );
}

#[test]
fn loose_after_the_reveal_is_order() {
    let mut p = Program::firm(&terms(1), 15);
    let x = p.source(Family::All, Ring::Bit, 8);
    p.open(Form::linear(x), 15, 0);
    p.loose(Ring::K, 1, 0, 15, 10);
    assert_eq!(p.finish().err(), Some(Abort::Order));
}

#[test]
fn bytes_appended_to_a_past_round_are_order() {
    let (t, g, names) = (terms(1), name::run(&[1]), vec![name::item(&[9; 64], 0)]);
    let (w, mut p) = (World::new(&t), Program::firm_run(&t, 15));
    let x = p.given(Ring::Residue, 4, 0, 0);
    p.open(Form::linear(x), 15, 0);
    let plan = p.grow().unwrap();
    let open = |j: usize| Run::open_firm(&w.keys[j], &g, &names, plan.clone(), &[j as u8; 64]).unwrap();
    let (mut runs, mut relay): (Vec<_>, _) = ((0..4).map(open).collect(), Relay::open(plan.clone(), &g));
    runs.iter_mut().for_each(|r| r.give_residues(x, vec![7; 4]));
    let sent: Vec<_> = (0..4).map(|j| runs[j].send(&w.keys[j]).unwrap()).collect();
    let replies = relay.round_firm(&sent).unwrap();
    runs[0].take(&w.keys[0], &replies[0]).unwrap();
    p.append(1, 3);
    p.tally(1, 1);
    let grown = p.grow().unwrap();
    let out = (runs[0].grow(&w.keys[0], grown.clone()), relay.grow(grown));
    assert!(out.0.is_err() && out.1.is_err());
}

#[test]
fn a_firm_batch_has_under_256_rounds() {
    let rounds = |after| {
        let mut p = Program::firm(&terms(1), 15);
        let x = p.source(Family::All, Ring::Bit, 8);
        p.open(Form::linear(x), 15, after);
        p.finish().map(|p| p.rounds())
    };
    assert_eq!([rounds(252), rounds(253)], [Ok(255), Err(Abort::Order)]);
}

#[test]
fn wires_stand_before_the_reveal() {
    let late = |wire: usize, public: usize| {
        let mut p = Program::firm(&terms(1), 15);
        let b = p.source(Family::All, Ring::Bit, 8);
        p.open(Form::linear(b), 15, 0);
        p.given(Ring::Bit, 8, wire, 0);
        p.given_public(8, public);
        p.finish().map(|p| p.rounds())
    };
    let rounds = late(0, 0).unwrap();
    assert!(late(rounds - 1, rounds - 1).is_ok() && late(rounds, 0).is_err() && late(0, rounds).is_err());
}
