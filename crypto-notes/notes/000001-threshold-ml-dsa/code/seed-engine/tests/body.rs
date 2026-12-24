//! The name of a batch covers the body of its request, so targets that hold different bodies do not pass.
mod common;

use common::{ask, dealt, parties, terms};
use harness::{Meter, seed::Seeds};
use seed_engine::name::Request;
use seed_engine::program::{Family, Form, Program, Ring};
use seed_engine::relay::Relay;
use seed_engine::run::Run;

const SEEDS: Seeds = Seeds::Fixed("body");

/// The count of targets that pass when target 0 gets this body.
fn passes(body: &[u8]) -> usize {
    let t = terms(3, 1);
    let (keys, mut p) = (dealt(&t, SEEDS), Program::new(&t, parties(1, 3, 3)));
    let a = p.source(Family::All, Ring::Bit, 8);
    p.keep(Form::product(a, a, None), 7, 0);
    let plan = p.finish().unwrap();
    let (salts, request) = ask(&mut Meter::new(3), &keys, &plan, SEEDS, 0).unwrap();
    let other = Request { body: body.to_vec(), ..request.clone() };
    let mut relay = Relay::new(plan.clone(), &request.name(b""));
    let start = |(j, salt)| {
        let asked = if j == 0 { &other } else { &request };
        Run::start(&keys[j], salt, asked, b"", plan.clone()).unwrap()
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
    for _ in 0..=plan.rounds() {
        let Ok(replies) = relay.round(&sent) else { return 0 };
        for (j, run) in runs.iter_mut().enumerate() {
            let Ok(next) = run.take(&keys[j], &replies[j]).and_then(|_| run.send(&keys[j])) else { return 0 };
            sent[j] = next;
        }
    }
    let Ok(replies) = relay.round(&sent) else { return 0 };
    runs.iter_mut().zip(&replies).filter_map(|(run, reply)| run.finish(reply).ok()).count()
}

#[test]
fn a_target_on_another_body_stops_the_batch() {
    assert_eq!((passes(b"test"), passes(b"tesu")), (3, 0));
}
