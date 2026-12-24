//! Deal, check and load, the rounds of a pool and the steps of signing overwrite the stack that they used, in each form.
#![cfg(target_os = "linux")]
#[allow(dead_code)]
mod common;
#[path = "cases/stack.rs"]
mod stack;

use common::{bound, run};
use glaze_joined::bound::coordinator::{Block, Trunk};
use glaze_joined::bound::pool::{Party, Step, dealt};
use glaze_joined::bound::sign::Signer;
use glaze_joined::coordinator::commit_request;
use glaze_joined::form::{BOUND, Form, LATE, PLAIN};
use glaze_joined::pool::{Family, Pool, Request};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::session;
use stack::clean;
use std::sync::Arc;

#[test]
fn the_calls_on_keys() {
    for (kind, level, number) in [(PLAIN, 192, 207), (PLAIN, 192, 211), (LATE, 192, 223), (LATE, 228, 211)] {
        stack::keys_stay_over_their_wipes(Form { kind, level }, number);
    }
    stack::a_deal_stays_over_its_wipe(run::SMALL);
}

#[test]
fn the_steps_of_signing() {
    for form in [Form::PLAIN, Form { kind: PLAIN, level: 228 }, Form::TOSSED] {
        let (group, keys) = run::small_in(form, 5, 2, 0);
        stack::signing_stays_over_its_wipes(group, keys);
    }
}

#[test]
fn the_steps_of_signing_behind_gates() {
    for (kind, level, number) in [(BOUND, 192, 207), (LATE, 228, 207), (LATE, 192, 223)] {
        let (key, mut group) = bound::dealt_key(Form { kind, level }, number, 0, 4);
        group.row.core.per_block = 2;
        let (group, keys) = (Arc::new(group), key.keys(number));
        let (ready, pool) = dealt(&group, &keys, 2, &[1; 32], &run::into_window(&group)).expect("a pool");
        let mut signers = Vec::from_iter(keys.into_iter().map(|k| Signer::new(group.clone(), k)));
        signers.iter_mut().zip(ready).for_each(|(s, r)| clean("take", || s.take(r)).expect("the pool fits"));
        let mut all = |name: &str, step: &(dyn Fn(usize, &mut Signer) -> Vec<u8> + Sync)| {
            let (first, others) = signers.split_first_mut().expect("signers");
            let mut replies = vec![clean(name, || step(0, first))];
            replies.extend(others.iter_mut().enumerate().map(|(i, s)| step(i + 1, s)));
            replies
        };
        let m = commit_request(&pool.plain, 0);
        let cells = all("Commit", &|_, s| s.commit(&m, &[1; 32]).unwrap());
        let mut block = Block::new(&group, &pool, 0, &cells).expect("sums");
        let m = block.reveal_request();
        assert!(block.take_seeds(b"m", &all("Reveal", &|_, s| bound::reveal(s, &m, b"m").unwrap())));
        let each = block.score_requests((0..2).map(|k| block.steer(k)).collect());
        assert!(block.take_scores(&all("Score", &|i, s| s.score(&each[i]).unwrap())));
        let each = block.prove_requests(block.call().expect("a call"));
        let each =
            block.answer_requests(&all("Prove", &|i, s| s.prove(&each[i]).unwrap())).expect("requests");
        all("Answer", &|i, s| s.answer(&each[i]).unwrap());
        let m = commit_request(&pool.plain, 1);
        all("Commit", &|_, s| s.commit(&m, &[1; 32]).unwrap());
        all("retire", &|_, s| s.retire(1).map(|()| Vec::new()).unwrap());
    }
}

#[test]
fn the_rounds_of_a_pool() {
    for (form, family) in
        [(Form::PLAIN, Family::Kinds), (Form::PLAIN, Family::Squares), (Form::TOSSED, Family::Tree)]
    {
        let (group, keys) = common::pool::cut_in(form, &[0, 1], 2, 8, 2, 128);
        let (request, mut crs) = (Request::of(&group, &[0, 1], 2, family), Crs::new());
        request.expand(&mut crs).expect("a layout");
        let (mut hub, task) = Pool::<Lattice>::coordinator(&request).expect("a task");
        let start = |i: usize| Pool::<Lattice>::party(&crs, &keys[i], &request, &task, 0, &[3; 64]).unwrap();
        let ((mut one, mut x), (mut two, mut y)) = (clean("the start", || start(0)), start(1));
        loop {
            hub.take(0, &x).and(hub.take(1, &y)).expect("messages");
            let replies = hub.close(&crs).expect("replies").replies;
            let reply = replies.to(0);
            let steps = (clean("a round", || one.round(&crs, &reply)), two.round(&crs, &replies.to(1)));
            match steps {
                (Ok(session::Step::Send(a)), Ok(session::Step::Send(b))) => (x, y) = (a, b),
                (Ok(session::Step::Done(_)), Ok(session::Step::Done(_))) => break,
                _ => panic!("the session ends early"),
            }
        }
    }
}

#[test]
fn the_rounds_of_a_pool_behind_gates() {
    let (group, keys) = common::pool::cut_in(Form { kind: BOUND, level: 192 }, &[0, 1], 2, 8, 2, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1], 2), Crs::new());
    request.expand(&mut crs).expect("a layout");
    let (mut trunk, task) = Trunk::<Lattice>::new(&request).expect("a task");
    let open =
        |i: usize| Party::<Lattice>::open(&keys[i], &request, &task, &bound::BUILD, 0, &[3; 64]).unwrap();
    let ((mut one, x), (mut two, y)) = (clean("open", || open(0)), open(1));
    let mut asks = vec![trunk.strings(&[x, y]).expect("a list"); 2];
    for round in 0.. {
        let gates = [clean("take", || one.take(&asks[0])).unwrap(), two.take(&asks[1]).unwrap()];
        let sums = trunk.gates(&gates).expect("sums");
        let step = |i: usize, p: &mut Party<Lattice>| match round {
            0 => p.start(&crs, &keys[i], &sums[i]).map(Step::Send),
            _ => p.pass(&crs, &sums[i]),
        };
        match (clean("start or pass", || step(0, &mut one)), step(1, &mut two)) {
            (Ok(Step::Send(a)), Ok(Step::Send(b))) => {
                trunk.take(0, &a).and(trunk.take(1, &b)).expect("messages")
            }
            (Ok(Step::Done(_)), Ok(Step::Done(_))) => break,
            _ => panic!("the session ends early"),
        }
        let turn = trunk.close(&crs).expect("a turn");
        asks = vec![turn.to(0), turn.to(1)];
    }
}
