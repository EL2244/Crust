//! A signer's start and each of its rounds leave no secret on the stack.
#![cfg(target_os = "linux")]
#[allow(dead_code)]
mod common;
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;
use glaze_engine::Pool;
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::session::Step;

#[test]
fn each_step_of_a_session_wipes_its_frames() {
    let (group, keys) = common::cut(2, 13, 2, Seeds::Fixed("glaze-engine/stack")).expect("a key");
    let (request, mut crs) = (common::request(&group, 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let (mut coordinator, task) = Pool::<Lattice>::coordinator(&request).expect("a task");
    let wiped = |step: &str, left: left::Left| assert!(left.wiped() && left.bytes < 64, "{step}: {left:?}");
    let mut started = Vec::with_capacity(2);
    for key in &keys {
        let start =
            || started.push(Pool::<Lattice>::party(&crs, key, &request, &task, &[5; 64]).expect("a start"));
        wiped("the start", left::left(start));
    }
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = started.into_iter().unzip();
    let (mut round, mut made) = (0, 0);
    while made == 0 {
        round += 1;
        (0..2).for_each(|i| coordinator.take(i, &messages[i]).expect("a message"));
        let turn = coordinator.close(&crs).expect("a turn");
        for i in 0..2 {
            let reply = turn.replies.to(i);
            let step = || match parties[i].round(&crs, &reply).expect("a step") {
                Step::Send(message) => messages[i] = message,
                Step::Done(_) => made += 1,
                _ => panic!("a step of a pool"),
            };
            wiped(&format!("round {round}"), left::left(step));
        }
    }
    assert_eq!(made, 2);
    // A refusal after the tests on the pair keys wipes too.
    let refused =
        || assert!(Pool::<Lattice>::party(&Crs::new(), &keys[0], &request, &task, &[5; 64]).is_err());
    wiped("a refused start", left::left(refused));
}
