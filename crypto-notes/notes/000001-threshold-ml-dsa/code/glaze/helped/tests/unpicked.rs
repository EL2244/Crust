//! With no admissible challenge a coordinator calls no attempt, although the sums pass, and signers send zeros. It plays
//! helpers online and helpers ahead.
#![cfg(feature = "lab")]
#[allow(dead_code)]
#[path = "common/ahead_rig.rs"]
mod ahead_rig;
#[allow(dead_code)]
mod common;
use common::keys;
use common::rig::world;
use glaze_helped::Abort::Refused;
use glaze_helped::key::Group;
use glaze_helped::rows::{Kind, find};
use harness::seed::Seeds;

fn bar(g: &Group, on: bool) {
    g.steering.barred.store(on, std::sync::atomic::Ordering::Relaxed);
}

#[test]
fn with_helpers_online() {
    let plan = keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    let w = Box::leak(Box::new(world(&plan, &[0, 1, 2, 3, 4], &[], &[0, 1, 3], "unpicked")));
    let mut run = w.passing();
    let (mut s, request) = run.before_score(0);
    let sent = run.scores(0, &request).unwrap();
    let mut call = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
    bar(&run.group, true);
    assert_eq!(run.coordinator.passing(&s, &sent), Ok(2));
    assert_eq!(run.coordinator.scored(&mut s, &sent), Ok(None));
    let mut run = w.passing();
    let request = run.before_score(0).1;
    assert_eq!(run.scores(0, &request), Ok(vec![vec![0; 4]; 3]));
    // The score of slot 0 moves to slot 1, so that the sum stays in the window.
    let score = |at: usize| u16::from_le_bytes([call[at], call[at + 1]]);
    let both = (score(4) + score(6)) & 8191;
    call[4..8].copy_from_slice(&[[0; 2], both.to_le_bytes()].concat());
    assert_eq!(run.at(0).prove(&call), Err(Refused));
}

#[test]
fn with_helpers_ahead() {
    use ahead_rig::{Rig, SET, SIGNERS, Step, shape, stores};
    let own = keys::keys(&stores(3), &SET, &SIGNERS);
    for coin in [false, true] {
        bar(own[0].group(), false);
        let mut rig = Rig::on(&own, shape(coin), Seeds::Fixed("rig"));
        rig.until(Step::Prove).unwrap();
        bar(own[0].group(), true);
        assert_eq!(rig.c.scored(rig.session.as_mut().unwrap(), &rig.sent, 0), Ok(None));
        let mut rig = Rig::on(&own, shape(coin), Seeds::Fixed("rig"));
        assert_eq!(rig.signs(), Ok(false));
        assert_eq!(rig.sent, vec![vec![0; 4]; 3]);
    }
}
