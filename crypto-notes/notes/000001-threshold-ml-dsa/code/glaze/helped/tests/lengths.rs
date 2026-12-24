//! Messages have the lengths of Table 3 of the specification, and of Table 9 of the base where nothing changes.
#[allow(dead_code)]
mod common;
use common::rig::{LAYOUT, World, ramp, teams, triangle, wide};
use glaze_helped::coordinator::Coordinator;

fn lengths(w: &'static World) {
    let mut run = w.passing();
    let (row, extra, k) = (run.group.d.row, run.group.d.extra as usize, LAYOUT.attempts);
    let (t, a, keepers, named) = (row.t, row.active, row.f + 1, run.group.plan.row().named());
    let (key, proof) = (&w.keys[0], 32 + 64 + (2843 + 311 * extra).div_ceil(8) + 608);
    let name = Coordinator::new(key.group().clone(), key.set(), key.active(), LAYOUT).unwrap().1;
    assert_eq!(name.len(), 2 * t + 4 + if named { 2 * a } else { 0 });
    let (_, _, tossed) = w.tossed(&|_, _| {});
    assert_eq!(tossed.list.len(), 32 * t);
    assert!(tossed.points.iter().all(|m| m.len() == 32));
    // Each block has its root, and each turn its kappa: one turn on a named set, and two on these ramps.
    let (all, kappa) = (tossed.lists.iter().map(Vec::len).sum::<usize>(), 16 * (14 + extra));
    assert_eq!(all, (t - 1) * a * (2 * 64 + if named { 1 } else { 2 } * kappa));
    let sent = run.commits(0);
    assert!(sent.len() == a && sent.iter().all(|m| m.len() == 64 + 1920 * k));
    let block = run.coordinator.committed(0, &sent).unwrap();
    let (mut s, each) = run.coordinator.reveal(block, run.v, b"a context", b"a message").unwrap();
    let replies = run.reveals(0, &each).unwrap();
    let mut roles = [0; 4];
    for p in 0..t {
        let (active, approves) = (p < a, run.approves(p));
        let role = 2 * active as usize + approves as usize;
        let head = 10 + 64 * a;
        assert_eq!(each[p].len(), [head + 128, head + 64, head + 1920 * k + 64, head + 1920 * k][role]);
        assert_eq!(replies[run.order[p]].len(), [32 * keepers, 32 * keepers, 48, 48][role]);
        roles[role] += 1;
    }
    assert!(roles.iter().all(|&x| x > 0), "each role is met");
    let away = |i: &usize| (w.v >> i) & 1 == 1 && !run.set.contains(i);
    assert!((0..w.n()).filter(away).all(|i| replies[i].len() == 32 * keepers));
    assert_eq!(run.coordinator.keepers(0).len(), 8);
    let request = run.coordinator.revealed(&mut s, &replies).unwrap();
    assert_eq!(request.len(), 2 + 48 * a);
    let scores = run.scores(0, &request).unwrap();
    assert!(scores.iter().all(|m| m.len() == 2 * k));
    let request = run.coordinator.scored(&mut s, &scores).unwrap().unwrap().1;
    assert_eq!(request.len(), 4 + 2 * a);
    let proofs = run.proofs(0, &request).unwrap();
    assert!(proofs.iter().all(|m| m.len() == proof));
    let each = run.coordinator.proved(&mut s, &proofs).unwrap();
    let replies = run.answers(&each).unwrap();
    for p in 0..t {
        let wanted = 52 + 2 * a + (a - usize::from(p < a)) * proof;
        assert_eq!((each[p].len(), replies[p].len()), (wanted, 32 * keepers + if p < a { 3680 } else { 0 }));
    }
    assert!(run.end(0, s, &replies).signs());
}

#[test]
fn on_each_kind() {
    [ramp(), wide(), triangle(), teams()].into_iter().for_each(lengths);
}
