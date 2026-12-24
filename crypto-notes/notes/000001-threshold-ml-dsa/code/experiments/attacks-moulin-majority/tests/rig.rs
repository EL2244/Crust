//! The machines and the coordinator of this crate run honest sessions, with the layer off and on.
use attacks_moulin_majority::desk::{Branch, End, Session, keyed, phase, run};
use attacks_moulin_majority::world::{World, forges, life};
use attacks_moulin_majority::{NEVER, algebra, framed};
use harness::stock;
use moulin_majority::Abort;
use moulin_majority::committee::Task;

fn a_whole_life(sealed: bool) {
    let w = World::new("rig", 10, sealed);
    let (on, made) = keyed(&w, 3, 5, 0);
    let moving = Session::reshare(&w, &on, 0, &[1, 2, 4], &w.committee(5, 5..10), 5);
    let moved = run(&w, &moving, &[life(0); 8], &mut |_, _| {});
    let End::Key(to, by) = &moved.end else { panic!("{}", moved.end.told()) };
    assert!(
        *by == [5, 6, 7, 8, 9] && w.holds(5).unwrap().name == to.name && w.holds(0).unwrap().name == on.name
    );
    for (on, first, task) in [
        (&on, 0, Task::batch(&on, &[1, 2, 3, 4, 5], 4, 2, 3)),
        (to, 5, Task::batch(to, &[1, 2, 3, 4, 5], 4, 0, 0)),
    ] {
        let session = Session::batch(&w, on, first, task.unwrap());
        let mut ran = run(&w, &session, &vec![life(1); session.machines.len()], &mut |_, _| {});
        let End::Batch(batch) = &mut ran.end else { panic!("{}", ran.end.told()) };
        let (left, holders) = (batch.left(), batch.ch.group.size());
        assert_eq!(ran.processes[0].sign(&batch.request(&left, b"\0\0", &[]), b"\0\0"), Err(Abort::Task));
        w.approve(&session.machines, &framed(b"one"));
        let signed = phase(&mut ran.processes[..holders], batch, &left, &framed(b"one"), &mut |_, _| {});
        assert!(signed.stopped.is_none() && !signed.signatures.is_empty());
        stock::assert_verifies(on.key.bytes(), b"", b"one", &signed.signatures[0]);
        stock::assert_refused(on.key.bytes(), b"", NEVER, &signed.signatures[0]);
    }
    // Copies repeat each recorded message, and a corrupt machine forms the tags that its process sent.
    for ran in [&made, &moved] {
        let (record, last) = (&ran.record, ran.record.session.machines.len() - 1);
        let mut branch = Branch::copies(ran, &[0, last], 1);
        for round in &record.rounds[..record.rounds.len() - 1] {
            assert!(branch.beside(round) == round.wire);
            let stored = branch.step(record, |_| {});
            assert_eq!(stored.is_err(), branch.round == record.rounds.len());
        }
        w.corrupt(record.session.machines[last]);
        let (mut ch, round) = (ran.processes[last].channel_inside(&record.session.task), &record.rounds[2]);
        let n = round.fields.iter().position(|f| f.name == b"dealt").unwrap();
        ch.view = round.view;
        assert!(round.sent[last].windows(32).any(|x| x == ch.tag(&round.fields[n].name, last, 0, &[])));
    }
    // The judge takes f + 1 shares, and not f.
    assert!(!w.forges_from(&on, &[], &[4]) && !w.forges_from(to, &[], &[9]));
    w.corrupt(0);
    assert!(w.forges_from(&on, &[], &[0, 4]));
    let shares = [0, 4].map(|i| w.inside(i).share.unwrap().mod_q.to_vec());
    assert!(forges(on.key.bytes(), &algebra::through(&[1, 5], &shares, 0)));
}

#[test]
fn a_whole_life_without_the_layer() {
    a_whole_life(false);
}

#[test]
fn a_whole_life_with_the_layer() {
    a_whole_life(true);
}
