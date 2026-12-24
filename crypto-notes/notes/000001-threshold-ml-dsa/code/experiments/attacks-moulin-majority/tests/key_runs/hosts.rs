//! Withheld replies, marks, key files and restored disks. A mark here has no tag, as in the specification. The crate's
//! module for hosts tags it under a key of the host, so there a writer of the disk alone cannot plant one. A restored
//! disk stands for the whole disk, which holds no newer key file.
use crate::{FORMS, batch, made};
use attacks_moulin_majority::desk::{At, End, Ran, Session, phase, run, wrap};
use attacks_moulin_majority::world::{World, life};
use attacks_moulin_majority::{framed, play};
use moulin_majority::committee::Shared;
use moulin_majority::coordinator::Turn;
use moulin_majority::key_file;
use moulin_majority::wire::TAG;

/// Hands the reply that the coordinator holds to these places alone.
fn deliver(ran: &mut Ran, places: &[usize]) {
    let (r, last) = (ran.record.rounds.len(), ran.record.rounds.last().unwrap());
    let outer = wrap(
        &ran.record.session.task,
        &last.group,
        r,
        last.reply.clone(),
        &last.wire,
        &mut last.view.clone(),
    );
    places.iter().for_each(|&i| drop(ran.processes[i].round(&outer.to(i)).unwrap()));
}

fn told(end: &End) -> String {
    if let End::Party(0, i, _) = end { format!("party {} refuses the task", i + 1) } else { end.told() }
}

#[test]
fn one_reply_spends_a_description() {
    for (sealed, form) in FORMS {
        for (to, due) in [(&[0][..], "party 1 refuses the task"), (&[], "3 parties report")] {
            let w = World::new("withheld", 3, sealed);
            let mut session = Session::keygen(&w, &w.committee(3, 0..3), 0);
            session.hold = Some(27);
            deliver(&mut run(&w, &session, &[life(0); 3], &mut |_, _| {}), to);
            session.hold = None;
            let next = told(&run(&w, &session, &[life(1); 3], &mut |_, _| {}).end);
            play(&format!("the reply of round 27 to {} of 3, then a new run, {form}", to.len()), next, due);
        }
    }
}

/// The key file of a sharing from a batch on a set, or the first refusal.
fn signed_file(w: &World, on: &Shared, old: &[u8], first: usize, set: &[u8]) -> Result<Vec<u8>, String> {
    let mut ran = batch(w, on, first, set, 8, &vec![life(9); set.len()]);
    let End::Batch(desk) = &mut ran.end else { panic!() };
    let left = desk.left();
    let (mut online, request) = key_file::ask(desk, set, &left, &key_file::report(on, old)).unwrap();
    let mut sent = Vec::new();
    for (p, i) in ran.processes.iter_mut().zip(set) {
        sent.push(Some(
            p.sign_key_file(&request, old).map_err(|_| format!("party {i} refuses the key file"))?,
        ));
    }
    loop {
        match online.round(desk, &sent).ok().unwrap() {
            Turn::Done(signatures, _) => return Ok(key_file::write(on, old, &signatures[0])),
            Turn::Reply(reply) => {
                sent = (0..set.len()).map(|i| ran.processes[i].phase(0, &reply.to(i)).ok()).collect()
            }
        }
    }
}

/// The cheater then stays away, so the three honest parties are the one set that can sign.
#[test]
fn one_cheater_blocks_the_key_file() {
    for (sealed, form) in FORMS {
        for (true_tags, due) in [(2, "party 3 refuses the key file"), (3, "a valid key file")] {
            let w = World::new("blocked file", 4, sealed);
            w.corrupt(3);
            let ran =
                run(&w, &Session::keygen(&w, &w.committee(3, 0..4), 0), &[life(0); 4], &mut |record, at| {
                    if let (At::Sent(sent), 28) = (at, record.rounds.len()) {
                        (true_tags..3).for_each(|i| sent[3][TAG * i] ^= 1);
                    }
                });
            let End::Key(on, _) = &ran.end else { panic!() };
            let file = signed_file(&w, on, &[], 0, &[1, 2, 3]).map(|file| key_file::read(&file).is_some());
            let name = format!("true tags on stored to {true_tags} of 3 honest parties, threshold 3, {form}");
            play(
                &name,
                file.map_or_else(|stop| stop, |valid| if valid { "a valid key file" } else { "none" }.into()),
                due,
            );
        }
    }
}

/// A move from 3 of 3 to 3 of 5, in which the reply of round 6 reaches two honest new parties and the corrupt one.
#[test]
fn planted_marks() {
    for (sealed, form) in FORMS {
        for (planted, due) in [
            (true, "3 old parties retire, and 2 honest parties hold a share at threshold 3"),
            (false, "party 1 refuses the key file"),
        ] {
            let w = World::new("marks", 8, sealed);
            let (on, ..) = made(&w, 3, 3);
            w.corrupt(7);
            let mut session = Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..8), 3);
            session.hold = Some(6);
            deliver(&mut run(&w, &session, &[life(0); 8], &mut |_, _| {}), &[3, 4, 7]);
            [3, 4].into_iter().filter(|_| planted).for_each(|i| w.plant_mark(i));
            let outcome = signed_file(&w, &w.holds(7).unwrap(), &on.name, 3, &[1, 2, 5]).map(|file| {
                let retired = (0..3).filter(|&i| w.take_key_file(i, &file)).count();
                let left = (0..7).filter(|&i| w.holds(i).is_some()).count();
                format!("{retired} old parties retire, and {left} honest parties hold a share at threshold 3")
            });
            let name = format!(
                "a key file before all have stored, {} marks, {form}",
                if planted { "planted" } else { "no" }
            );
            play(&name, outcome.unwrap_or_else(|stop| stop), due);
        }
    }
}

/// A party with an empty disk refuses the task.
#[test]
fn restored_disks_undo_erasure() {
    let w = World::new("restored", 6, true);
    let (on, ..) = made(&w, 3, 3);
    let backups = [0, 1, 2].map(|i| w.backup(i));
    let moved = run(
        &w,
        &Session::reshare(&w, &on, 0, &[1, 2, 3], &w.committee(3, 3..6), 3),
        &[life(0); 6],
        &mut |_, _| {},
    );
    let End::Key(to, _) = &moved.end else { panic!() };
    let file = signed_file(&w, to, &on.name, 3, &[1, 2, 3]).unwrap();
    assert!((0..3).all(|i| w.take_key_file(i, &file)));
    w.approve(&[0, 1, 2], &framed(b"one"));
    for (name, due) in [("erased", "party 1 refuses the task"), ("restored", "the old committee signs")] {
        let mut ran = batch(&w, &on, 0, &[1, 2, 3], 8, &[life(1); 3]);
        let mut outcome = told(&ran.end);
        if let End::Batch(desk) = &mut ran.end {
            let left = desk.left();
            let signed = phase(&mut ran.processes, desk, &left, &framed(b"one"), &mut |_, _| {}).signatures;
            assert!(harness::stock::verifies(on.key.bytes(), b"", b"one", &signed[0]));
            outcome = "the old committee signs".into();
        }
        play(&format!("a batch of the retired committee on {name} disks"), outcome, due);
        (0..3).for_each(|i| w.restore(i, &backups[i]));
    }
}
