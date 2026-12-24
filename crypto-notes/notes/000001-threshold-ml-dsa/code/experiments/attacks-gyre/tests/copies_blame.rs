//! The runs of proofs/resets-gyre.md, section 7: an honest coordinator of the variant at 5 of 7 with f = 2, beside
//! cheaters or twins.
use attacks_gyre::outcome::{event, line, under};
use attacks_gyre::switch::Switch::{self, *};
use attacks_gyre::variant::member::Stage;
use attacks_gyre::variant::message::*;
use attacks_gyre::variant::online::request;
use attacks_gyre::variant::world::{Process, Record, World};
use attacks_gyre::variant::{Coordinator, Event, Kind};
use harness::stock;

type Cheat = fn(&mut World, &mut Process, &[u8]) -> Option<Vec<u8>>;

/// The kind of the message with this number in a delivery.
fn kind_at(delivery: &[u8], number: u32) -> Option<u8> {
    let word = |at: usize| u32::from_le_bytes(delivery[at..at + 4].try_into().unwrap());
    let mut at = 0;
    while at < delivery.len() && word(at) != number {
        at += 8 + word(at + 4) as usize;
    }
    delivery.get(at + 8).copied()
}

fn lack(number: u32) -> Option<Vec<u8>> {
    Some([&[LACK], &number.to_le_bytes()[..]].concat())
}

/// Says that it stops at the next message, if that is of this kind at this stage.
fn stops(world: &mut World, p: &mut Process, delivery: &[u8], kind: u8, stage: Stage) -> Option<Vec<u8>> {
    let (seen, here) = (world.inside(p).seen, world.inside(p).stage == stage);
    if here && kind_at(delivery, seen) == Some(kind) { lack(seen) } else { world.step(p, delivery).ok() }
}

fn lacks_an_opening(world: &mut World, p: &mut Process, delivery: &[u8]) -> Option<Vec<u8>> {
    stops(world, p, delivery, OPENED, Stage::ShownFirst)
}

fn lacks_the_first_echo(world: &mut World, p: &mut Process, delivery: &[u8]) -> Option<Vec<u8>> {
    stops(world, p, delivery, ECHOED, Stage::EchoedView)
}

fn declines(world: &mut World, p: &mut Process, delivery: &[u8]) -> Option<Vec<u8>> {
    stops(world, p, delivery, SIGN_APPROVED, Stage::Locked)
}

fn false_part(world: &mut World, p: &mut Process, delivery: &[u8]) -> Option<Vec<u8>> {
    let mut answer = world.step(p, delivery).ok()?;
    answer[1..].iter_mut().take((world.inside(p).seen == 4) as usize).for_each(|byte| *byte ^= 1);
    Some(answer)
}

fn false_shares_after_the_lock(world: &mut World, p: &mut Process, delivery: &[u8]) -> Option<Vec<u8>> {
    let mut answer = world.step(p, delivery).ok()?;
    if answer[0] == SHARES && world.inside(p).stage != Stage::ShownEnds {
        answer[1] ^= 1;
    }
    Some(answer)
}

/// Keeps the book, and gives its liars and the silent among the first parties.
fn note(record: &mut Record, batch: &Coordinator, listed: usize) -> String {
    *record.book() = batch.book().clone();
    let marked = |marks: &[bool]| (1..=listed).filter(|&i| marks[i - 1]).collect::<Vec<_>>();
    format!("liars {:?}, silent {:?}", marked(&batch.book().lied), marked(&batch.book().silent))
}

/// Batches of six attempts, each asked for up to this many messages with signed approvals, until three have failed or
/// one has named the cheaters and a batch has then ended well. Marks of silence on the last parties stand for a cap on
/// the list.
fn signing(cheaters: &[u32], listed: usize, messages: u8, cheat: Cheat) -> String {
    let (mut world, mut record, sharing) = World::keyed(5, 7, 2, cheaters, "copies blame");
    (listed..7).for_each(|i| record.book().silent[i] = true);
    let (task, approvers) = (record.task(Kind::Sign, Some(&sharing), 6, 1), [1, 2, 5, 6, 7]);
    let (mut failed, mut signed) = (0, 0);
    loop {
        let mut processes = world.join_all(&record, &task);
        let mut batch = world.open(&record, &task, &processes).unwrap();
        let mut event = world.serve(&mut batch, &mut processes, cheat);
        for (party, delivery) in batch.outgoing().into_iter().filter(|_| matches!(event, Event::Ready)) {
            world.step(&mut processes[party as usize - 1], &delivery).unwrap();
        }
        for _ in 0..messages {
            if matches!(event, Event::Ready | Event::Signature(..)) && batch.attempts_left() > 0 {
                let approvals = approvers.map(|i| world.approval(&record, i, &sharing.key, b"", &[signed]));
                assert!(batch.sign(&request(b"", &[signed]).unwrap(), &approvers, &approvals));
                event = world.serve(&mut batch, &mut processes, cheat);
                if let Event::Signature(sig, _) = &event {
                    stock::assert_verifies(sharing.key.encoded(), b"", &[signed], sig);
                    signed += 1;
                }
            }
        }
        let (marks, fails) =
            (note(&mut record, &batch, listed), matches!(event, Event::Failed | Event::Declined));
        failed += fails as usize;
        if failed == 3 || (!fails && signed > 0 && record.book().lied.contains(&true)) {
            return world.outcome(&format!("{failed} failed, {marks}, {signed} signed"));
        }
    }
}

/// Batches of a key generation or a resharing until one ends well, or three have failed. The host opens a further batch
/// after a failure past the lock, as the third rule allows.
fn once(kind: Kind, cheat: Cheat) -> String {
    let (mut world, mut record, sharing) = World::keyed(5, 7, 2, &[3, 4], "copies blame");
    let next = world.next_record(&[0, 1, 2, 3, 4, 5, 6], 5, 2, &record, &sharing);
    let mut task = record.moving(&sharing, &next);
    if kind == Kind::Keygen {
        record = world.record(&[0, 1, 2, 3, 4, 5, 6], 5, 2);
        task = record.task(kind, None, 0, 0);
    }
    let (mut failed, mut locked) = (0, 0);
    loop {
        let mut processes = world.join_all(&record, &task);
        let mut batch = world.open(&record, &task, &processes).unwrap();
        let fails = matches!(world.serve(&mut batch, &mut processes, cheat), Event::Failed);
        let lock = if kind == Kind::Keygen { OPENED } else { ECHOED };
        locked += batch.log.iter().any(|entry| entry.common[0] == lock) as usize;
        failed += fails as usize;
        let marks = note(&mut record, &batch, 7);
        if !fails || failed == 3 {
            return world.outcome(&format!("{failed} failed, {marks}, {locked} passed the lock"));
        }
    }
}

/// A rule of the coordinator dropped and kept, under link tags and quorums that bear two copies. It gives whether
/// three batches failed with no mark once the rule was dropped.
fn rule(name: &str, rule: Switch, play: impl Fn() -> String + Sync) -> bool {
    let run = |drop| under(&[(LinkTags, 1), (Copies, 2), (rule, drop)], &play);
    let (without, with) = (run(1), run(0));
    line("copies_blame", name, &format!("dropped: {without} | kept: {with}"));
    assert!(with.as_bytes()[0] <= b'1' && with.contains("liars [3, 4]"));
    without.starts_with("3 failed, liars [], silent []")
}

/// The cheaters stop at an opening, so the batch signs one message and lacks their tags at the next echo. In a
/// resharing the answers that lack are tags of an echo, and B.7's own count calls for signatures.
#[test]
fn the_first_rule() {
    assert!(rule("two lack an opening", FirstRule, || signing(&[3, 4], 7, 2, lacks_an_opening)));
    assert!(!rule("two lack the first echo of a resharing", FirstRule, || once(
        Kind::Reshare,
        lacks_the_first_echo
    )));
}

#[test]
fn the_second_rule() {
    assert!(rule("two decline an approved message", SecondRule, || signing(&[3, 4], 7, 1, declines)));
}

#[test]
fn a_lower_cap_loses_blame() {
    let run = |listed| {
        under(&[(LinkTags, 1), (Copies, 2)], || signing(&[3, 4], listed, 1, false_shares_after_the_lock))
    };
    let (five, seven) = (run(5), run(7));
    line("copies_blame", "two send false shares", &format!("five listed: {five} | seven listed: {seven}"));
    assert!(five.starts_with("3 failed, liars [], silent []") && seven.starts_with("0 failed, liars [3, 4]"));
}

/// The replay holds no key of tags, and still names the sender of a false part alone.
#[test]
fn a_false_part_is_named() {
    let outcome = under(&[(LinkTags, 1), (Copies, 2)], || signing(&[3], 7, 1, false_part));
    line("copies_blame", "one sends a false part", &outcome);
    assert!(outcome.starts_with("1 failed, liars [3], silent []"));
}

#[test]
fn a_key_generation_passes_the_lock_twice() {
    let stop: Cheat = |world, p, delivery| {
        world.step(p, delivery).ok().filter(|_| world.inside(p).stage != Stage::EchoedUse)
    };
    let run = |copies| under(&[(LinkTags, 1), (Copies, copies)], || once(Kind::Keygen, stop));
    let (two, none) = (run(2), run(0));
    line(
        "copies_blame",
        "two stop at the echo of the use",
        &format!("quorums above T: {two} | quorums at T: {none}"),
    );
    assert!(two.contains("2 passed") && none.contains("1 passed"));
}

/// Party 3 says at both echoes and both openings of an attempt that it lacks the tags, and goes on once it has
/// signatures. It takes the ends, since nobody reads that reply. With quorums at T, B.7 calls in the round for ends alone.
#[test]
fn a_lack_draws_signatures_with_no_name() {
    let run = || {
        let (mut world, record, sharing) = World::keyed(5, 7, 2, &[3], "copies blame");
        let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
        let mut processes = world.join_all(&record, &task);
        let mut batch = world.open(&record, &task, &processes).unwrap();
        let (mut lacked, mut asked) = (Vec::new(), 0);
        let mut cheat = |world: &mut World, p: &mut Process, delivery: &[u8]| {
            let seen = world.inside(p).seen;
            if matches!(kind_at(delivery, seen), Some(ECHOED | OPENED)) && !lacked.contains(&seen) {
                lacked.push(seen);
                return lack(seen);
            }
            asked += kind_at(delivery, u32::MAX).is_some() as usize;
            world.step(p, delivery).ok()
        };
        assert!(matches!(world.serve(&mut batch, &mut processes, &mut cheat), Event::Ready));
        for (party, delivery) in batch.outgoing() {
            world.step(&mut processes[party as usize - 1], &delivery).unwrap();
        }
        processes.iter_mut().for_each(|p| _ = world.approve(p, b"", b"m"));
        assert!(batch.sign(&request(b"", b"m").unwrap(), &[], &[]));
        assert!(matches!(
            world.serve(&mut batch, &mut processes, &mut cheat),
            Event::Signature(..) | Event::Exhausted(_)
        ));
        let named = batch.book().lied.iter().filter(|&&mark| mark).count();
        world.outcome(&format!("lacks {}, calls for signatures {asked}, named {named}", lacked.len()))
    };
    let (two, none) = (under(&[(LinkTags, 1), (Copies, 2)], run), under(&[(LinkTags, 1)], run));
    line("copies_blame", "one lacks tags", &format!("quorums above T: {two} | quorums at T: {none}"));
    assert!(two.starts_with("lacks 4, calls for signatures 4, named 0"));
}

/// Party 1 is honest. A twin of it misses a round, and then answers in its place.
#[test]
fn a_stale_twin_is_named() {
    event(
        "copies_blame",
        "twins answer in turn",
        &[(LinkTags, 1), (Copies, 1)],
        "liars [1], silent [1]",
        |copied| {
            let (mut world, record, sharing) = World::keyed(5, 7, 2, &[], "copies blame");
            let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
            let mut processes = world.join_all(&record, &task);
            let mut batch = world.open(&record, &task, &processes).unwrap();
            (0..3).for_each(|_| _ = world.round(&mut batch, &mut processes, |_, _, _| None));
            let twin = copied.then(|| world.copy(&processes[0]));
            world.round(&mut batch, &mut processes, |_, _, _| None);
            twin.into_iter().for_each(|twin| processes[0] = twin);
            world.serve(&mut batch, &mut processes, |_, _, _| None);
            let (liars, silent) = world.named(&record, batch.book());
            world.outcome(&format!("liars {liars:?}, silent {silent:?}"))
        },
    );
}
