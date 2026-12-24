//! Plays in which an honest coordinator puts a mark on parties that keep the rules.
use attacks_gyre::desk::tags_at;
use attacks_gyre::finish::DIGIT_VALUES;
use attacks_gyre::member::Stage;
use attacks_gyre::message::*;
use attacks_gyre::online::request;
use attacks_gyre::outcome::{dropped, event};
use attacks_gyre::switch::Switch;
use attacks_gyre::transport::put_objection;

use attacks_gyre::world::{Post, Process, Record, World};
use attacks_gyre::{Coordinator, Event, Kind};

fn by_the_rules(world: &mut World, p: &mut Process, delivery: &[u8]) -> Option<Vec<u8>> {
    world.step(p, delivery).ok()
}

/// The honest parties that the book marks, and how the batch ended.
fn verdict(world: &World, record: &Record, batch: &Coordinator, event: &Event) -> String {
    let end = match event {
        Event::Key(..) => "a key",
        Event::Signature(..) => "a signature",
        Event::Failed => "a failed batch",
        _ => panic!("another end"),
    };
    let all: Vec<_> = (1..).zip(&batch.book().lied).filter(|x| *x.1).map(|x| x.0).collect();
    match world.named(record, batch.book()) {
        (liars, _) if !liars.is_empty() => {
            world.outcome(&format!("honest parties named as liars: {liars:?}, {end}"))
        }
        (_, silent) => {
            world.outcome(&format!("no honest liar, honest silent {silent:?}, liars {all:?}, {end}"))
        }
    }
}

/// All members approve a message, and the coordinator asks for a signature.
fn ask(world: &mut World, batch: &mut Coordinator, processes: &mut [Process]) {
    processes.iter_mut().for_each(|p| _ = world.approve(p, b"", b"approved"));
    assert!(batch.sign(&request(b"", b"approved").unwrap(), &[], &[]));
}

/// Key generation at 3 of 4, where party 4 sends no hello. Party 2 sends false tags, and signs truly on request.
fn false_tags() -> String {
    let mut world = World::new(4, &[1], "false tags");
    let record = world.record(&[0, 1, 2, 3], 3, 1);
    let task = record.task(Kind::Keygen, None, 0, 0);
    let mut processes: Vec<_> = (1..=3).map(|party| world.join(&record, &task, party).unwrap()).collect();
    let mut batch = world.open(&record, &task, &processes).unwrap();
    let event = world.serve(&mut batch, &mut processes, |world, p, delivery| {
        let mut answer = world.step(p, delivery).ok()?;
        if answer[0] == TAGS {
            answer[1..].fill(0);
        }
        Some(answer)
    });
    verdict(&world, &record, &batch, &event)
}

#[test]
fn a_name_below_a_checked_quorum() {
    dropped("blame", "unchecked-quorum", &[Switch::UncheckedQuorum], "honest parties named", false_tags);
}

/// At 3 of 4, party 4 passes the test, locks, and answers the request to sign with an objection to party 1.
fn late_objection() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[4], "late objection");
    let task = record.task(Kind::Sign, Some(&sharing), 16, 8);
    let mut processes = world.join_all(&record, &task);
    let mut batch = world.open(&record, &task, &processes).unwrap();
    world.serve(&mut batch, &mut processes, by_the_rules);
    ask(&mut world, &mut batch, &mut processes);
    let mut objection = vec![OBJECT];
    put_objection(&mut objection, &world.own(&record, 4).0.identity, record.committee(), 4, 1, &[0; 64]);
    let event = world.serve(&mut batch, &mut processes, |world, p, delivery| {
        let answer = world.step(p, delivery).unwrap();
        Some(if answer[0] == TAGS { objection.clone() } else { answer })
    });
    verdict(&world, &record, &batch, &event)
}

#[test]
fn an_objection_after_the_lock() {
    dropped(
        "blame",
        "late-objection",
        &[Switch::LateObjection],
        "no honest liar, honest silent [1],",
        late_objection,
    );
}

/// At 5 of 7 with f = 2, party 5 stops before the lock. Parties 6 and 7 send no valid tag at the first opening. Party 6
/// sends its true vector and signs nothing. Party 7 sends a vector with one false value, and signs it on request.
fn false_vectors() -> String {
    let (mut world, record, sharing) = World::keyed(5, 7, 2, &[6, 7], "false vectors");
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let mut processes = world.join_all(&record, &task);
    let mut batch = world.open(&record, &task, &processes).unwrap();
    world.serve(&mut batch, &mut processes, by_the_rules);
    processes.remove(4);
    ask(&mut world, &mut batch, &mut processes);
    let event = world.serve(&mut batch, &mut processes, |world, p, delivery| {
        if delivery.get(8) == Some(&ATTEST) {
            (p.party == 7).then_some(())?;
            let asked = delivery[9..].try_into().unwrap();
            let signature = world.own(&record, p.party).0.identity.sign_any(STATEMENT, &asked, &[0; 64]);
            return Some([&[ATTESTED], &signature[..]].concat());
        }
        let mut answer = world.step(p, delivery).ok()?;
        if answer[0] == SHARES && world.inside(p).stage == Stage::ShownFirst {
            answer[1] ^= (p.party == 7) as u8;
            answer[tags_at(DIGIT_VALUES)..].fill(0);
        }
        Some(answer)
    });
    verdict(&world, &record, &batch, &event)
}

#[test]
fn tags_of_all_senders() {
    dropped("blame", "relay-all", &[Switch::RelayAll], "honest parties named", false_vectors);
}

/// A signing batch at 3 of 4 locks, with no corrupt party. While the lock is on its way to party 1, this party may be
/// shown the proof of a move that another coordinator ran.
fn notices(moved: bool) -> String {
    let mut world = World::new(8, &[], "notices");
    let mut record = world.record(&[0, 1, 2, 3], 3, 1);
    let sharing = world.keygen(&mut record).unwrap();
    let task = record.task(Kind::Sign, Some(&sharing), 16, 8);
    let mut processes = world.join_all(&record, &task);
    let (mut batch, mut post) = (world.open(&record, &task, &processes).unwrap(), Post::default());
    world.serve(&mut batch, &mut processes, by_the_rules);
    if moved {
        let next = world.next_record(&[4, 5, 6, 7], 3, 1, &record, &sharing);
        let proof = world.reshare(&record, &sharing, &next).unwrap().1;
        world.erase_with_notice(&mut post, &record, &processes[0], &record.moving(&sharing, &next), &proof);
    }
    world.round_by_post(&mut post, &mut batch, &mut processes, false);
    ask(&mut world, &mut batch, &mut processes);
    let event = by_post(&mut world, &mut post, &mut batch, &mut processes);
    let holders = world.holders(&record, &sharing.name);
    let gone: Vec<_> = holders.into_iter().filter(|&party| batch.book().gone[party as usize - 1]).collect();
    let head = match (gone.is_empty(), batch.book().silent[0]) {
        (false, _) => format!("holders struck off the list: {gone:?}"),
        (_, true) => "party 1 is named as silent".into(),
        _ => "no false mark".into(),
    };
    format!("{head}; {}", verdict(&world, &record, &batch, &event))
}

#[test]
fn a_notice_that_is_a_bare_end() {
    dropped("blame", "notice-kept", &[Switch::NoticeKept], "holders struck off", || notices(false));
    dropped("blame", "notice-second", &[Switch::NoticeSecond], "party 1 is named", || notices(true));
}

/// The delivery of the first sums to party 1, and the batch before it.
fn at_first_sums(world: &mut World, record: &Record, kind: Kind) -> (Coordinator, Vec<Process>, Vec<u8>) {
    let task = record.task(kind, None, 0, 0);
    let mut processes = world.join_all(record, &task);
    let mut batch = world.open(record, &task, &processes).unwrap();
    while batch.outgoing()[0].1[8] != SUMS {
        world.round(&mut batch, &mut processes, by_the_rules);
    }
    let delivery = batch.outgoing().remove(0).1;
    (batch, processes, delivery)
}

/// Key generation at 3 of 4. Party 4 brings party 1 other sums ahead of the coordinator, and else follows the rules.
#[test]
fn a_stolen_process() {
    event("blame", "a corrupt member delivers", &[], "honest parties named", |stolen| {
        let mut world = World::new(4, &[3], "stolen");
        let record = world.record(&[0, 1, 2, 3], 3, 1);
        let (mut batch, mut processes, mut sums) = at_first_sums(&mut world, &record, Kind::Keygen);
        // Party 4 gets the same message. It swaps the first two values of 23 bits, which are both squares.
        let (a, b) = (u64::from_le_bytes(sums[9..17].try_into().unwrap()), (1 << 23) - 1);
        let swapped = a & !((1 << 46) - 1) | (a & b) << 23 | a >> 23 & b;
        sums[9..17].copy_from_slice(&swapped.to_le_bytes());
        if stolen {
            world.intrude(&mut processes[0], &sums).unwrap();
        }
        let event = world.serve(&mut batch, &mut processes, by_the_rules);
        verdict(&world, &record, &batch, &event)
    });
}

/// No party is corrupt. Two batches of one task run side by side, and the sums of one reach party 1 in the other.
#[test]
fn a_channel_for_two_processes() {
    event("blame", "a delivery of another batch", &[], "honest parties named", |crossed| {
        let mut world = World::new(4, &[], "crossed");
        let record = world.record(&[0, 1, 2, 3], 3, 1);
        let (mut batch, mut processes, _) = at_first_sums(&mut world, &record, Kind::Keygen);
        let (_, _, other) = at_first_sums(&mut world, &record, Kind::Keygen);
        if crossed {
            world.intrude(&mut processes[0], &other).unwrap();
        }
        let event = world.serve(&mut batch, &mut processes, by_the_rules);
        verdict(&world, &record, &batch, &event)
    });
}

/// The rounds of a batch through the host of its coordinator.
fn by_post(world: &mut World, post: &mut Post, batch: &mut Coordinator, processes: &mut [Process]) -> Event {
    loop {
        match world.round_by_post(post, batch, processes, true) {
            Event::Continue => {}
            event => return event,
        }
    }
}

/// No party is corrupt. One reply of party 1 misses its round, and all others come in time.
#[test]
fn a_late_reply() {
    dropped("blame", "old-replies", &[Switch::OldReplies], "honest parties named", || {
        let mut world = World::new(4, &[], "old reply");
        let record = world.record(&[0, 1, 2, 3], 3, 1);
        let (mut batch, mut processes, _) = at_first_sums(&mut world, &record, Kind::Keygen);
        let mut post = Post::default();
        post.late = Some(1);
        let event = by_post(&mut world, &mut post, &mut batch, &mut processes);
        verdict(&world, &record, &batch, &event)
    });
}

/// No party is corrupt. Two batches of one task open, and the dealing of party 1 in one reaches the host in the other.
#[test]
fn a_reply_of_another_process() {
    dropped("blame", "any-process", &[Switch::AnyProcess], "honest parties named", || {
        let mut world = World::new(4, &[], "stray reply");
        let record = world.record(&[0, 1, 2, 3], 3, 1);
        let task = record.task(Kind::Keygen, None, 0, 0);
        let (mut processes, mut others) = (world.join_all(&record, &task), world.join_all(&record, &task));
        let (mut batch, mut post) = (world.open(&record, &task, &processes).unwrap(), Post::default());
        let list = world.open(&record, &task, &others).unwrap().outgoing().remove(0).1;
        let dealing = world.step(&mut others[0], &list).unwrap();
        world.stray(&mut post, &batch, &others[0], dealing);
        let event = by_post(&mut world, &mut post, &mut batch, &mut processes);
        verdict(&world, &record, &batch, &event)
    });
}
