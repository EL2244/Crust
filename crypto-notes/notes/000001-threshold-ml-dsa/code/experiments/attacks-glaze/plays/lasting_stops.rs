//! Set-ups and calls of glaze-lasting that one party or the coordinator stops (specs/glaze-lasting.md, sections 11 and
//! 12). All parties run the sample host on the form for use, and set-ups run on the lattice engine.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "play/lead.rs"]
mod lead;

use common::host::{Ask, Disk};
use common::keys::{Signing, Source};
use common::play::{self, Play};
use glaze_joined::form::Form as Kind;
use glaze_lasting::member::Member;
use glaze_lasting::params::Form;
use glaze_lasting::setup::shape::LAST;
use harness::seed::Seeds;
use lead::{Change, Committee, NONE, report, said, session, sign};

fn state(all: &Committee) -> String {
    let counts = Vec::from_iter(all.disks.iter().map(|d| d.counts().expect("counts")[0]));
    format!("stores at {:?}, counts {counts:?}", all.stored())
}

/// At most so many runs, until one ends in another way than the first.
fn stopped(all: &mut Committee, most: usize, messages: Change, replies: Change) -> String {
    let first = all.set_up(messages, replies);
    let next = (1..most).map(|run| (run, all.set_up(messages, replies))).find(|x| x.1 != first);
    let (runs, then) = next.map_or((most, String::new()), |(run, end)| (run, format!("; then {end}")));
    format!("{runs} times {first}{then}")
}

fn drop_all(all: &mut Committee) {
    all.disks.iter_mut().for_each(|d| d.drop_store().expect("a drop"));
}

/// Row 148, 7 of 10. Party 3 cheats, and the second set signs without it. A word that makes callers drop their stores
/// is no message of the crate, so the play makes these drops itself.
#[test]
fn one_cheater() {
    let key = Signing::new(148, Kind::PLAIN, Source::Quick, Seeds::Fixed("attacks-glaze/stops"));
    let mut all = Committee::new(key.members(), Form::LATE);
    let spoil = |round, messages: &mut [Vec<u8>]| {
        let end = messages[3].len();
        (1..9).filter(|_| round == LAST).for_each(|k| messages[3][end - 32 * k] ^= 1);
    };
    report("party 3 spoils its last tags toward all but party 0", all.set_up(&spoil, NONE));
    report("the next start", format!("{}; {}", all.set_up(NONE, NONE), state(&all)));
    drop_all(&mut all);
    report("control, after the drops all follow the steps", all.set_up(NONE, NONE));
    let (set, mut disks) = (&key.sets[1], Vec::from_iter(all.disks.drain(..).map(Some)));
    let taken = set.iter().map(|&i| disks[i].take().expect("a disk")).collect();
    let mut p = Play::on((key.group.clone(), common::hosts(&key.group, taken, key.keys(1))), 3, 2);
    report(&format!("control, the set {set:?}"), sign(&mut p, &|_| ()));
    set.iter().zip(p.hosts).for_each(|(&i, h)| disks[i] = Some(h.disk));
    all.disks = disks.into_iter().flatten().collect();
    // Party 3 sets its disk aside with the store on it, and starts from another one.
    let _kept = std::mem::replace(&mut all.disks[3], Disk::memory());
    drop_all(&mut all);
    let silent = |_, messages: &mut [Vec<u8>]| messages[3].clear();
    report("the others drop, and party 3 is silent in each run", stopped(&mut all, 2000, &silent, NONE));
    report("at the end", state(&all));
}

fn five() -> Committee {
    let (group, keys) = play::keys(Kind::PLAIN, 5, 2, false);
    Committee::new(keys.iter().map(|k| Member::of(&group, k).expect("a member")).collect(), Form::LATE)
}

/// Row 207, 5 of 5, with no cheater among the parties.
#[test]
fn the_coordinator_alone() {
    let mut all = five();
    let last = |round, replies: &mut [Vec<u8>]| {
        replies[1..].iter_mut().filter(|_| round == LAST).for_each(Vec::clear)
    };
    report("the coordinator sends an empty last reply to all but party 0", all.set_up(NONE, &last));
    report("the next start", format!("{}; {}", all.set_up(NONE, NONE), state(&all)));
    let empty = |_, replies: &mut [Vec<u8>]| replies.iter_mut().for_each(Vec::clear);
    for (most, name) in [(2000, ""), (1023, "control, ")] {
        all = five();
        report(
            &format!("{name}on blank disks it sends empty first replies"),
            stopped(&mut all, most, NONE, &empty),
        );
        report(
            &format!("{name}then all follow the steps"),
            format!("{}; {}", all.set_up(NONE, NONE), state(&all)),
        );
    }
}

/// Row 207 on dealt stores. Each attempt passes the window here, so that only the coordinator makes calls fail.
#[test]
fn calls_that_fail() {
    let (group, keys) = play::keys(Kind::PLAIN, 5, 2, true);
    let members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
    let hosts = common::hosts(&group, common::dealt(Form::LATE, &members, &[3; 32]), keys);
    let mut p = Play::on((group, hosts), 3, 3);
    for bend in [0, 1] {
        p.again();
        session(&mut p, &|_| ()).expect("a ready pool");
        let parts = p.parts();
        let blocks = [p.scored(&parts, 0), p.scored(&parts, 1)];
        let mut request = blocks[0].prove_request(0, 0);
        request[20] ^= bend;
        let name = if bend == 0 { "control, a true call" } else { "a call with a false sum" };
        report(&format!("{name} on block 0 and group 0"), said(&p.ask(Ask::Prove, &[request])));
        for (b, group) in [(0, 1), (1, 0), (1, 1)].into_iter().filter(|_| bend == 1) {
            let call = blocks[b].prove_request(0, group);
            report(
                &format!("then a true call on block {b} and group {group}"),
                said(&p.ask(Ask::Prove, &[call])),
            );
        }
    }
    for bend in [0, 1] {
        p.again();
        session(&mut p, &|_| ()).expect("a ready pool");
        let parts = p.parts();
        let mut block = p.scored(&parts, 0);
        let mut request = p.proved(&mut block, 0).1;
        let at = request.len() - 9;
        request[at] ^= bend;
        let each = p.weighed(&block, &request);
        let end = said(&p.ask(Ask::Answer, &each));
        let (left, marks) = (p.pooled().iter().filter(|x| **x).count(), p.marks().concat().len());
        let name = if bend == 0 { "control, true differences" } else { "one false difference" };
        report(name, format!("{end}; {left} keep their pool, {marks} marks"));
    }
}
