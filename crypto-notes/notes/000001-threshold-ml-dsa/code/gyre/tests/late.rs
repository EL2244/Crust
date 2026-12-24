//! Honest parties that are late or refuse are not named as liars.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::coordinator::Event;
use gyre::message::DONE;
use gyre::task::Kind;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use net::{Cheat, Net};
use std::sync::atomic::{AtomicUsize, Ordering};

fn parties(marks: &[bool]) -> Vec<usize> {
    (1..=marks.len()).filter(|&s| marks[s - 1]).collect()
}

static A: AtomicUsize = AtomicUsize::new(0);
static B: AtomicUsize = AtomicUsize::new(0);

#[test]
fn two_parties_late_once() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("late twice")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let a: Cheat = |_, _, answer| (A.fetch_add(1, Ordering::Relaxed) != 3).then_some(answer);
    let b: Cheat = |_, _, answer| (B.fetch_add(1, Ordering::Relaxed) != 7).then_some(answer);
    (net.parties[0].cheat, net.parties[1].cheat) = (Some(a), Some(b));
    meter.begin(Phase::Keygen);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut batch = net.open(&mut meter, &group, &task).unwrap();
    let event = net.drive(&mut meter, &mut group, &mut batch);
    assert!(
        matches!(event, Event::Failed)
            && parties(&group.book.lied).is_empty()
            && parties(&group.book.silent) == [1, 2]
    );
    assert!(net.keygen(&mut meter, &mut group).is_some(), "the host clears the marks");
}

#[test]
fn a_bare_end_names_nobody() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("bare")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    net.parties[3].cheat = Some(|_, _, answer| Some(if answer[0] == DONE { vec![DONE] } else { answer }));
    meter.begin(Phase::Keygen);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut batch = net.open(&mut meter, &group, &task).unwrap();
    let event = net.drive(&mut meter, &mut group, &mut batch);
    assert!(matches!(event, Event::Key(..)) && parties(&group.book.lied).is_empty(), "{:?}", group.book.lied);
}
