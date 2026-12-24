//! Attacks on progress, naming and approvals, each with a twin that shows the plain case.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::Held;
use gyre::coordinator::{Book, Coordinator, Event};
use gyre::field::{Shares, inverses};
use gyre::may_erase_abandoned;
use gyre::message::*;
use gyre::online::{approval_statement, request};
use gyre::poly::{combine, weights};
use gyre::task::{ID_SIG_BYTES, Kind, Share, Task};
use gyre::transport::put_objection;
use gyre::wire::{packed_len, unpack};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::ring::{Poly, centre, intt, mul, ntt, sub};
use net::{Cheat, Group, Net, Party, Plot};

fn parties(marks: &[bool]) -> Vec<usize> {
    (1..=marks.len()).filter(|&s| marks[s - 1]).collect()
}

/// Rounds until an event other than Continue, or None after the limit.
fn drive(
    net: &mut Net,
    meter: &mut Meter,
    group: &mut Group,
    batch: &mut Coordinator,
    limit: usize,
) -> Option<Event> {
    for _ in 0..limit {
        let event = net.round(meter, group, batch);
        group.book = batch.book().clone();
        if !matches!(event, Event::Continue) {
            return Some(event);
        }
    }
    None
}

/// One batch of key generation beside cheaters: its rounds if it ends with a key within 60, and the book.
fn keygen(
    t: usize,
    n: usize,
    f: usize,
    cheats: &[(usize, Option<Cheat>, Option<Plot>)],
) -> (Option<u64>, Vec<usize>, Vec<usize>) {
    let (mut meter, mut net) = (Meter::new(n), Net::new(n, Seeds::Fixed("stall")));
    let mut group = net.group(&(0..n).collect::<Vec<_>>(), t, f);
    for &(i, cheat, plot) in cheats {
        (net.parties[i].cheat, net.parties[i].plot) = (cheat, plot);
    }
    meter.begin(Phase::Keygen);
    let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
    let event = drive(&mut net, &mut meter, &mut group, &mut batch, 60);
    let rounds = matches!(event, Some(Event::Key(..))).then(|| meter.of(Phase::Keygen).rounds);
    (rounds, parties(&group.book.lied), parties(&group.book.silent))
}

/// Answers an empty delivery with the largest count.
const CLAIMS_ALL: Plot = |_, delivery| delivery.is_empty().then(|| vec![SEEN, 255, 255, 255, 255]);
/// Answers the list, or also the test, and then nothing.
const AFTER_START: Cheat = |_, delivery, answer| (delivery.get(8) == Some(&START)).then_some(answer);
const AFTER_TEST: Cheat =
    |_, delivery, answer| matches!(delivery.get(8), Some(&START | &TEST)).then_some(answer);

#[test]
fn silence_in_turns_ends_in_a_key() {
    // Two parties fall silent, and claim on each empty delivery to have taken all that was sent.
    let (rounds, lied, silent) =
        keygen(5, 7, 2, &[(2, Some(AFTER_START), Some(CLAIMS_ALL)), (3, Some(AFTER_TEST), Some(CLAIMS_ALL))]);
    assert!(
        rounds.is_some() && lied == [3, 4] && silent.iter().all(|p| lied.contains(p)),
        "{rounds:?} {lied:?} {silent:?}"
    );
    // The twin: plain silence.
    let (rounds, lied, silent) =
        keygen(5, 7, 2, &[(2, Some(AFTER_START), None), (3, Some(AFTER_TEST), None)]);
    assert!(rounds.is_some() && lied.is_empty() && silent == [3, 4]);
}

/// Gives K answers that hold parts, and then none. It comes back, and only its mark keeps it off later lists.
fn quiet<const K: usize>(p: &mut Party, _: &[u8], answer: Vec<u8>) -> Option<Vec<u8>> {
    let parts = answer[0] == PARTS && answer.len() > 1;
    if parts {
        p.notes.push(Vec::new());
    }
    (!parts || p.notes.len() <= K).then_some(answer)
}

#[test]
fn parties_that_take_turns_without_a_false_byte_end_in_a_key() {
    let cheats = [
        (3, Some(quiet::<0> as Cheat), None),
        (4, Some(quiet::<1> as Cheat), None),
        (5, Some(quiet::<2> as Cheat), None),
    ];
    let (rounds, lied, _) = keygen(7, 10, 3, &cheats);
    assert!(rounds.is_some() && lied.is_empty(), "{rounds:?}");
    assert!(keygen(7, 10, 3, &[]).0 < rounds);
}

/// False tags toward party 1 at the echo of the view.
const FALSE_TAG: Cheat = |_, delivery, mut answer| {
    if answer[0] == TAGS && delivery[8] == SUMS {
        answer[1..33].fill(0);
    }
    Some(answer)
};
const FALSE_PART_AND_TAG: Cheat = |p, delivery, mut answer| {
    if answer[0] == PARTS && p.notes.is_empty() {
        p.notes.push(Vec::new());
        answer[1] ^= 1;
    }
    FALSE_TAG(p, delivery, answer)
};
const LATE_AT_THE_ECHO: Cheat = |p, delivery, answer| {
    let late = answer[0] == TAGS && delivery[8] == SUMS && p.notes.is_empty();
    if late {
        p.notes.push(Vec::new());
    }
    (!late).then_some(answer)
};

#[test]
fn an_honest_party_in_time_is_never_dropped() {
    for late in [false, true] {
        let (mut meter, mut net) = (Meter::new(7), Net::new(7, Seeds::Fixed("names")));
        let mut group = net.group(&[0, 1, 2, 3, 4, 5, 6], 5, 2);
        (net.parties[5].cheat, net.parties[6].cheat) = (Some(FALSE_PART_AND_TAG), Some(FALSE_TAG));
        net.parties[4].cheat = late.then_some(LATE_AT_THE_ECHO);
        meter.begin(Phase::Keygen);
        let task = Net::task(&group, Kind::Keygen, None, 0, 0);
        let mut key = false;
        for _ in 0..5 {
            // A party that was late once is silent until the caller, short of T, clears the marks.
            let Some(mut batch) = net.open(&mut meter, &group, &task) else {
                group.book.silent.fill(false);
                continue;
            };
            let event = drive(&mut net, &mut meter, &mut group, &mut batch, 200).expect("the batch ends");
            net.parties[4].cheat = None;
            assert!(!group.book.lied[0] && !group.book.silent[0], "late {late}: {:?}", group.book);
            key = matches!(event, Event::Key(..));
            if key {
                break;
            }
        }
        assert!(key && parties(&group.book.lied).iter().all(|&p| p > 5), "late {late}");
    }
}

/// A locked batch of 16 attempts at 3 of 4, with four signed approvals of a request, good or with one bit changed.
fn approvals(label: &'static str) -> (Meter, Net, Group, Coordinator, Vec<u8>, Vec<Vec<u8>>) {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed(label)));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 16, 1);
    let batch = net.prepare(&mut meter, &mut group, &task).unwrap();
    let body = request(b"context", b"y").unwrap();
    let what = approval_statement(&group.committee.name(), &sharing.key, &body);
    let sigs = (0..4).map(|s| net.parties[s].identity.sign_any(APPROVAL, &what, &[s as u8; 64])).collect();
    (meter, net, group, batch, body, sigs)
}

#[test]
fn the_coordinator_relays_only_true_approvals() {
    let (mut meter, mut net, mut group, mut batch, body, sigs) = approvals("approvals 1");
    let mut spoiled = sigs[1..].to_vec();
    spoiled[2][100] ^= 1;
    assert!(!batch.sign(&body, &[2, 3, 4], &spoiled) && !batch.sign(&body, &[2, 3], &sigs[1..3]));
    assert!(!batch.sign(&body, &[2, 3, 3], &[sigs[1].clone(), sigs[2].clone(), sigs[2].clone()]));
    assert_eq!(batch.attempts_left(), 16);
    assert!(batch.sign(&body, &[2, 3, 4], &sigs[1..]));
    let made = loop {
        match drive(&mut net, &mut meter, &mut group, &mut batch, 80).unwrap() {
            Event::Signature(sig, _) => break sig,
            _ => assert!(batch.sign(&body, &[2, 3, 4], &sigs[1..])),
        }
    };
    let key = &net.parties[0].share.as_ref().unwrap().sharing.key;
    harness::stock::assert_verifies(key.encoded(), b"context", b"y", &made);
    assert!(parties(&group.book.lied).is_empty());
}

#[test]
fn signed_approvals_leave_the_callers_approval_alone() {
    for other_first in [false, true] {
        let (mut meter, mut net, mut group, mut batch, body, sigs) = approvals("pending");
        net.parties
            .iter_mut()
            .for_each(|p| assert!(p.member.as_mut().unwrap().approve(&group.committee.name(), b"", b"x")));
        if other_first {
            assert!(batch.sign(&body, &[1, 2, 3], &sigs[..3]));
            drive(&mut net, &mut meter, &mut group, &mut batch, 80).unwrap();
        }
        assert!(batch.sign(&request(b"", b"x").unwrap(), &[], &[]));
        let event = drive(&mut net, &mut meter, &mut group, &mut batch, 80).unwrap();
        assert!(matches!(event, Event::Signature(..) | Event::Exhausted(_)), "{other_first}");
    }
}

#[test]
fn approvals_cover_formed_requests_alone() {
    let (mut meter, mut net, mut group, mut batch, _, _) = approvals("forms");
    let key = net.parties[0].share.as_ref().unwrap().sharing.key.clone();
    for (body, formed) in
        [(vec![1, 0, 6, 9], false), (vec![7], false), (vec![0, 200, 1], false), (vec![0, 1, 7, 9], true)]
    {
        let what = approval_statement(&group.committee.name(), &key, &body);
        let sigs: Vec<_> =
            (1..4).map(|s| net.parties[s].identity.sign_any(APPROVAL, &what, &[9; 64])).collect();
        assert_eq!(batch.sign(&body, &[2, 3, 4], &sigs), formed);
        if formed {
            drive(&mut net, &mut meter, &mut group, &mut batch, 80).unwrap();
        }
    }
}

/// Online bytes to parties 1 and 4 over all attempts of a batch, and the book, with party 4 making a false claim.
fn online(claim: Option<Plot>, cheat: Option<Cheat>) -> (u64, u64, Vec<usize>, Vec<usize>) {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("counts")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 16, 1);
    let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
    (net.parties[3].plot, net.parties[3].cheat) = (claim, cheat);
    let mut number = 0u64;
    while batch.attempts_left() > 0 && number < 40 {
        net.sign(&mut meter, &mut group, &mut batch, &number.to_le_bytes());
        number += 1;
    }
    let tally = meter.of(Phase::Online);
    (tally.received[0], tally.received[3], parties(&group.book.lied), parties(&group.book.silent))
}

#[test]
fn claims_of_counts_that_cannot_be_are_named() {
    let silent: Cheat = |_, _, _| None;
    let none: Plot = |_, delivery| delivery.is_empty().then(|| vec![SEEN, 0, 0, 0, 0]);
    // It goes on truly for eight rounds, then claims to lack the first message of the phase.
    let lacks: Plot = |p, delivery| {
        if p.notes.is_empty() {
            p.notes.push(delivery[..4].to_vec());
        }
        p.notes.push(Vec::new());
        (p.notes.len() > 9).then(|| [&[LACK][..], &p.notes[0]].concat())
    };
    let (first, fourth, ..) = online(None, None);
    // It is silent, and then claims one message more than it was sent.
    let ahead: Cheat = |_, _, answer| (answer[0] == SEEN).then(|| vec![SEEN, answer[1] + 1, 0, 0, 0]);
    for (claim, cheat) in [(Some(none), Some(silent)), (None, Some(ahead)), (Some(lacks), None)] {
        let (_, bytes, lied, _) = online(claim, cheat);
        assert!(lied == [4] && bytes < 2 * fourth, "{bytes} against {first} and {fourth}");
    }
    // The twin: a party that is silent and then says what it took is not named.
    let (_, _, lied, _) = online(None, Some(|_, _, answer| (answer[0] == SEEN).then_some(answer)));
    assert!(lied.is_empty());
}

#[test]
fn a_flood_of_frames_costs_one_step() {
    let (mut meter, mut net) = (Meter::new(5), Net::new(5, Seeds::Fixed("flood")));
    let mut group = net.group(&[0, 1, 2, 3, 4], 5, 2);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut batch =
        net.open(&mut meter, &group, &Net::task(&group, Kind::Sign, Some(&sharing), 8, 1)).unwrap();
    net.round(&mut meter, &group, &mut batch);
    net.round(&mut meter, &group, &mut batch);
    let again = |count: u32| {
        let body = [AGAIN, 5, 1, 2, 3, 4, 5, 5, 1, 2, 3, 4, 5];
        (0..count)
            .flat_map(|k| [&(2 + k).to_le_bytes()[..], &(body.len() as u32).to_le_bytes(), &body].concat())
            .collect::<Vec<u8>>()
    };
    let time = |net: &mut Net, count| {
        let start = std::time::Instant::now();
        let answer = net.parties[0].step(&again(count)).unwrap();
        (start.elapsed(), answer)
    };
    let (one, first) = time(&mut net, 1);
    let (many, last) = time(&mut net, 100);
    assert_eq!(first.len(), last.len());
    assert!(many < 10 * one, "{many:?} against {one:?}");
}

#[test]
fn replies_may_come_in_any_order() {
    for reversed in [false, true] {
        let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("order")));
        let group = net.group(&[0, 1, 2, 3], 3, 1);
        let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
        let event = loop {
            let deliveries = batch.outgoing();
            let mut replies: Vec<_> =
                deliveries.iter().map(|(p, d)| (*p, net.parties[*p as usize - 1].step(d).ok())).collect();
            if reversed {
                replies.reverse();
            }
            let event = batch.incoming(replies);
            if !matches!(event, Event::Continue) {
                break event;
            }
        };
        assert!(
            matches!(event, Event::Key(..))
                && parties(&batch.book().lied).is_empty()
                && parties(&batch.book().silent).is_empty()
        );
    }
}

#[test]
fn one_record_makes_one_key() {
    use gyre::member::Member;
    let mut net = Net::new(4, Seeds::Fixed("one key"));
    let group = net.group(&[0, 1, 2, 3], 3, 1);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    // Two batches of key generation under one record run side by side, each in a member of its own.
    let mut runs = Vec::new();
    for fresh in [1u8, 2] {
        let joined: Vec<_> = (0..4)
            .map(|k| {
                Member::join(
                    &net.parties[k].identity,
                    task.clone(),
                    k as u32 + 1,
                    &group.links[k],
                    Held::Nothing,
                    &[fresh; 64],
                )
                .unwrap()
            })
            .collect();
        let hellos: Vec<_> = joined.iter().map(|pair| Some(pair.1.clone())).collect();
        let coordinator = Coordinator::new(task.clone(), group.book.clone(), &hellos).unwrap();
        runs.push((joined.into_iter().map(|pair| pair.0).collect::<Vec<_>>(), coordinator));
    }
    for (members, coordinator) in &mut runs {
        loop {
            let replies = coordinator
                .outgoing()
                .into_iter()
                .map(|(p, d)| {
                    (p, members[p as usize - 1].step(Some(&net.parties[p as usize - 1].identity), &d).ok())
                })
                .collect();
            if !matches!(coordinator.incoming(replies), Event::Continue) {
                break;
            }
        }
    }
    // The first share is stored under the seed, and it bars the second.
    for k in 0..4 {
        let (share, certificate) = runs[0].0[k].take_share(Held::Nothing).unwrap();
        assert!(!certificate.is_empty() && runs[1].0[k].take_share(Held::Whole(&share)).is_none());
    }
}

#[test]
fn a_share_is_taken_once_under_a_seed() {
    use gyre::newcomer::receive;
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("twice")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut next = net.group(&[0, 1, 2, 3], 3, 1);
    net.link(&mut next, sharing.name, group.committee.name());
    let task = gyre::task::Task {
        target: Some(next.committee.clone()),
        ..Net::task(&group, Kind::Reshare, Some(&sharing), 0, 0)
    };
    let (a, b) = (
        net.until(&mut meter, &mut group, &task).unwrap().0.gifts(),
        net.until(&mut meter, &mut group, &task).unwrap().0.gifts(),
    );
    let (p, link) = (&net.parties[0], &next.links[0]);
    let old = p.share.as_ref().unwrap();
    let take = |held, gift: &[u8]| receive(&p.identity, &task, 1, link, held, gift, &[0; 64]);
    let first = take(Held::Nothing, &a[0].1).unwrap().0;
    // The old share lies under another seed, and is no excuse; the new one bars a second name.
    assert!(take(Held::Whole(old), &b[0].1).is_err() && take(Held::Whole(&first), &b[0].1).is_err());
    assert!(take(Held::Nothing, &b[0].1).is_ok());
}

#[test]
fn a_split_resharing_erases_nothing() {
    use gyre::newcomer::{may_erase, receive};
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("split")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut next = net.group(&[0, 1, 2, 3], 3, 1);
    net.link(&mut next, sharing.name, group.committee.name());
    let task = gyre::task::Task {
        target: Some(next.committee.clone()),
        ..Net::task(&group, Kind::Reshare, Some(&sharing), 0, 0)
    };
    let (a, b) = (
        net.until(&mut meter, &mut group, &task).unwrap().0,
        net.until(&mut meter, &mut group, &task).unwrap().0,
    );
    // Two parties take the gifts of one batch, two those of the other, and each sends its receipt.
    let mut receipts = Vec::new();
    for k in 0..4 {
        let gifts = if k < 2 { a.gifts() } else { b.gifts() };
        let p = &net.parties[k];
        receipts.push(
            receive(
                &p.identity,
                &task,
                k as u32 + 1,
                &next.links[k],
                Held::Nothing,
                &gifts[k].1,
                &[k as u8; 64],
            )
            .unwrap()
            .1,
        );
    }
    // No proof lets a party erase its old share, so T of them still sign under it.
    for batch in [&a, &b] {
        let proof = batch.erasure_proof(&receipts).unwrap();
        assert!(net.parties.iter().all(|p| !may_erase(p.share.as_ref().unwrap(), &task, &proof)));
    }
    let sign = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
    assert!(net.prepare(&mut meter, &mut group, &sign).is_some());
}

#[test]
fn a_key_counts_on_f_plus_one_certificates() {
    use gyre::task::certified;
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("certified")));
    let group = net.group(&[0, 1, 2, 3], 3, 1);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut batch = net.open(&mut meter, &group, &task).unwrap();
    let Some(Event::Key(sharing, holders, certificates)) =
        drive(&mut net, &mut meter, &mut group.clone(), &mut batch, 80)
    else {
        panic!("a key")
    };
    let list = |parties: &[u32], sigs: &[&Vec<u8>]| {
        [
            vec![parties.len() as u8],
            parties.iter().map(|&p| p as u8).collect(),
            sigs.iter().flat_map(|s| s.to_vec()).collect(),
        ]
        .concat()
    };
    assert_eq!(holders, [1, 2, 3, 4]);
    assert!(certified(&task, &sharing, &list(&[1, 2], &[&certificates[0], &certificates[1]])));
    assert!(!certified(&task, &sharing, &list(&[1], &[&certificates[0]])));
    assert!(!certified(&task, &sharing, &list(&[2, 1], &[&certificates[1], &certificates[0]])));
    assert!(!certified(&task, &sharing, &list(&[1, 2], &[&certificates[0], &certificates[0]])));
    let mut other = (*sharing).clone();
    other.name[0] ^= 1;
    assert!(!certified(&task, &other, &list(&[1, 2], &[&certificates[0], &certificates[1]])));
    let sign = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    assert!(!certified(&sign, &sharing, &list(&[1, 2], &[&certificates[0], &certificates[1]])));
}

#[test]
fn a_message_that_nobody_takes_leaves_the_batch_whole() {
    let (mut meter, mut net, mut group, mut batch, body, signed) = approvals("declined");
    assert!(batch.sign(&body, &[], &[]));
    assert!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Declined));
    assert!(parties(&group.book.lied).is_empty() && parties(&group.book.silent).is_empty());
    assert!(batch.sign(&body, &[1, 2, 3], &signed[..3]));
    let event = net.drive(&mut meter, &mut group, &mut batch);
    assert!(matches!(event, Event::Signature(..) | Event::Exhausted(..)));
}

#[test]
fn books_merge_without_repeats() {
    let book = |lied, objections: &[[u8; 2]]| {
        let mut book = gyre::Book::new(&[0; 64], 4, 2);
        (book.lied[lied], book.silent[lied + 1], book.gone[3 - lied]) = (true, true, true);
        book.objections = objections.iter().map(|pair| [&pair[..], &[0; ID_SIG_BYTES]].concat()).collect();
        book
    };
    let mut one = book(0, &[[1, 2], [2, 3], [4, 1]]);
    assert!(one.merge(&book(2, &[[1, 3], [2, 3], [4, 2]])));
    assert_eq!([&one.lied, &one.silent, &one.gone].map(|marks| parties(marks)), [[1, 3], [2, 4], [2, 4]]);
    let pairs: Vec<_> = one.objections.iter().map(|objection| &objection[..2]).collect();
    assert_eq!(pairs, [[1, 2], [1, 3], [2, 3], [4, 1], [4, 2]]);
}

/// One round in which a test may change each reply.
fn step(
    net: &mut Net,
    batch: &mut Coordinator,
    mut change: impl FnMut(u32, &[u8], Option<Vec<u8>>) -> Option<Vec<u8>>,
) -> Event {
    let reply = |(p, d): (u32, Vec<u8>)| (p, change(p, &d, net.parties[p as usize - 1].step(&d).ok()));
    let replies = batch.outgoing().into_iter().map(reply).collect();
    batch.incoming(replies)
}

#[test]
fn one_echo_does_not_end_a_declined_batch() {
    for echoers in [1, 2] {
        let (mut meter, mut net, mut group, mut batch, body, sigs) = approvals("echo");
        (4 - echoers..4).for_each(|i| {
            assert!(net.parties[i].member.as_mut().unwrap().approve(&group.committee.name(), b"", b"x"))
        });
        assert!(batch.sign(&request(b"", b"x").unwrap(), &[], &[]));
        let event = step(&mut net, &mut batch, |_, _, answer| answer);
        // With two echoes, fewer than T members are left.
        assert_eq!(matches!(event, Event::Declined), echoers == 1);
        assert_eq!(batch.sign(&body, &[2, 3, 4], &sigs[1..]), echoers == 1);
        if echoers == 1 {
            assert!(matches!(
                net.drive(&mut meter, &mut group, &mut batch),
                Event::Signature(..) | Event::Exhausted(..)
            ));
        }
        assert!(parties(&batch.book().lied).is_empty());
    }
}

#[test]
fn a_late_echo_of_a_struck_request_names_no_honest_party() {
    let (_, mut net, group, mut batch, body, sigs) = approvals("late echo");
    assert!(net.parties[0].member.as_mut().unwrap().approve(&group.committee.name(), b"", b"x"));
    assert!(batch.sign(&request(b"", b"x").unwrap(), &[], &[]));
    // An empty reply counts as silence.
    let event = step(&mut net, &mut batch, |p, _, answer| if p == 1 { Some(Vec::new()) } else { answer });
    assert!(matches!(event, Event::Declined) && batch.sign(&body, &[2, 3, 4], &sigs[1..]));
    let (mut held, mut done) = (None, false);
    for _ in 0..80 {
        // Party 4 says once that it lacks the echo, and then sends its true answer.
        let event = step(&mut net, &mut batch, |p, d, answer| {
            if p != 4 || done || d.get(8) != Some(&ECHOED) {
                return answer;
            }
            done = held.is_some();
            if done {
                held.clone()
            } else {
                std::mem::replace(&mut held, answer).or(Some([&[LACK], &d[..4]].concat()))
            }
        });
        if !matches!(event, Event::Continue) {
            break;
        }
    }
    assert!(done && parties(&batch.book().lied).is_empty() && parties(&batch.book().silent) == [1]);
}

#[test]
fn an_empty_reply_to_a_request_to_attest_is_silence() {
    let (_, mut net, _, mut batch, body, sigs) = approvals("empty");
    assert!(batch.sign(&body, &[2, 3, 4], &sigs[1..]));
    for _ in 0..4 {
        step(&mut net, &mut batch, |p, d, answer| match d.get(8) {
            Some(&ECHOED) if p > 2 => Some([&[LACK], &d[..4]].concat()),
            Some(&ATTEST) if p == 1 => Some(Vec::new()),
            _ => answer,
        });
    }
    assert!(!batch.book().lied[0] && batch.book().silent[0]);
}

#[test]
fn an_objection_counts_once_beside_another_batch() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("merge")));
    let group = net.group(&[0, 1, 2, 3], 3, 1);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let mut objection = Vec::new();
    put_objection(&mut objection, &net.parties[0].identity, &group.committee, 1, 4, &[0; 64]);
    for (against, named) in [(4, false), (3, true)] {
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        step(&mut net, &mut batch, |_, _, answer| answer);
        let mut other = group.book.clone();
        other.objections.push(objection.clone());
        assert!(batch.merge(&other));
        let mut own = vec![OBJECT];
        put_objection(&mut own, &net.parties[0].identity, &group.committee, 1, against, &[1; 64]);
        step(&mut net, &mut batch, |p, _, answer| if p == 1 { Some(own.clone()) } else { answer });
        // The same objection again is no second one, and one against another dealer passes f = 1.
        assert_eq!((batch.book().lied[0], batch.book().objections.len()), (named, 1));
    }
}

/// The book of a signing batch in which party 1 has objected to this dealer.
fn objected(net: &mut Net, meter: &mut Meter, group: &Group, task: &Task, against: u32) -> gyre::Book {
    let mut batch = net.open(meter, group, task).unwrap();
    step(net, &mut batch, |_, _, answer| answer);
    let mut own = vec![OBJECT];
    put_objection(&mut own, &net.parties[0].identity, &group.committee, 1, against, &[0; 64]);
    step(net, &mut batch, |p, _, answer| if p == 1 { Some(own.clone()) } else { answer });
    assert!(parties(&batch.book().lied).is_empty() && batch.book().objections.len() == 1);
    batch.book().clone()
}

#[test]
fn objections_of_batches_side_by_side_count_at_the_merge() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("side by side")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let (task, clean) = (Net::task(&group, Kind::Sign, Some(&sharing), 1, 1), group.book.clone());
    // The same objection twice stays within f = 1, and objections to two dealers pass it.
    for (against, named) in [(4, vec![]), (3, vec![1])] {
        group.book = clean.clone();
        let mut joined = objected(&mut net, &mut meter, &group, &task, 4);
        assert!(joined.merge(&objected(&mut net, &mut meter, &group, &task, against)));
        assert_eq!(parties(&joined.lied), named);
        group.book = joined;
        let next = net.open(&mut meter, &group, &task).unwrap();
        assert_eq!(next.outgoing().len(), 4 - named.len());
    }
}

#[test]
fn a_batch_goes_on_without_a_member_that_a_merge_names() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("named at a merge")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let (task, clean) = (Net::task(&group, Kind::Sign, Some(&sharing), 2, 1), group.book.clone());
    let books = [3, 4].map(|against| objected(&mut net, &mut meter, &group, &task, against));
    // The merge comes after each number of rounds up to the lock.
    for rounds in 0.. {
        group.book = clean.clone();
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        let mut round = || matches!(step(&mut net, &mut batch, |_, _, answer| answer), Event::Continue);
        if !(0..rounds).all(|_| round()) {
            assert!(rounds > 10);
            break;
        }
        assert!(books.iter().all(|book| batch.merge(book)));
        assert!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Ready));
        assert_eq!((parties(&group.book.lied), parties(&group.book.silent)), (vec![1], vec![]));
    }
}

#[test]
fn an_abandoned_name_goes_on_the_receipts_of_the_next() {
    let (mut meter, mut net) = (Meter::new(12), Net::new(12, Seeds::Fixed("abandon")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut moved = |net: &mut Net, from: usize| {
        let mut next = net.group(&[from, from + 1, from + 2, from + 3], 3, 1);
        net.link(&mut next, sharing.name, group.committee.name());
        let mut task = Net::task(&group, Kind::Reshare, Some(&sharing), 0, 0);
        task.target = Some(next.committee.clone());
        let batch = net.until(&mut meter, &mut group, &task).unwrap().0;
        let take = |k: usize| {
            let me = &net.parties[from + k].identity;
            gyre::receive(
                me,
                &task,
                k as u32 + 1,
                &next.links[k],
                Held::Nothing,
                &batch.gifts()[k].1,
                &[0; 64],
            )
            .unwrap()
        };
        let (shares, receipts): (Vec<_>, Vec<_>) = (0..4).map(take).unzip();
        let proof = batch.erasure_proof(&receipts).unwrap();
        (next.committee, task, shares, proof)
    };
    let ((given_up, first, kept, late), (record, task, new, proof)) =
        (moved(&mut net, 4), moved(&mut net, 8));
    assert!(may_erase_abandoned(&kept[0], &given_up, &task, &proof));
    let old = &gyre::Share::from_bytes(&net.parties[0].share.as_ref().unwrap().to_bytes()).unwrap();
    let mut spoiled = proof.clone();
    *spoiled.last_mut().unwrap() ^= 1;
    assert!(!may_erase_abandoned(&kept[0], &given_up, &task, &spoiled));
    assert!(
        !may_erase_abandoned(&new[0], &record, &task, &proof)
            && !may_erase_abandoned(&kept[0], &record, &task, &proof)
    );
    assert!(!may_erase_abandoned(old, &task.committee, &task, &proof));
    // The share must be of the record that is shown, and the record must take the same sharing.
    assert!(!may_erase_abandoned(&new[0], &given_up, &task, &proof));
    let (mut other, mut held) =
        (net.group(&[4, 5, 6, 7], 3, 1), gyre::Share::from_bytes(&kept[0].to_bytes()).unwrap());
    net.records = 0;
    for (origin, goes) in [([1; 64], false), (sharing.name, true)] {
        net.link(&mut other, origin, task.committee.name());
        held.committee = other.committee.name();
        assert_eq!(may_erase_abandoned(&held, &other.committee, &task, &proof), goes);
    }
    net.records = 100;
    // Two names of one record do not erase each other.
    let mut twin = gyre::Share::from_bytes(&new[0].to_bytes()).unwrap();
    twin.sharing.name[0] ^= 1;
    assert!(!may_erase_abandoned(&twin, &record, &task, &proof));
    // Late receipts for the name that was given up let no share of its successor go.
    assert!(!may_erase_abandoned(&new[0], &record, &first, &late));
    // Nor does a proof from strangers who pose as the old committee.
    let mut strangers = net.group(&[4, 5, 6, 7], 3, 1);
    for k in 0..4 {
        let (committee, link) = (strangers.committee.name(), Box::new(strangers.links[k].into()));
        let s1 = net.parties[k].share.as_ref().unwrap().s1.copy();
        let (sharing, party, form) = (sharing.clone(), k as u32 + 1, strangers.form);
        net.parties[4 + k].share = Some(gyre::Share { sharing, committee, party, form, s1, link });
    }
    let mut next = net.group(&[0, 1, 2, 3], 3, 1);
    net.link(&mut next, sharing.name, strangers.committee.name());
    let posed = gyre::Task {
        target: Some(next.committee.clone()),
        ..Net::task(&strangers, Kind::Reshare, Some(&sharing), 0, 0)
    };
    let batch = net.until(&mut meter, &mut strangers, &posed).unwrap().0;
    let receipt = |k: usize| {
        let me = &net.parties[k].identity;
        gyre::receive(me, &posed, k as u32 + 1, &next.links[k], Held::Nothing, &batch.gifts()[k].1, &[0; 64])
            .unwrap()
            .1
    };
    let forged = batch.erasure_proof(&(0..4).map(receipt).collect::<Vec<_>>()).unwrap();
    assert!(gyre::may_erase(net.parties[4].share.as_ref().unwrap(), &posed, &forged));
    assert!(!may_erase_abandoned(&new[0], &record, &posed, &forged));
}

#[test]
fn a_merge_that_leaves_no_group_marks_nobody() {
    for marked in [1, 2] {
        let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("no group")));
        let group = net.group(&[0, 1, 2, 3], 3, 1);
        let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
        let mut book = batch.book().clone();
        book.silent[..marked].fill(true);
        assert!(batch.merge(&book));
        let event = step(&mut net, &mut batch, |_, _, answer| answer);
        assert_eq!(matches!(event, Event::Failed), marked == 2);
        assert_eq!(parties(&batch.book().silent).len(), marked);
    }
}

#[test]
fn parties_that_erased_the_sharing_are_not_named() {
    let (mut meter, mut net, mut group, mut batch, body, sigs) = approvals("erased");
    let sharing = net.parties[0].share.as_ref().unwrap().sharing.clone();
    let mut next = net.group(&[0, 1, 2, 3], 3, 1);
    assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
    assert!(batch.sign(&body, &[2, 3, 4], &sigs[1..]));
    assert!(matches!(net.drive(&mut meter, &mut group, &mut batch), Event::Failed));
    let book = &batch.book();
    assert!(
        parties(&book.lied).is_empty() && parties(&book.silent).is_empty() && parties(&book.gone).len() == 4
    );
}

#[test]
fn a_false_claim_of_erasure_ends_a_place_in_later_lists() {
    for kind in [VOTED, ATTEST] {
        let (mut meter, mut net, mut group, _, _, _) = approvals("claim");
        let sharing = net.parties[0].share.as_ref().unwrap().sharing.clone();
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        // Party 4 complains, and then hides its seed, or its signature after party 3 claims to lack votes.
        let mut play = |p: u32, d: &[u8], answer| match d.get(8) {
            Some(&TEST) if p == 4 => Some(vec![COMPLAINT]),
            Some(&VOTED) if p == 3 && kind == ATTEST && d.len() < 500 => Some([&[LACK], &d[..4]].concat()),
            Some(&k) if p == 4 && k == kind => Some(vec![DONE]),
            _ => answer,
        };
        while matches!(step(&mut net, &mut batch, &mut play), Event::Continue) {}
        assert!(batch.book().gone[3] && !batch.book().silent[3] && !batch.book().lied[..2].contains(&true));
        group.book.gone = batch.book().gone.clone();
        assert!(!net.open(&mut meter, &group, &task).unwrap().outgoing().iter().any(|to| to.0 == 4));
    }
}

#[test]
fn a_coordinator_needs_a_valid_task_and_lists_of_its_size() {
    let mut net = Net::new(4, Seeds::Fixed("new"));
    let group = net.group(&[0, 1, 2, 3], 3, 1);
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    let hello = |k: usize| {
        let me = &net.parties[k].identity;
        gyre::Member::join(me, task.clone(), k as u32 + 1, &group.links[k], Held::Nothing, &[1; 64])
            .map(|joined| joined.1)
    };
    let hellos: Vec<_> = (0..4).map(hello).collect();
    let opens = |task: &gyre::Task, n, m: usize| {
        Coordinator::new(task.clone(), gyre::Book::new(&group.book.record, n, 1), &hellos[..m]).is_some()
    };
    let mut short = task.clone();
    short.committee.links[3].truncate(9);
    assert!(opens(&task, 4, 4) && !opens(&task, 3, 3) && !opens(&task, 3, 4) && !opens(&short, 4, 4));
}

/// The places at which the fields of a stored share and its digest begin, and the end.
const FIELDS: [usize; 10] = [0, 1, 65, 129, 161, 225, 226, 4642, 8322, 8386];

/// Stored bytes with the digest that fits their fields.
fn sealed(fields: &[u8]) -> Vec<u8> {
    [fields, &gyre::hash::digest(OF_STORED, fields)].concat()
}

/// The short vector, if there is one, that party 1 computes from a signature at 3 of 4. It takes its own share and the
/// points of psi that parties 1, 2 and 4 sent through the coordinator, and supposes that party 4 signed with zeros.
fn found_by_party_one(net: &mut Net, group: &mut Group, task: &Task) -> Option<Vec<u32>> {
    let (mut meter, width) = (Meter::new(4), 1280 + 1536);
    let sig = loop {
        group.book = Book::new(&group.book.record, 4, group.book.f);
        let mut batch = net.prepare(&mut meter, group, task).unwrap();
        for p in &mut net.parties {
            p.cheat = Some(|p, _, answer| {
                p.notes.push(answer.clone());
                Some(answer)
            });
        }
        let sig = net.sign(&mut meter, group, &mut batch, b"approved");
        net.parties.iter_mut().for_each(|p| p.cheat = None);
        if let Some(sig) = sig {
            break sig;
        }
    };
    let psi = |k: usize| {
        let long = |a: &&Vec<u8>| a[0] == SHARES && a.len() > packed_len(task.attempts * width);
        unpack(net.parties[k].notes.iter().find(long).unwrap(), 1, task.attempts * width).unwrap()
    };
    let (sent, own) = ([psi(0), psi(1), psi(3)], &net.parties[0].share.as_ref().unwrap().s1);
    let mut c = mldsa::sample::challenge(mldsa::Set::MlDsa65, &sig[..48]);
    ntt(&mut c);
    let over = inverses(&c.map(|x| mul(8, x)));
    (0..task.attempts).find_map(|attempt| {
        let part = |k: usize| Shares(sent[k][attempt * width..][..1280].to_vec());
        // The point that party 4 owed, less the one that it sent, is 8 c times its true share.
        let owed = combine(&weights(&[1, 2], 4), &[part(0), part(1)], 1280);
        let gap: Vec<u32> = (0..1280).map(|i| sub(owed.0[i], part(2).0[i])).collect();
        let divide = |row: &[u32]| {
            let mut row: Poly = row.try_into().unwrap();
            ntt(&mut row);
            (0..256).for_each(|i| row[i] = mul(row[i], over[i]));
            intt(&mut row);
            row
        };
        let point = Shares(gap.chunks(256).flat_map(divide).collect());
        let guess = combine(&weights(&[1, 4], 0), &[own.copy(), point], 1280);
        guess.0.iter().all(|&x| centre(x).abs() <= 4).then(|| guess.0.clone())
    })
}

#[test]
fn a_share_of_zeros_gives_the_key_and_does_not_load() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("torn")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 8, 8);
    let shares: Vec<_> = net.parties.iter().map(|p| p.share.as_ref().unwrap().s1.copy()).collect();
    let whole = net.parties[3].share.as_ref().unwrap().to_bytes();
    assert_eq!(whole.len(), FIELDS[9]);
    // The twin: the share as it was stored gives nothing.
    net.parties[3].share = Share::from_bytes(&whole);
    assert_eq!(found_by_party_one(&mut net, &mut group, &task), None);
    assert!(parties(&group.book.lied).is_empty());
    // A write that was torn in the last field. A reader with no test would take the share that the fields spell.
    let mut torn = whole.to_vec();
    torn[FIELDS[7]..FIELDS[8]].fill(0);
    net.parties[3].share = Share::from_bytes(&sealed(&torn[..FIELDS[8]]));
    let key = combine(&weights(&[1, 2], 0), &shares, 1280);
    assert_eq!(found_by_party_one(&mut net, &mut group, &task), Some(key.0.clone()));
    assert_eq!(parties(&group.book.lied), [4]);
    assert!(Share::from_bytes(&torn).is_none());
}

#[test]
fn damaged_shares_do_not_load() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("damage")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    group.form = gyre::Form::Wide;
    net.keygen(&mut meter, &mut group).unwrap();
    let whole = net.parties[1].share.as_ref().unwrap().to_bytes();
    assert!(Share::from_bytes(&whole).is_some() && sealed(&whole[..FIELDS[8]]) == *whole);
    let loads = |change: &dyn Fn(&mut [u8])| {
        let mut bytes = whole.to_vec();
        change(&mut bytes);
        assert_ne!(bytes, *whole);
        let fields = Share::from_bytes(&sealed(&bytes[..FIELDS[8]]));
        (Share::from_bytes(&bytes).is_some(), fields.is_some())
    };
    // Each change leaves fields that read well, so only the digest refuses it.
    for field in FIELDS.windows(2) {
        let (from, to) = (field[0], field[1]);
        assert_eq!(loads(&|bytes| bytes[from] ^= 1), (false, true), "{from}");
        assert_eq!(loads(&|bytes| bytes[to - 1] ^= 1), (false, true), "{to}");
        assert_eq!(loads(&|bytes| bytes[from..to].fill(0)), (false, true), "{from}");
        assert_eq!(loads(&|bytes| bytes[from..].fill(0)), (false, true), "{from}");
    }
    // Bytes of other lengths, with a digest that fits or without one.
    for len in [0, 1, 63, 64, FIELDS[8] - 1, FIELDS[8]] {
        assert!(Share::from_bytes(&whole[..len]).is_none());
        assert_eq!(Share::from_bytes(&sealed(&whole[..len])).is_some(), len == FIELDS[8]);
    }
    assert!(Share::from_bytes(&sealed(&whole[..FIELDS[8] + 1])).is_none());
    // A digest of another kind.
    for kind in 0..=u8::MAX {
        let fields = &whole[..FIELDS[8]];
        let bytes = [fields, &gyre::hash::digest(kind, fields)].concat();
        assert_eq!(Share::from_bytes(&bytes).is_some(), kind == 26);
    }
}

#[test]
fn a_share_that_another_party_wrote_does_not_join() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("written")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut next = net.group(&[0, 1, 2, 3], 3, 1);
    net.link(&mut next, sharing.name, group.committee.name());
    let sign = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    let moves = Task { kind: Kind::Reshare, target: Some(next.committee), ..sign.clone() };
    // Party 1 writes the stored bytes of party 4, with a share of zeros. All fields but the link seed are public.
    let written = |link: &[u8]| {
        let mut fields = net.parties[0].share.as_ref().unwrap().to_bytes()[..FIELDS[8]].to_vec();
        fields[0] = 4;
        fields[FIELDS[4]..FIELDS[5]].copy_from_slice(link);
        fields[FIELDS[7]..].fill(0);
        Share::from_bytes(&sealed(&fields)).unwrap()
    };
    let (me, link) = (&net.parties[3].identity, group.links[3]);
    for task in [sign, moves] {
        let joins =
            |share: &Share| gyre::Member::join(me, task.clone(), 4, &link, Held::Whole(share), &[1; 64]);
        assert!(joins(&written(&[0; 64])).is_none() && joins(&written(&group.links[0])).is_none());
        for at in [0, 31, 32, 63] {
            let mut near = link;
            near[at] ^= 1;
            assert!(joins(&written(&near)).is_none(), "{at}");
        }
        // The twins: the stored share joins, and so do the written bytes of one who knows the seed.
        assert!(joins(net.parties[3].share.as_ref().unwrap()).is_some() && joins(&written(&link)).is_some());
    }
}

#[test]
fn a_member_answers_under_its_own_identity_alone() {
    let frame = |number: u32, kind: u8, body: &[u8]| {
        [&number.to_le_bytes()[..], &(body.len() as u32 + 1).to_le_bytes(), &[kind], body].concat()
    };
    let signatures = [false, true].map(|slip| {
        let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("sibling")));
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        let session = gyre::member::shape_of(&task, &batch.outgoing()[0].1[9..]).unwrap().session;
        while matches!(net.round(&mut meter, &group, &mut batch), Event::Continue) {}
        // Parties 2 to 4 lock, and party 1 is asked to vote.
        let out = batch.outgoing();
        let at = u32::from_le_bytes(out[0].1[..4].try_into().unwrap());
        assert!((1..4).all(|i| net.parties[i].step(&out[i].1) == Ok(vec![DONE])));
        assert_eq!(net.parties[0].step(&frame(at, VOTE, &[])).unwrap()[0], TAGS);
        let vote = gyre::links::Topic { kind: ON_VOTE, session, view: [0; 64] }.on(&[0; 64]);
        let (ask, mut member) = (frame(u32::MAX, ATTEST, &vote), net.parties[0].member.take().unwrap());
        let sign = |i: usize| net.parties[i].identity.sign_any(STATEMENT, &vote, &[1; 64]);
        let voted = |two: &[u8]| frame(at + 1, VOTED, &[&[2, 2, 4][..], two, &sign(3)].concat());
        // The host of parties 1 and 2 passes the wrong identity, or one that no record lists.
        let stranger = gyre::Identity::new(&[9; 64]).unwrap();
        for other in [&net.parties[1].identity, &stranger].into_iter().filter(|_| slip) {
            for delivery in [&ask, &Vec::new(), &voted(&sign(1))] {
                assert_eq!(member.step(Some(other), delivery), Err(Abort::NotApproved));
            }
        }
        // The twin: the member signs under its own identity, and this is no vote of party 2.
        let own = Some(&net.parties[0].identity);
        let signature = member.step(own, &ask).unwrap();
        assert_eq!(signature[0], ATTESTED);
        assert_eq!(member.step(own, &voted(&signature[1..])).unwrap()[0], LACK);
        // A signature under the key of party 2 would have opened the seed of a batch that the others have locked.
        assert_eq!(member.step(own, &voted(&sign(1))).unwrap()[0], SEED);
        signature
    });
    // The refusals left the member as it was, with its count of calls.
    assert_eq!(signatures[0], signatures[1]);
}
