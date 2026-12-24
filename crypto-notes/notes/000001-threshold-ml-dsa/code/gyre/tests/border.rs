//! Slips of a host at the border of the crate, each with a twin that shows the plain case.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::coordinator::{Book, Event};
use gyre::ext::kem_key;
use gyre::message::*;
use gyre::task::{Committee, ID_SIG_BYTES, Kind, Sharing, Task};
use gyre::transport::{link_statement, put_objection};
use gyre::{Held, Member, certified, receive};
use harness::Meter;
use harness::seed::Seeds;
use net::{Cheat, Group, Net};

fn parties(marks: &[bool]) -> Vec<usize> {
    (1..=marks.len()).filter(|&s| marks[s - 1]).collect()
}

/// A key of the first four of n parties, at 3 of 4.
fn keyed(label: &'static str, n: usize) -> (Meter, Net, Group, Sharing) {
    let (mut meter, mut net) = (Meter::new(n), Net::new(n, Seeds::Fixed(label)));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    (meter, net, group, sharing)
}

/// The task that moves the key to a new record of these parties.
fn moves(net: &mut Net, group: &Group, sharing: &Sharing, to: &[usize]) -> (Group, Task) {
    let mut next = net.group(to, 3, 1);
    net.link(&mut next, sharing.name, group.committee.name());
    let target = Some(next.committee.clone());
    (next, Task { target, ..Net::task(group, Kind::Reshare, Some(sharing), 0, 0) })
}

#[test]
fn a_book_of_another_size_is_not_merged() {
    for (n, taken) in [(3, false), (5, false), (0, false), (4, true)] {
        let (mut own, mut other) = (Book::new(&[1; 64], 4, 1), Book::new(&[1; 64], n, 1));
        other.silent.fill(true);
        other.objections = vec![objection(1, 2), objection(1, 3)];
        assert_eq!(own.merge(&other), taken);
        assert_eq!(own == Book::new(&[1; 64], 4, 1), !taken);
    }
}

/// An objection of the right length, as a book holds it.
fn objection(by: u8, against: u8) -> Vec<u8> {
    [&[by, against][..], &[0; ID_SIG_BYTES]].concat()
}

type Change = fn(&mut Book);

/// Changes of a book with two objections among four parties, and whether the book still serves its record.
const CHANGES: [(Change, bool); 19] = [
    (|_| {}, true),
    (|b| b.silent[3] = true, true),
    (|b| drop(b.objections.remove(0)), true),
    (|b| b.lied.truncate(3), false),
    (|b| b.silent.truncate(3), false),
    (|b| b.gone.truncate(3), false),
    (|b| b.lied.push(false), false),
    (|b| b.silent.push(false), false),
    (|b| b.gone.push(false), false),
    (|b| b.objections[0].truncate(1), false),
    (|b| b.objections[1].truncate(1), false),
    (|b| b.objections[0].push(0), false),
    (|b| b.objections[1].truncate(2), false),
    (|b| b.objections = vec![vec![1]], false),
    (|b| b.objections = vec![[objection(1, 4), vec![0]].concat()], false),
    (|b| b.objections.swap(0, 1), false),
    (|b| b.objections[1] = b.objections[0].clone(), false),
    (|b| b.f = 0, false),
    (|b| b.f = 2, false),
];

#[test]
fn a_book_out_of_form_or_with_another_f_is_refused() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("forms")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    for (by, against) in [(1, 4), (2, 4)] {
        let (mut record, me) = (Vec::new(), &net.parties[by as usize - 1].identity);
        put_objection(&mut record, me, &group.committee, by, against, &[0; 64]);
        group.book.objections.push(record);
    }
    let (task, whole) = (Net::task(&group, Kind::Keygen, None, 0, 0), group.book.clone());
    for (k, (change, serves)) in CHANGES.into_iter().enumerate() {
        let mut changed = whole.clone();
        change(&mut changed);
        let (mut own, mut other) = (whole.clone(), changed.clone());
        assert_eq!((own.merge(&changed), other.merge(&whole)), (serves, serves), "change {k}");
        assert!(serves || (own == whole && other == changed), "change {k}");
        group.book = whole.clone();
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        assert_eq!((batch.merge(&changed), batch.book()), (serves, &own), "change {k}");
        group.book = changed;
        assert_eq!(net.open(&mut meter, &group, &task).is_some(), serves, "change {k}");
    }
}

#[test]
fn a_merge_names_by_the_f_of_its_record() {
    for (f, named) in [(1, vec![1]), (2, vec![])] {
        let (mut own, mut other) = (Book::new(&[1; 64], 5, f), Book::new(&[1; 64], 5, f));
        (own.objections, other.objections) = (vec![objection(1, 2)], vec![objection(1, 3)]);
        assert!(own.merge(&other));
        assert_eq!(parties(&own.lied), named);
    }
}

#[test]
fn no_proof_of_a_move_comes_before_the_gifts() {
    let (mut meter, mut net, group, sharing) = keyed("proof", 8);
    let task = moves(&mut net, &group, &sharing, &[4, 5, 6, 7]).1;
    // All four give, or three, or two, which is f + 1 and too few for a newcomer.
    for givers in [4, 3, 2] {
        for p in &mut net.parties[givers..4] {
            p.cheat = Some(|_, _, answer| (answer[0] != GIVE).then_some(answer));
        }
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        let event = loop {
            assert!(batch.erasure_proof(&[]).is_none());
            match net.round(&mut meter, &group, &mut batch) {
                Event::Continue => {}
                other => break other,
            }
        };
        assert_eq!(matches!(event, Event::Gifts), givers > 2);
        assert_eq!(batch.erasure_proof(&[]).is_some(), givers > 2);
    }
}

#[test]
fn a_host_that_leaves_a_key_generation_is_silent() {
    for rounds in 1.. {
        let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("leaves")));
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        let mut batch = net.open(&mut meter, &group, &Net::task(&group, Kind::Keygen, None, 0, 0)).unwrap();
        if !(0..rounds).all(|_| matches!(net.round(&mut meter, &group, &mut batch), Event::Continue)) {
            assert!(rounds > 10);
            break;
        }
        // Party 1 gives its label up.
        net.renew(&mut Group { places: vec![0], ..group.clone() });
        assert!(net.parties[0].step(&[]).is_err());
        net.drive(&mut meter, &mut group, &mut batch);
        assert!(parties(&batch.book().lied).is_empty() && parties(&batch.book().gone).is_empty(), "{rounds}");
    }
    // The twin: a party that erases its share beside a signing batch says so, and is noted as gone.
    let (mut meter, mut net, mut group, sharing) = keyed("leaves", 8);
    let mut batch =
        net.open(&mut meter, &group, &Net::task(&group, Kind::Sign, Some(&sharing), 1, 1)).unwrap();
    let mut next = net.group(&[4, 5, 6, 7], 3, 1);
    assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
    net.drive(&mut meter, &mut group, &mut batch);
    assert!(parties(&batch.book().lied).is_empty() && parties(&batch.book().gone).len() == 4);
}

#[test]
fn damaged_bytes_keep_a_seed_taken() {
    // Party 1 starts again from whole bytes, from damaged bytes, or as a host that reads damage as a free seed.
    for (flip, slip, keys) in [(0, false, 1), (1, false, 1), (1, true, 2)] {
        let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("damage")));
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        let (task, clean, mut made) = (Net::task(&group, Kind::Keygen, None, 0, 0), group.book.clone(), 0);
        // Party 3 misses the first batch and party 2 the second. Party 4 is corrupt, and forgets its share.
        for absent in [2, 1] {
            group.book = clean.clone();
            group.book.silent[absent] = true;
            let Some(mut batch) = net.open(&mut meter, &group, &task) else { break };
            let Event::Key(sharing, holders, signed) = net.drive(&mut meter, &mut group, &mut batch) else {
                panic!("a key")
            };
            let list = [vec![3], holders.iter().map(|&p| p as u8).collect(), signed.concat()].concat();
            made += certified(&task, &sharing, &list) as usize;
            let mut stored = net.parties[0].share.as_ref().unwrap().to_bytes();
            stored[5000] ^= flip;
            net.parties[0].restart(&group.links[0], &stored);
            if slip {
                net.parties[0].damaged.clear();
            }
            net.parties[3].share = None;
        }
        assert_eq!(made, keys);
    }
}

#[test]
fn damaged_bytes_bar_each_call() {
    let (mut meter, mut net, mut group, sharing) = keyed("bars", 8);
    let whole = net.parties[0].share.as_ref().unwrap().to_bytes();
    let mut flipped = whole.clone();
    flipped[0] ^= 2;
    let stored = [None, Some(&whole[..]), Some(&flipped[..]), Some(&whole[1..]), Some(&[][..])];
    let held = stored.map(Held::read);
    assert!(matches!(held, [Held::Nothing, Held::Whole(_), Held::Damaged, Held::Damaged, Held::Damaged]));
    let (keygen, sign) =
        (Net::task(&group, Kind::Keygen, None, 0, 0), Net::task(&group, Kind::Sign, Some(&sharing), 1, 1));
    let (next, moves) = moves(&mut net, &group, &sharing, &[4, 5, 6, 7]);
    let gift = net.until(&mut meter, &mut group, &moves).unwrap().0.gifts().swap_remove(0).1;
    for (k, held) in held.iter().enumerate() {
        let join = |task: &Task| {
            Member::join(&net.parties[0].identity, task.clone(), 1, &group.links[0], held.as_ref(), &[1; 64])
        };
        assert_eq!([&keygen, &sign, &moves].map(|task| join(task).is_some()), [k == 0, k == 1, k == 1]);
        let me = &net.parties[4].identity;
        assert_eq!(receive(me, &moves, 1, &next.links[0], held.as_ref(), &gift, &[1; 64]).is_ok(), k == 0);
        // A fresh key, at the delivery that stores it.
        let mut other = Net::new(4, Seeds::Fixed("bars"));
        let fresh = other.group(&[0, 1, 2, 3], 3, 1);
        let mut batch = other.open(&mut meter, &fresh, &Net::task(&fresh, Kind::Keygen, None, 0, 0)).unwrap();
        let mut member = other.parties[0].member.take().unwrap();
        let taken = loop {
            let mut replies = Vec::new();
            for (p, delivery) in batch.outgoing() {
                let party = &mut other.parties[p as usize - 1];
                let own = |member: &mut Member| member.step(Some(&party.identity), &delivery);
                replies.push((p, if p == 1 { own(&mut member) } else { party.step(&delivery) }.ok()));
            }
            if replies[0].1 == Some(vec![DONE]) {
                break member.take_share(held.as_ref());
            }
            batch.incoming(replies);
        };
        assert_eq!(taken.is_some(), k == 0);
        assert!(member.take_share(Held::Nothing).is_none());
    }
}

#[test]
fn damaged_bytes_and_their_seeds_stay_at_a_move() {
    let (mut meter, mut net, mut group, sharing) = keyed("goes", 8);
    let mut stored = net.parties[0].share.as_ref().unwrap().to_bytes();
    stored[5000] ^= 1;
    net.parties[0].restart(&group.links[0], &stored);
    assert!(matches!(net.parties[0].under(&group.links[0]), Held::Damaged));
    let mut next = net.group(&[4, 5, 6, 7], 3, 1);
    assert!(net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap().1);
    assert!(matches!(net.parties[0].under(&group.links[0]), Held::Damaged));
    assert!(net.parties[0].identity.public == group.committee.keys[0]);
    assert!(
        net.parties[1].share.is_none() && net.parties[1].identity.public != group.committee.keys[1],
        "the twin"
    );
}

/// Names X and Y under one record at 3 of 7. Party 4 holds Y, and its read fails while X moves. Can Y still sign?
fn y_signs(damaged: bool, x_moves: bool) -> (bool, bool) {
    let (mut meter, mut net) = (Meter::new(11), Net::new(11, Seeds::Fixed("two names")));
    let mut group = net.group(&[0, 1, 2, 3, 4, 5, 6], 3, 1);
    let (task, clean, mut keys) = (Net::task(&group, Kind::Keygen, None, 0, 0), group.book.clone(), vec![]);
    for absent in [3..6, 0..3] {
        group.book = clean.clone();
        group.book.silent[absent].fill(true);
        let mut batch = net.open(&mut meter, &group, &task).unwrap();
        let Event::Key(key, ..) = net.drive(&mut meter, &mut group, &mut batch) else { panic!("a key") };
        keys.push(*key);
        net.parties[6].share = None; // party 7 is corrupt, and forgets its share
    }
    let whole = net.parties[3].share.as_ref().unwrap().to_bytes();
    net.parties[3].restart(&group.links[3], if damaged { &[][..] } else { &whole[..] });
    if x_moves {
        group.book = clean.clone();
        let mut next = net.group(&[7, 8, 9, 10], 3, 1);
        assert!(net.reshare(&mut meter, &mut group, &mut next, &keys[0]).unwrap().1);
    }
    net.parties[3].act_as(&group.committee.keys[3]);
    let kept = net.parties[3].identity.public == group.committee.keys[3];
    net.parties[3].restart(&group.links[3], &whole); // the read works again
    group.book = clean;
    let sign = Net::task(&group, Kind::Sign, Some(&keys[1]), 4, 1);
    (kept, net.sign_many(&mut meter, &mut group, &sign, 1).is_some())
}

#[test]
fn a_damaged_name_outlives_the_move_of_another_name() {
    assert_eq!(y_signs(false, true), (true, true), "whole bytes");
    assert_eq!(y_signs(true, false), (true, true), "no move");
    assert_eq!(y_signs(true, true), (true, true), "damaged bytes, X moves");
}

#[test]
fn an_approval_counts_under_its_record_alone() {
    let (mut meter, mut net, mut group, sharing) = keyed("approves", 8);
    // The next record takes the same key.
    let (own, other) =
        (group.committee.name(), moves(&mut net, &group, &sharing, &[4, 5, 6, 7]).0.committee.name());
    let (task, body) =
        (Net::task(&group, Kind::Sign, Some(&sharing), 1, 1), gyre::request(b"", b"m").unwrap());
    for (records, taken) in [(vec![other], false), (vec![own], true), (vec![own, other], true)] {
        let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
        for p in &mut net.parties[..4] {
            for record in &records {
                let message = if records.len() == 2 && *record == other { b"n" } else { b"m" };
                assert_eq!(p.member.as_mut().unwrap().approve(record, b"", message), *record == own);
            }
        }
        assert!(batch.sign(&body, &[], &[]));
        let event = net.drive(&mut meter, &mut group, &mut batch);
        assert_eq!(matches!(event, Event::Declined), !taken);
    }
}

#[test]
fn a_book_serves_its_record_alone() {
    let (mut meter, mut net) = (Meter::new(8), Net::new(8, Seeds::Fixed("books")));
    let (mut one, mut two) = (net.group(&[0, 1, 2, 3], 3, 1), net.group(&[4, 5, 6, 7], 3, 1));
    // The party with number 1 has objected once in each record, which f = 1 allows.
    for (group, against) in [(&mut one, 4), (&mut two, 3)] {
        let (mut objection, me) = (Vec::new(), &net.parties[group.places[0]].identity);
        put_objection(&mut objection, me, &group.committee, 1, against, &[0; 64]);
        group.book.objections.push(objection);
    }
    let mut merged = one.book.clone();
    assert!(!merged.merge(&two.book) && merged == one.book);
    assert!(merged.merge(&one.book) && merged == one.book);
    // The twin: under one name the two objections count together.
    assert!(
        merged.merge(&Book { record: one.book.record, ..two.book.clone() }) && parties(&merged.lied) == [1]
    );
    let task = Net::task(&one, Kind::Keygen, None, 0, 0);
    let mut batch = net.open(&mut meter, &one, &task).unwrap();
    for record in [two.book.record, [0; 64]] {
        one.book = Book::new(&record, 4, 1);
        assert!(!batch.merge(&one.book) && net.open(&mut meter, &one, &task).is_none());
    }
}

/// Objects to party 1, and withholds its certificate.
const OBJECTS: Cheat = |p, delivery, answer| {
    let ((task, party, _), mut out) = (p.joined.as_ref().unwrap(), vec![OBJECT]);
    put_objection(&mut out, &p.identity, &task.committee, *party, 1, &[0; 64]);
    Some(if answer[0] == DONE {
        vec![DONE]
    } else if delivery.get(8) == Some(&TEST) {
        out
    } else {
        answer
    })
};

#[test]
fn an_old_objection_does_not_stop_a_new_record() {
    let (mut meter, mut net) = (Meter::new(3), Net::new(3, Seeds::Fixed("renews")));
    let mut group = net.group(&[0, 1, 2], 3, 1);
    net.parties[1].cheat = Some(OBJECTS);
    assert!(net.keygen(&mut meter, &mut group).is_none() && group.book.objections.len() == 1);
    let (kept, old) = (group.book.objections.clone(), group.book.record);
    net.parties[1].cheat = None;
    assert!(net.keygen(&mut meter, &mut group).is_some() && group.book.record != old);
    // The twin: the objection holds under its own link key alone, so a list that carries it is void.
    let sharing = net.parties[0].share.as_ref().unwrap().sharing.clone();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    assert!(net.open(&mut meter, &group, &task).is_some());
    group.book.objections = kept;
    assert!(net.open(&mut meter, &group, &task).is_none());
}

#[test]
fn a_record_out_of_form_has_no_name() {
    let mut net = Net::new(4, Seeds::Fixed("unnamed"));
    let group = net.group(&[0, 1, 2, 3], 3, 1);
    let record = &group.committee;
    let changes: [fn(&mut Committee); 10] = [
        |c| c.keys[3].push(0),
        |c| c.keys[0].truncate(2591),
        |c| c.links.clear(),
        |c| drop(c.links.pop()),
        |c| c.links.push(c.links[0].clone()),
        |c| c.links[3].truncate(9),
        |c| c.links[0].push(0),
        |c| c.f += 256,
        |c| c.t += 256,
        // The keys join to the same bytes as those of the record.
        |c| c.keys = vec![c.keys[..2].concat(), c.keys[2].clone(), Vec::new(), c.keys[3].clone()],
    ];
    let keygen = Net::task(&group, Kind::Keygen, None, 0, 0);
    for change in changes {
        let mut changed = record.clone();
        change(&mut changed);
        assert!(changed.name() == [0; 64] && !changed.valid());
        assert!(Task { committee: changed, ..keygen.clone() }.name() != keygen.name());
    }
    let mut short = record.clone();
    short.links[1].pop();
    let lengths = [0, 1, 2, 3, 4, 5, u32::MAX].map(|party| short.link_key(party).len());
    assert_eq!(lengths, [0, 1568, 0, 1568, 1568, 0, 0]);
    // The twin: a name tests no signature.
    let mut unsigned = record.clone();
    unsigned.links[2][1568..].fill(0);
    assert!(record.name() != [0; 64] && unsigned.name() == record.name() && !unsigned.valid());
}

#[test]
fn a_record_of_too_many_parties_costs_no_work() {
    let record = Net::new(4, Seeds::Fixed("too many")).group(&[0, 1, 2, 3], 3, 1).committee;
    // A test of all pairs would compare 2^39 of them.
    let (keys, links) = (vec![Vec::new(); 1 << 20], vec![Vec::new(); 1 << 20]);
    let (done, wait) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(Committee { keys, links, ..record }.valid()));
    assert_eq!(wait.recv_timeout(std::time::Duration::from_secs(60)), Ok(false));
}

#[test]
fn a_host_signs_under_no_context_of_the_protocol() {
    let mut net = Net::new(4, Seeds::Fixed("contexts"));
    let mut record = net.group(&[0, 1, 2, 3], 3, 1).committee;
    // A peer's challenge on a link is the statement on a link key whose seed the peer knows.
    let (me, key) = (&net.parties[0].identity, kem_key(&[7; 64]));
    let challenge = link_statement(&record.purpose().unwrap(), &key);
    record.links[0] = [&key[..], &me.sign(LINK, &challenge, &[0; 64])].concat();
    assert!(!record.valid());
    // The twin: under that context the signature would put the peer's key in the record.
    record.links[0] = [&key[..], &me.sign_any(LINK, &challenge, &[0; 64])].concat();
    assert!(record.valid());
    let own = [
        HELLO,
        LINK,
        OBJECTION,
        HEADER,
        GIVEN,
        APPROVAL,
        CERTIFICATE,
        STATEMENT,
        STORED,
        b"gyre/",
        b"gyre/x",
    ];
    assert!(own.iter().all(|context| me.sign(context, &challenge, &[0; 64]) == [0; ID_SIG_BYTES]));
    for context in [&b""[..], b"gyre", b"gyre-link", b"Gyre/link", b"host/link", b"host/gyre/link"] {
        let sig = me.sign(context, &challenge, &[0; 64]);
        assert!(mldsa::verify(mldsa::Set::MlDsa87, &me.public, context, &challenge, &sig));
    }
}

#[test]
fn a_purpose_has_one_reading() {
    let record = Net::new(4, Seeds::Fixed("purpose")).group(&[0, 1, 2, 3], 3, 1).committee;
    // Two callers show both their keys at the first place and none at the third. The keys join to the same bytes.
    let mut moved = record.clone();
    moved.keys = vec![record.keys[..2].concat(), record.keys[2].clone(), Vec::new(), record.keys[3].clone()];
    assert!(moved.keys.concat() == record.keys.concat() && moved.purpose().is_none());
    let changes: [fn(&mut Committee); 12] = [
        |c| c.f += 256,
        |c| c.t += 256,
        |c| c.f = 0,
        |c| c.t = 2,
        |c| c.t = 5,
        |c| c.keys[3].push(0),
        |c| c.keys[0].truncate(2591),
        |c| c.keys = vec![c.keys[0].clone(); 129],
        |c| c.keys[0].fill(0),
        |c| c.keys[3].fill(255),
        |c| c.keys[1][32..157].fill(0),
        |c| c.keys[2][2467..].fill(255),
    ];
    for change in changes {
        let mut changed = record.clone();
        change(&mut changed);
        assert!(changed.purpose().is_none());
    }
    // The twins: a draft needs no links, and another order of keys has another purpose.
    let mut draft = Committee { links: Vec::new(), ..record.clone() };
    assert!(record.purpose().is_some() && draft.purpose() == record.purpose());
    draft.keys.swap(0, 1);
    assert!(draft.purpose().is_some() && draft.purpose() != record.purpose());
}
