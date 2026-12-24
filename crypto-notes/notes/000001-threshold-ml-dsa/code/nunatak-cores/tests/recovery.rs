//! An honest coordinator goes on after false messages of a party, and lists have caps.
#[allow(dead_code)]
mod common;

use common::World;
use harness::meter::Phase;
use harness::{Meter, seed::Seeds};
use nunatak_cores::coordinator::Turn;
use nunatak_cores::key::Group;
use nunatak_cores::party::{CLOSE, MOST_DROPPED, MOST_ENTRIES, START};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, Approval, Party};
use seed_engine::keys::{Long, Terms};

fn world(label: &'static str) -> World {
    World::dealt(&Profile::row(Form::Coarse, 1, 3, 3).unwrap(), Long::Aes, Seeds::Fixed(label))
}

fn held(w: &World) -> Vec<(usize, usize)> {
    w.parties.iter().map(|p| p.held()).collect()
}

/// The second batch ends with a changed part toward party 1 in party 0's message of Verdict, with a changed
/// reply to party 1, or with no change. In the first two cases party 1 fails and the others pass.
#[test]
fn a_batch_that_fails_at_the_verdict_is_taken_back() {
    let mut count = Meter::new(3);
    let mut twin = world("verdict");
    twin.batch(&mut Meter::new(3), 2).unwrap();
    twin.batch(&mut count, 2).unwrap();
    let last = count.of(Phase::Offline).rounds as usize;
    assert_eq!(held(&twin), [(16, 0), (16, 4), (16, 4)]);
    for (party, from_party) in [(0, true), (1, false)] {
        let (mut w, mut m) = (world("verdict"), Meter::new(3));
        w.batch(&mut Meter::new(3), 2).unwrap();
        m.tamper(move |hop, mut message| {
            if (hop.step + from_party as usize, hop.party, hop.from_party) == (last, party, from_party) {
                message[0] ^= 1;
            }
            Some(message)
        });
        assert!(w.batch(&mut m, 2).is_err());
        for message in [b"a", b"b", b"c"] {
            w.sign(&mut Meter::new(3), b"", message, 4).unwrap();
        }
        w.batch(&mut Meter::new(3), 1).unwrap();
        let all = held(&w);
        assert!(all[0].0 == all[1].0 && all[1] == all[2], "{all:?}");
    }
}

/// The report comes late: after a round of a signing that runs beside the batch, or after a new message has begun.
#[test]
fn a_late_report_still_takes_the_pass_back() {
    for beside in [true, false] {
        let mut w = world("late");
        w.batch(&mut Meter::new(3), 2 * beside as usize + 1).unwrap();
        let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
        let early = w.coordinator.begin(b"", b"m").unwrap();
        let salts = w.salts(&mut Meter::new(3)).unwrap();
        let request = w.coordinator.request(4, &salts).unwrap();
        let mut sent: Vec<_> = w.parties.iter_mut().map(|p| p.join(&[1; 48], &request).unwrap()).collect();
        loop {
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            if last {
                break;
            }
            sent = w.parties.iter_mut().zip(&replies).map(|(p, b)| p.step(b).unwrap()).collect();
        }
        w.parties.iter_mut().for_each(|p| p.abandon());
        let Turn::Send(entries) = early else { panic!("an attempt is ready") };
        let answers: Vec<_> =
            (0..2).map(|j| w.parties[1 + j].sign(&approval, &entries[j]).unwrap()).collect();
        if beside {
            let turn = w.coordinator.round(&answers).unwrap();
            w.coordinator.fail();
            w.go_on(&mut Meter::new(3), turn, b"", b"m").ok();
        } else {
            w.coordinator.begin(b"", b"n").unwrap();
            w.coordinator.begin(b"", b"n").unwrap();
            w.coordinator.fail();
            assert!(matches!(w.coordinator.resume(), Ok(Turn::Empty)));
        }
        for message in [b"a", b"b"] {
            w.sign(&mut Meter::new(3), b"", message, 4).unwrap();
        }
        assert!(w.parties.iter().all(|p| p.joined() == w.parties[0].joined() && p.joined() > 4));
    }
}

/// The attempt ahead comes from the batch that is taken back. On these seeds the first attempt gives no signature.
#[test]
fn a_late_report_drops_the_attempt_ahead() {
    let (mut w, mut m) = (world("ahead 1"), Meter::new(3));
    w.batch(&mut m, 1).unwrap();
    w.batch(&mut m, 2).unwrap();
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let Turn::Send(entries) = w.coordinator.begin(b"", b"m").unwrap() else { panic!("an attempt is ready") };
    let tops: Vec<_> = (0..2).map(|j| w.parties[1 + j].sign(&approval, &entries[j]).unwrap()).collect();
    let turn = w.coordinator.round(&tops).unwrap();
    w.coordinator.fail();
    assert_eq!(w.go_on(&mut m, turn, b"", b"m"), Err(common::Fail::Empty));
    assert_eq!((w.coordinator.counts.started, w.coordinator.counts.tried), (2, 1));
}

/// A signer that misses a request is told the items that the others have dropped.
#[test]
fn a_signer_that_misses_a_request_drops_its_items() {
    let mut w = world("missed");
    w.sign(&mut Meter::new(3), b"", b"m", 8).unwrap();
    let salts = w.salts(&mut Meter::new(3)).unwrap();
    let request = w.coordinator.request(4, &salts).unwrap();
    for j in [0, 2] {
        w.parties[j].join(&[1; 48], &request).unwrap();
        w.parties[j].abandon();
    }
    assert!(held(&w)[1].0 > held(&w)[2].0);
    w.coordinator.fail();
    w.batch(&mut Meter::new(3), 1).unwrap();
    assert_eq!(held(&w)[1], held(&w)[2]);
}

/// Each answer that is cut, or out of range, closes the attempts in flight, and their items serve again.
#[test]
fn false_answers_close_the_attempts() {
    let mut w = world("answers 1");
    w.batch(&mut Meter::new(3), 4).unwrap();
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let mut turn = w.coordinator.begin(b"", b"m").unwrap();
    for round in 0..3 {
        let Turn::Send(entries) = turn else { panic!("an attempt is ready") };
        let mut answers: Vec<_> =
            (0..2).map(|j| w.parties[1 + j].sign(&approval, &entries[j]).expect("no refusal")).collect();
        match round {
            0 => drop(answers[0].pop()),
            2 => answers[0][..3].fill(0xff),
            _ => {}
        }
        let next = w.coordinator.round(&answers);
        assert_eq!(next.as_ref().err(), if round == 1 { None } else { Some(&Abort::Malformed) });
        turn = next.unwrap_or_else(|_| w.coordinator.resume().unwrap());
    }
    w.go_on(&mut Meter::new(3), turn, b"", b"m").ok();
    w.batch(&mut Meter::new(3), 4).unwrap();
    assert_eq!(held(&w), [(16, 0), (16, 4), (16, 4)]);
}

#[test]
fn a_short_message_fails_the_batch_at_the_coordinator() {
    let mut w = world("short");
    let salts = w.salts(&mut Meter::new(3)).unwrap();
    let request = w.coordinator.request(1, &salts).unwrap();
    let mut sent: Vec<_> = w.parties.iter_mut().map(|p| p.join(&[1; 48], &request).unwrap()).collect();
    assert_eq!(w.coordinator.request(1, &salts).err(), Some(Abort::Order));
    sent[0].pop();
    assert_eq!(w.coordinator.batch(&sent).err(), Some(Abort::Malformed));
    w.parties.iter_mut().for_each(|p| p.abandon());
    w.batch(&mut Meter::new(3), 1).unwrap();
}

/// A batch that fails early leaves the batch before it alone, and a list for the signers is sent until all salts are in.
#[test]
fn a_failure_takes_back_its_own_batch_only() {
    let mut w = world("own");
    w.batch(&mut Meter::new(3), 2).unwrap();
    w.salts(&mut Meter::new(3)).unwrap();
    w.coordinator.fail();
    assert!(w.coordinator.ask()[1].is_empty());
    assert!(matches!(w.coordinator.begin(b"", b"m"), Ok(Turn::Send(_))));
    let mut w = world("own");
    for _ in 0..2 {
        w.batch(&mut Meter::new(3), 2).unwrap();
        w.coordinator.fail();
        assert_eq!(w.coordinator.ask()[1].len(), 10 * 8);
    }
    w.batch(&mut Meter::new(3), 1).unwrap();
    assert!(w.coordinator.ask()[1].is_empty());
    assert_eq!(held(&w), [(4, 0), (4, 1), (4, 1)]);
}

/// After a discard of more items than a list may hold, the lists drain over several batches.
#[cfg(feature = "lab")]
#[test]
fn long_lists_are_cut() {
    let p = Profile::row(Form::Coarse, 1, 3, 6).unwrap();
    let mut w = World::dealt(&p, Long::Aes, Seeds::Fixed("long"));
    w.ideal = Some(Default::default());
    while w.parties[0].held().0 <= MOST_DROPPED {
        w.batch(&mut Meter::new(3), 64).unwrap();
    }
    (1..3).for_each(|j| w.parties[j].discard());
    w.coordinator.discard();
    (0..3).for_each(|_| w.batch(&mut Meter::new(3), 1).unwrap());
    assert_eq!(w.parties[0].held().0, w.parties[1].held().0);
}

#[test]
fn a_list_of_spent_items_is_sent_until_all_salts_are_in() {
    let mut w = world("spent");
    w.sign(&mut Meter::new(3), b"", b"m", 8).unwrap();
    let first = w.coordinator.ask();
    assert!(!first[0].is_empty() && first == w.coordinator.ask());
    w.batch(&mut Meter::new(3), 1).unwrap();
    assert!(w.coordinator.ask()[0].is_empty());
}

#[test]
fn an_approval_names_the_public_key() {
    let mut w = world("approval");
    w.batch(&mut Meter::new(3), 1).unwrap();
    let mut bytes = w.parties[0].group().encode();
    let good = Approval::new(&Group::decode(&bytes).unwrap(), b"", b"m").unwrap();
    let Turn::Send(entries) = w.coordinator.begin(b"", b"m").unwrap() else { panic!("an attempt is ready") };
    // A bit of kid, and a bit of rho.
    for at in [68, 132] {
        bytes[at] ^= 1;
        let other = Approval::new(&Group::decode(&bytes).unwrap(), b"", b"m").unwrap();
        assert_eq!(w.parties[1].sign(&other, &entries[0]).err(), Some(Abort::Order));
        bytes[at] ^= 1;
    }
    assert!(w.parties[1].sign(&good, &entries[0]).is_ok());
}

/// One signer's store holds another t under the same kid. Its pads do not cancel, so the tops add up to other bytes.
#[cfg(feature = "lab")]
#[test]
fn pads_read_the_whole_group() {
    let top = |flip: u8| {
        let p = Profile::row(Form::Coarse, 1, 3, 3).unwrap();
        let record = common::record::Record::dealt(3);
        let keys = record.deal(&common::terms(&p, Long::Aes), &[3; 64]);
        let shares = common::deal::deal(&p, (&keys, &record), &[1; 32], &[2; 64]).unwrap();
        let changed = shares.into_iter().map(|s| {
            let mut bytes = s.encode();
            bytes[164] ^= if s.me() == 1 { flip } else { 0 };
            let mut share = nunatak_cores::key::Share::decode(&bytes).unwrap();
            assert_eq!(share.fits(&keys[share.me()]), bytes == s.encode());
            share.forge(&keys[share.me()]);
            share
        });
        let mut w = World::of(changed.collect(), keys, Seeds::Fixed("group"));
        w.batch(&mut Meter::new(3), 1).unwrap();
        let Turn::Send(entries) = w.coordinator.begin(b"", b"m").unwrap() else {
            panic!("an attempt is ready")
        };
        let mut sent = (1..3).map(|j| {
            let approval = Approval::new(w.parties[j].group(), b"", b"m").unwrap();
            w.parties[j].sign(&approval, &entries[j - 1]).unwrap()
        });
        let (a, b) = (sent.next().unwrap(), sent.next().unwrap());
        a.iter().zip(&b).take(768).map(|(x, y)| x ^ y).collect::<Vec<u8>>()
    };
    let (true_top, other) = (top(0), top(1));
    assert!(true_top == top(0) && true_top.iter().zip(&other).filter(|(x, y)| x == y).count() < 20);
}

#[test]
fn lists_have_caps() {
    let mut w = world("caps");
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let closes = |count: usize| [CLOSE; 10].repeat(count);
    assert!(w.parties[1].sign(&approval, &closes(MOST_ENTRIES)).is_ok());
    assert_eq!(w.parties[1].sign(&approval, &closes(MOST_ENTRIES + 1)).err(), Some(Abort::Malformed));
    assert!(w.parties[1].salt(&[1; 64], &vec![0; 10 * MOST_DROPPED]).is_ok());
    assert_eq!(w.parties[1].salt(&[1; 64], &vec![0; 10 * MOST_DROPPED + 10]).err(), Some(Abort::Malformed));
}

#[test]
fn a_coordinator_needs_the_terms_of_the_key() {
    let w = world("terms");
    let with = |t| nunatak_cores::Coordinator::new(w.parties[0].group(), &t, &[0; 64], 6, 7, 0).err();
    let (t, order) = (w.terms, Some(Abort::Order));
    let other = [Terms { n: 4, ..t }, Terms { holders: [0; 64], ..t }];
    assert_eq!([with(t), with(other[0]), with(other[1])], [None, order, order]);
}

#[test]
fn rows_need_a_set_up() {
    assert!(Profile::row(Form::Exact, 8, 29, 3).is_some() && Profile::row(Form::Exact, 6, 31, 3).is_some());
    assert!(Profile::row(Form::Exact, 8, 30, 3).is_none() && Profile::row(Form::Exact, 1, 32, 3).is_none());
}

/// Salts and messages of a batch that are played to the coordinator again give no items, and signing goes on.
#[test]
fn a_recorded_batch_does_not_pass_twice() {
    let mut w = world("again");
    let salts = w.salts(&mut Meter::new(3)).unwrap();
    let request = w.coordinator.request(4, &salts).unwrap();
    let join =
        |(i, p): (usize, &mut Party)| p.join(&Seeds::Fixed("again").get("masks", i, 0), &request).unwrap();
    let (mut sent, mut rounds): (Vec<_>, _) = (w.parties.iter_mut().enumerate().map(join).collect(), vec![]);
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        rounds.push(sent);
        if last {
            w.parties.iter_mut().zip(&replies).for_each(|(p, b)| p.verdict(b).unwrap());
            break;
        }
        sent = w.parties.iter_mut().zip(&replies).map(|(p, b)| p.step(b).unwrap()).collect();
    }
    w.coordinator.ask();
    assert_eq!(w.coordinator.request(4, &salts).unwrap(), request);
    let ends: Vec<_> = rounds.iter().map(|sent| w.coordinator.batch(sent).err()).collect();
    assert!(ends[..ends.len() - 1].iter().all(Option::is_none) && ends.last() == Some(&Some(Abort::Used)));
    for message in 0..3 {
        w.sign(&mut Meter::new(3), b"", &[message], 4).unwrap();
    }
}

/// A caller repeats its fresh bytes after another draw, and the request and all replies come again. The twin is the
/// first batch.
#[test]
fn a_party_refuses_a_batch_that_comes_again() {
    for form in [Form::Exact, Form::Coarse] {
        let mut w = World::dealt(&Profile::row(form, 1, 3, 3).unwrap(), Long::Aes, Seeds::Fixed("twice"));
        w.coordinator.ask();
        let salts: Vec<_> = w.parties.iter_mut().map(|p| p.salt(&[7; 64], &[]).unwrap()).collect();
        let (request, mut all) = (w.coordinator.request(2, &salts).unwrap(), Vec::new());
        let mut sent: Vec<_> = w.parties.iter_mut().map(|p| p.join(&[8; 48], &request).unwrap()).collect();
        loop {
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            all.push(replies.clone());
            if last {
                break;
            }
            sent = w.parties.iter_mut().zip(&replies).map(|(p, b)| p.step(b).unwrap()).collect();
        }
        let (last, rest) = all.split_last().unwrap();
        w.parties.iter_mut().zip(last).for_each(|(p, b)| p.verdict(b).unwrap());
        let before = held(&w);
        // A helper and two signers.
        for (j, p) in w.parties.iter_mut().enumerate() {
            p.salt(&[6; 64], &[]).unwrap();
            p.salt(&[7; 64], &[]).unwrap();
            p.join(&[8; 48], &request).unwrap();
            rest.iter().for_each(|b| drop(p.step(&b[j]).unwrap()));
            assert_eq!(p.verdict(&last[j]), Err(Abort::Used));
        }
        assert_eq!(held(&w), before);
        w.sign(&mut Meter::new(3), b"", b"m", 2).unwrap();
    }
}

/// The bytes of the last salt are refused, also after Join and after a discard, and the listed items still go.
#[test]
fn a_party_refuses_the_bytes_of_its_last_salt() {
    let mut w = world("last");
    w.batch(&mut Meter::new(3), 1).unwrap();
    let (last, before) = (w.seeds.get("salt", 0, 0), held(&w));
    w.coordinator.fail();
    let drop = w.coordinator.ask();
    assert_eq!(w.parties[0].salt(&last, &drop[0]).err(), Some(Abort::Used));
    assert_eq!((before[0].0, held(&w)[0].0), (4, 0));
    w.parties[0].discard();
    assert_eq!(w.parties[0].salt(&last, &[]).err(), Some(Abort::Used));
    let ends = [1, 1, 2, 1].map(|x| w.parties[0].salt(&[x; 64], &[]).err());
    assert_eq!(ends, [None, Some(Abort::Used), None, None]);
}

/// Runs a signing up to the message that asks for the first block, and gives this message.
fn up_to_a_block(w: &mut World, approval: &Approval) -> Vec<Vec<u8>> {
    let Turn::Send(entries) = w.coordinator.begin(b"", b"m").unwrap() else { panic!("an attempt is ready") };
    let tops: Vec<_> = (0..2).map(|j| w.parties[1 + j].sign(approval, &entries[j]).unwrap()).collect();
    let Turn::Send(entries) = w.coordinator.round(&tops).unwrap() else { panic!("the top passes") };
    entries
}

/// A signer misses the message that spends a block. The coordinator gives the attempt up at begin, at resume, at a
/// short list of answers or at a late report, and the next call for salts names the block to all.
#[test]
fn a_signer_that_misses_a_message_drops_the_spent_item() {
    for (way, ahead) in (0..4).flat_map(|way| [(way, true), (way, false)]) {
        let mut w = world("lost");
        w.coordinator.look_ahead = ahead;
        w.batch(&mut Meter::new(3), 4).unwrap();
        let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
        let entries = up_to_a_block(&mut w, &approval);
        let answer = w.parties[2].sign(&approval, &entries[1]).unwrap();
        let turn = match way {
            0 => w.coordinator.begin(b"", b"m"),
            1 => w.coordinator.resume(),
            2 => w.coordinator.round(&[answer]).or_else(|_| w.coordinator.resume()),
            _ => {
                w.coordinator.fail();
                w.coordinator.resume()
            }
        };
        let end = w.go_on(&mut Meter::new(3), turn.unwrap(), b"", b"m");
        assert!(matches!(end, Ok(_) | Err(common::Fail::Empty)), "{way}: {end:?}");
        w.batch(&mut Meter::new(3), 4).unwrap();
        let all = held(&w);
        assert!(all[0].0 == all[1].0 && all[1].0 == all[2].0, "{way}: {all:?}");
        w.sign(&mut Meter::new(3), b"", b"n", 4).unwrap();
    }
}

/// A message that closes an attempt is lost. The next one closes it again, and the entry goes once answers have come.
#[test]
fn a_close_that_is_missed_comes_again() {
    let mut w = world("missed close");
    w.batch(&mut Meter::new(3), 8).unwrap();
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let begin = |w: &mut World| match w.coordinator.begin(b"", b"m") {
        Ok(Turn::Send(entries)) => entries,
        _ => panic!("an attempt is ready"),
    };
    let kinds = |entries: &[Vec<u8>]| entries[0].chunks(10).map(|e| e[0]).take(3).collect::<Vec<_>>();
    let answers = |w: &mut World, entries: &[Vec<u8>]| -> Vec<_> {
        (0..2).map(|j| w.parties[1 + j].sign(&approval, &entries[j]).unwrap()).collect()
    };
    let first = begin(&mut w);
    answers(&mut w, &first);
    assert_eq!(kinds(&begin(&mut w)), [CLOSE, START]);
    let third = begin(&mut w);
    assert_eq!(kinds(&third), [CLOSE, CLOSE, START]);
    let tops = answers(&mut w, &third);
    assert_eq!(w.parties[1].held().1, 6);
    assert!(w.coordinator.round(&tops[..1]).is_err());
    let Ok(Turn::Send(again)) = w.coordinator.resume() else { panic!("an attempt is ready") };
    assert_eq!(kinds(&again), [CLOSE; 3]);
    let tops = answers(&mut w, &again);
    let Ok(Turn::Send(next)) = w.coordinator.round(&tops) else { panic!("the top passes") };
    assert_ne!(next[0][0], CLOSE);
    // Two attempts are in flight now, and no older entry is left.
    assert_eq!(kinds(&begin(&mut w)), [CLOSE, CLOSE, START]);
    w.discard();
    w.batch(&mut Meter::new(3), 1).unwrap();
    assert_eq!(kinds(&begin(&mut w)), [START]);
}

/// A full pool is given up with no round that passes. One message closes 252 attempts, the newest first, and the
/// coordinator makes room by dropping items.
#[cfg(feature = "lab")]
#[test]
fn a_full_pool_that_is_given_up_is_filled_again() {
    for short in [false, true] {
        let mut w = common::hand::world(Form::Coarse, 1, "given up", Default::default(), 0);
        while w.batch(&mut Meter::new(3), 64).is_ok() {}
        let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
        let (mut turn, mut most) = (w.coordinator.begin(b"", b"m").unwrap(), 0);
        while let Turn::Send(entries) = turn {
            most = most.max(entries[0].len() / 10);
            let tops: Vec<_> =
                (0..2).map(|j| w.parties[1 + j].sign(&approval, &entries[j]).unwrap()).collect();
            assert!(!short || w.coordinator.round(&tops[..1]).is_err());
            turn = w.coordinator.resume().unwrap();
        }
        assert!(most == 252 + 1 && w.parties[1].held().1 == 1);
        let ends = [(); 2].map(|_| w.batch(&mut Meter::new(3), 64).err());
        assert_eq!(ends, [Some(common::Fail::Coordinator(Abort::Order)), None]);
        w.sign(&mut Meter::new(3), b"", b"n", 64).unwrap();
    }
}

/// A refused round closes two of three attempts. resume starts the third, and gives it up when it is called again.
#[test]
fn a_second_resume_gives_up_what_the_first_has_started() {
    let mut w = world("due");
    w.batch(&mut Meter::new(3), 1).unwrap();
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    w.batch(&mut Meter::new(3), 2).unwrap();
    let entries = up_to_a_block(&mut w, &approval);
    let answers: Vec<_> = (0..2).map(|j| w.parties[1 + j].sign(&approval, &entries[j]).unwrap()).collect();
    assert!(w.coordinator.round(&answers[..1]).is_err());
    let Ok(Turn::Send(first)) = w.coordinator.resume() else { panic!("an attempt is ready") };
    let Ok(again) = w.coordinator.resume() else { panic!("a message is begun") };
    assert!(matches!(again, Turn::Empty), "{first:?}");
    w.sign(&mut Meter::new(3), b"", b"n", 4).unwrap();
}

/// With approvers, the MACs go with the lost message, so they are asked for again.
#[test]
fn resume_asks_the_approvers_again() {
    let p = Profile::row(Form::Coarse, 1, 3, 3).unwrap().approved_by(1).unwrap();
    let mut w = World::dealt(&p, Long::Aes, Seeds::Fixed("again"));
    w.batch(&mut Meter::new(3), 4).unwrap();
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let Ok(Turn::Ask(asked)) = w.coordinator.begin(b"", b"m") else { panic!("the approver is asked") };
    let approver = w.coordinator.approvers().trailing_zeros() as usize;
    let macs = w.parties[approver].approve(&approval, &asked).unwrap();
    assert!(matches!(w.coordinator.approved(&[macs]), Ok(Turn::Send(_))));
    let turn = w.coordinator.resume().unwrap();
    assert!(matches!(turn, Turn::Ask(_)));
    assert!(matches!(w.go_on(&mut Meter::new(3), turn, b"", b"m"), Ok(_) | Err(common::Fail::Empty)));
}

/// A coordinator that lists nothing fills a party up to the bound. An honest one stops at the same count.
#[cfg(feature = "lab")]
#[test]
fn a_party_holds_no_more_than_the_bound() {
    use common::hand;
    use nunatak_cores::party::MOST_HELD;
    let mut w = hand::world(Form::Coarse, 1, "bound", Default::default(), 0);
    let sum = |w: &World| w.parties[1].held().0 + w.parties[1].held().1;
    while sum(&w) + 5 * 64 <= MOST_HELD {
        w.batch(&mut Meter::new(3), 64).unwrap();
    }
    let room = (MOST_HELD - sum(&w)) / 5;
    let refused = Err(common::Fail::Coordinator(Abort::Order));
    assert_eq!(w.batch(&mut Meter::new(3), room + 1), refused);
    let mut join = |count: usize| {
        let order =
            nunatak_cores::items::Order { signers: 6, approvers: 0, attempts: vec![vec![None; 4]; count] };
        let request = hand::request(&mut w, &order).encode();
        let ends = [0, 1].map(|j| w.parties[j].join_ideal(&request).err());
        w.parties.iter_mut().for_each(Party::abandon);
        ends
    };
    // The helper holds no attempt, so it still has room.
    assert_eq!([join(room + 1), join(room)], [[None, Some(Abort::Order)], [None; 2]]);
    w.batch(&mut Meter::new(3), room).unwrap();
    assert!(sum(&w) <= MOST_HELD && sum(&w) + 5 > MOST_HELD);
    // After a signature, and beside a signing, the largest batch that the coordinator asks for passes.
    let approval = Approval::new(w.parties[0].group(), b"", b"beside").unwrap();
    for round in 0..12 {
        w.sign(&mut Meter::new(3), b"", &[round], 0).unwrap();
        if round % 2 == 1 {
            let Ok(Turn::Send(top)) = w.coordinator.begin(b"", b"beside") else {
                panic!("an attempt is ready")
            };
            (0..2).for_each(|j| drop(w.parties[1 + j].sign(&approval, &top[j]).unwrap()));
        }
        let end = (1..=64).rev().map(|n| w.batch(&mut Meter::new(3), n)).find(|end| *end != refused);
        assert_eq!(end.unwrap_or(Ok(())), Ok(()), "{round}");
    }
    // Names that are still to be listed count at the coordinator, until a call for salts has carried them.
    w.discard();
    let ends = [(); 3].map(|_| w.batch(&mut Meter::new(3), 64).is_ok());
    assert!(ends[0] && w.parties[0].held().0 == 4 * 64 * 3);
}
