//! An approval serves the description, key, set and party for which it was given, and a party's string shows its name.
#[allow(dead_code)]
mod common;
use common::rig::{CTX, MSG, passing};
use common::{Fail, Source, approval, bound, keys};
use harness::Meter;
use harness::seed::Seeds;
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::session::Approval;
use pingo::{Abort, keygen, names, params};
use std::sync::Arc;

/// A host that looks a pool up by its signer set hands it an approval for another key. The pool refuses, at an active
/// and at an idle signer, and then serves the true approval on the same request, up to a signature.
#[test]
fn an_approval_for_another_key_set_or_party_is_refused_and_changes_nothing() {
    let changes: [fn(&mut Approval); 10] = [
        |a| a.did[0] ^= 1,
        |a| a.did[63] ^= 1,
        |a| a.did = a.kid,
        |a| a.kid[0] ^= 1,
        |a| a.kid[63] ^= 1,
        |a| a.set[1] = 1,
        |a| a.set[4] = 7,
        |a| a.set.truncate(4),
        |a| a.party += 1,
        |a| a.party = a.set[1],
    ];
    let mut run = passing();
    let (mut s, each) = run.before_reveal(0);
    for place in [0, 2, 4] {
        for change in changes {
            let mut other = approval(&(run.group.did, run.group.kid), &run.set, run.set[place], CTX, MSG);
            change(&mut other);
            assert_eq!(run.at(place).reveal_for(&each[place], &other).err(), Some(Abort::Refused), "{place}");
        }
    }
    let sent = run.reveals(&each).expect("the true approvals");
    let request = run.coordinator.revealed(&mut s, &sent).unwrap();
    let sent = run.scores(0, &request).unwrap();
    let (_, request) = run.coordinator.scored(&mut s, &sent).unwrap().unwrap();
    let proofs = run.proofs(0, &request).unwrap();
    let each = run.coordinator.proved(&mut s, &proofs).unwrap();
    let replies = run.answers(&each).unwrap();
    let end = run.end(0, s, &replies);
    assert!(end.all() && end.signature.is_some());
}

/// A second list holds the keys of some parties at their places, and its group names the kid of the first list's key.
/// An approval for the second list does not serve this key, in any form.
#[test]
fn an_approval_for_another_list_does_not_serve_the_key() {
    let (row, seeds, set) = (params::row(5, 5, 3).unwrap(), Seeds::Fixed("lists"), [0, 1, 2, 3, 4]);
    let layout = Layout { blocks: 3, attempts: 2 };
    let list = |first: usize| {
        let enrol = |i| keygen::enrol(&seeds.get(if i < first { "party" } else { "stranger" }, i, 0));
        Vec::from_iter((0..5).map(enrol))
    };
    let made = (0..4).find_map(|run| keys::make(&mut Meter::new(5), &row, seeds, run).ok()).unwrap();
    let keys = set.map(|i| Arc::new(made.stores[i].key(&set).unwrap()));
    for (first, signs) in [(3, false), (5, true)] {
        let did = keygen::digest(&keygen::describe(&row, &list(first)).unwrap());
        let mut run =
            common::pool(&mut Meter::new(5), &keys, layout, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
        run.file(&(did, made.named[0].1), &set);
        let end = run.sign(&mut Meter::new(5), CTX, MSG);
        assert!(if signs { end.is_ok() } else { matches!(end, Err(Fail::Party("reveal", 0, _))) });
    }
    for form in [Form::Bound, Form::Late] {
        let made = (0..4).find_map(|run| keys::make_bound(&mut Meter::new(5), &row, form, seeds, run).ok());
        let (group, stores) = made.unwrap();
        let keys = set.map(|i| stores[i].key(&set).unwrap());
        for (first, signs) in [(3, false), (5, true)] {
            let did = keygen::digest(&pingo::bound::describe(form, &row, &list(first)).unwrap());
            let mut run =
                bound::pool(&mut Meter::new(5), &keys, layout, Source::Middle(0), seeds, 0, false).unwrap();
            run.file(&(did, *group.kid()), &set);
            let end = run.sign(&mut Meter::new(5), CTX, MSG);
            assert!(if signs { end.is_ok() } else { matches!(end, Err(Fail::Party("reveal", 0, _))) });
        }
    }
}

/// The name of a pool reads the key, a content its block, and a seal the score as sent.
#[test]
fn names_read_key_block_and_score() {
    assert_ne!(names::pool(&[1; 64], b"request", b"list"), names::pool(&[2; 64], b"request", b"list"));
    let content = |b| names::content(&[1; 64], b, &[2; 64], &[3; 192], &[4; 64]);
    let seal = |sent: [u8; 2]| {
        let mut out = [0; 32];
        names::bound::seal(&[1; 64], 0, 2, &sent, 255, &[3; 128]).squeeze(&mut out);
        out
    };
    assert!(content(0) != content(1) && seal([0, 0]) != seal([1, 0]) && seal([0, 0]) != seal([0, 1]));
}

/// Two runs on one description leave strings under two names, so a retry does not write over the first.
#[test]
fn a_string_shows_party_kid_and_record() {
    let (row, seeds) = (params::row(5, 7, 3).unwrap(), Seeds::Fixed("names"));
    let mut made = (0..6).filter_map(|run| keys::make(&mut Meter::new(7), &row, seeds, run).ok());
    let (one, two) = (made.next().unwrap(), made.next().unwrap());
    assert!(one.description == two.description && one.group.kid != two.group.kid);
    for m in [&one, &two] {
        for i in 0..7 {
            assert!(m.named[i] == (i, m.group.kid, m.record.clone()) && m.stores[i].party() == i);
        }
    }
    let head = [&[3, 0][..], &one.record].concat();
    assert!(keygen::named(&head).is_ok(), "the control");
    assert_eq!(keygen::named(&head[..head.len() - 1]).err(), Some(Abort::Malformed));
}
