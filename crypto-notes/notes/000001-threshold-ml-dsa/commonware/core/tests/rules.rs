//! Each refusal stands beside a case that passes.

mod common;

use chain_core::{
    Digest, KEY, NONE, SIGNATURE,
    client::Client,
    committee::{Committee, MAX_MEMBERS, MEMBER, Member, faults, quorum},
    evidence,
    header::{HEADER, Header, follows, is_last},
    list,
    vote::{self, Proposal, Subject},
};
use common::{Group, LENGTH, chain, child, proposal};
use std::collections::BTreeSet;

const DOMAIN: Digest = [7; 48];

#[test]
fn two_quorums_share_more_than_the_faults() {
    for n in 1..=MAX_MEMBERS {
        assert!(3 * faults(n) < n && 3 * (faults(n) + 1) >= n);
        assert!(2 * quorum(n) - n > faults(n));
    }
    assert_eq!([quorum(4), quorum(25), quorum(37), quorum(64), quorum(100)], [3, 17, 25, 43, 67]);
}

#[test]
fn a_committee_is_checked_when_it_is_read() {
    let group = Group::new(0, 4, "a");
    let bytes = group.committee.encode();
    assert_eq!(bytes.len(), 2 + 4 * MEMBER);
    assert_eq!(Committee::decode(&bytes).unwrap().encode(), bytes);
    for cut in [0, 1, 2, bytes.len() - 1] {
        assert!(Committee::decode(&bytes[..cut]).is_none());
    }
    assert!(Committee::decode(&[&bytes[..], &[0]].concat()).is_none());
    assert!(Committee::decode(&[0, 0]).is_none());

    let member = |i: usize| {
        let mut id = NONE;
        id[..8].copy_from_slice(&i.to_be_bytes());
        Member { id, key: [0; KEY] }
    };
    assert!(Committee::new((0..MAX_MEMBERS).map(member).collect()).is_some());
    assert!(Committee::new((0..MAX_MEMBERS + 1).map(member).collect()).is_none());
    assert!(Committee::new([0, 1, 2].map(member).to_vec()).is_some());
    assert!(Committee::new([0, 1, 0].map(member).to_vec()).is_none());
}

#[test]
fn no_two_subjects_share_a_message() {
    let p = |epoch, view, parent, byte| Proposal { epoch, view, parent, payload: vec![byte; 48] };
    let mut bodies = vec![
        vote::body(&Subject::Nullify { epoch: 1, view: 2 }),
        vote::body(&Subject::Nullify { epoch: 2, view: 1 }),
        vote::attestation(1, &[0; 48]),
        vote::attestation(2, &[0; 48]),
        vote::item(1, &[0; 48]),
        vote::post(&[0; KEY]),
        vote::change(&[0; 48]),
        vote::ready(&[0; 48]),
    ];
    for proposal in [p(1, 2, 1, 0), p(2, 2, 1, 0), p(1, 3, 1, 0), p(1, 2, 0, 0), p(1, 2, 1, 1)] {
        bodies.push(vote::body(&Subject::Notarize(proposal.clone())));
        bodies.push(vote::body(&Subject::Finalize(proposal)));
    }
    let mut messages = BTreeSet::new();
    for body in &bodies {
        for (domain, index) in [(DOMAIN, 0), (DOMAIN, 1), (DOMAIN, 256), (NONE, 0)] {
            assert!(messages.insert(vote::message(&domain, index, body)));
        }
    }
}

#[test]
fn a_list_passes_on_its_own_terms_alone() {
    let (group, other) = (Group::new(0, 10, "a"), Group::new(0, 10, "b"));
    let who = [0, 2, 3, 5, 7, 8, 9];
    let good = group.list(&who, &DOMAIN, b"body");
    let check = |c: &Committee, domain, body, count, list: &[u8]| list::check(c, domain, body, count, list);
    let k = &group.committee;
    assert_eq!(good.len(), list::size(10, 7));
    assert_eq!(list::signers(10, 7, &good).unwrap(), who);
    assert!(check(k, &DOMAIN, b"body", 7, &good));
    assert!(!check(&other.committee, &DOMAIN, b"body", 7, &good));
    assert!(!check(k, &NONE, b"body", 7, &good));
    assert!(!check(k, &DOMAIN, b"bodz", 7, &good));
    assert!(!check(k, &DOMAIN, b"body", 6, &good));
    assert!(!check(k, &DOMAIN, b"body", 8, &good));

    let head = list::head(10);
    let changed = |at: usize, mask: u8| {
        let mut list = good.clone();
        list[at] ^= mask;
        list
    };
    let mut swapped = good.clone();
    swapped[head..head + 2 * SIGNATURE].rotate_left(SIGNATURE);
    let mut bad = vec![
        changed(1, 1),                   // another N
        changed(2, 0b11),                // member 1 in place of member 0
        changed(2, 0b10),                // one bit more than signatures
        changed(2, 0b01),                // one bit less
        changed(3, 0b110),               // a padding bit in place of member 9
        changed(3, 0b100),               // a padding bit beside all members
        good[..good.len() - 1].to_vec(), // a byte short
        [&good[..], &[0]].concat(),      // a byte long
        swapped,                         // two signatures in each other's place
        Vec::new(),
    ];
    bad.extend((0..7).map(|j| changed(head + j * SIGNATURE + 100, 1)));
    for list in bad {
        assert!(!check(k, &DOMAIN, b"body", 7, &list));
    }

    let short = list::shorten(10, 7, 4, &good).unwrap();
    assert_eq!(list::signers(10, 4, &short).unwrap(), who[..4]);
    assert!(check(k, &DOMAIN, b"body", 4, &short));
    assert!(list::shorten(10, 7, 8, &good).is_none());
    assert!(list::encode_head(10, &[1, 2]).is_some());
    for who in [[2, 1], [1, 1], [1, 10]] {
        assert!(list::encode_head(10, &who).is_none());
    }
}

#[test]
fn shapes_hold_at_each_size() {
    for (n, head) in [(1, 3), (8, 3), (9, 4), (64, 10), (300, 40), (1024, 130)] {
        let who = [n - 1];
        let list = [list::encode_head(n, &who).unwrap(), vec![0; SIGNATURE]].concat();
        assert_eq!((list::head(n), &list[..2]), (head, &(n as u16).to_be_bytes()[..]));
        assert_eq!(list::signers(n, 1, &list).unwrap(), who);
        assert!(list::signers(n + 256, 1, &list).is_none());
    }
    let index = |i| vote::message(&DOMAIN, i, b"")[61..].to_vec();
    assert_eq!([index(1), index(300), index(1023)], [[0, 0, 0, 1], [0, 0, 1, 44], [0, 0, 3, 255]]);
}

#[test]
fn a_copied_key_does_not_count_twice() {
    let group = Group::new(0, 4, "a");
    let mut members = group.committee.members().to_vec();
    members[3].key = members[0].key;
    let copied = Committee::new(members).unwrap();
    let signature = |who| group.sign(who, &DOMAIN, b"body");
    let list = |last: usize, signature_last: Vec<u8>| {
        [list::encode_head(4, &[0, 1, last]).unwrap(), signature(0), signature(1), signature_last].concat()
    };
    let check = |list: &[u8]| list::check(&copied, &DOMAIN, b"body", 3, list);
    assert!(check(&list(2, signature(2))));
    assert!(!check(&list(3, signature(0))));
}

#[test]
fn evidence_needs_a_conflict_and_both_signatures() {
    let group = Group::new(0, 4, "a");
    let p = |epoch, view, parent, byte| Proposal { epoch, view, parent, payload: vec![byte; 48] };
    let (n, f) = (Subject::Notarize, Subject::Finalize);
    let skip = |epoch, view| Subject::Nullify { epoch, view };
    let cases = [
        (n(p(1, 5, 4, 0)), n(p(1, 5, 4, 1)), true),
        (n(p(1, 5, 4, 0)), n(p(1, 5, 3, 0)), true),
        (f(p(1, 5, 4, 0)), f(p(1, 5, 4, 1)), true),
        (f(p(1, 5, 4, 0)), skip(1, 5), true),
        (n(p(1, 5, 4, 0)), n(p(1, 5, 4, 0)), false),
        (n(p(1, 5, 4, 0)), n(p(1, 6, 4, 1)), false),
        (n(p(1, 5, 4, 0)), n(p(2, 5, 4, 1)), false),
        (n(p(1, 5, 4, 0)), f(p(1, 5, 4, 0)), false),
        (n(p(1, 5, 4, 0)), f(p(1, 5, 4, 1)), false),
        (n(p(1, 5, 4, 0)), skip(1, 5), false),
        (f(p(1, 5, 4, 0)), skip(1, 6), false),
        (f(p(1, 5, 4, 0)), skip(2, 5), false),
        (skip(1, 5), skip(1, 5), false),
    ];
    let sign = |who, subject: &Subject| group.sign(who, &DOMAIN, &vote::body(subject));
    let check = |domain, who, a: &Subject, sa: &[u8], b: &Subject, sb: &[u8]| {
        evidence::check(&group.committee, domain, who, a, sa, b, sb)
    };
    for (a, b, conflict) in &cases {
        assert_eq!((evidence::conflict(a, b), evidence::conflict(b, a)), (*conflict, *conflict));
        assert_eq!(check(&DOMAIN, 2, a, &sign(2, a), b, &sign(2, b)), *conflict);
    }
    let (a, b, _) = &cases[0];
    assert!(!check(&DOMAIN, 2, a, &sign(1, a), b, &sign(2, b)));
    assert!(!check(&DOMAIN, 2, a, &sign(2, a), b, &sign(1, b)));
    assert!(!check(&DOMAIN, 1, a, &sign(2, a), b, &sign(2, b)));
    assert!(!check(&DOMAIN, 4, a, &sign(2, a), b, &sign(2, b)));
    assert!(!check(&NONE, 2, a, &sign(2, a), b, &sign(2, b)));
}

#[test]
fn a_header_follows_its_parent() {
    let (a, b) = (Group::new(0, 4, "a"), Group::new(2, 4, "b"));
    let headers = chain(&a, &[(19, &b)], 21);
    for pair in headers.windows(2) {
        assert!(follows(LENGTH, &pair[0], &pair[1]));
    }
    assert_eq!(headers[19].domain, headers[0].digest());
    assert_eq!(headers[20].domain, headers[19].digest());
    assert!(is_last(LENGTH, 19) && !is_last(LENGTH, 20));

    let bytes = headers[19].encode();
    assert_eq!(bytes.len(), HEADER);
    assert_eq!(Header::decode(&bytes).unwrap().encode(), bytes);
    assert!(Header::decode(&bytes[1..]).is_none());

    let changed = |at: usize, change: fn(&mut Header)| {
        let mut header = headers[at].clone();
        change(&mut header);
        follows(LENGTH, &headers[at - 1], &header)
    };
    assert!(changed(5, |h| h.body[0] ^= 1));
    assert!(!changed(5, |h| h.height += 1));
    assert!(!changed(5, |h| h.parent[0] ^= 1));
    assert!(!changed(5, |h| h.domain[0] ^= 1));
    assert!(!changed(5, |h| h.next[0] ^= 1));
    assert!(changed(9, |h| h.next[0] ^= 1));
    let mut stale = headers[20].clone();
    stale.domain = headers[19].domain;
    assert!(!follows(LENGTH, &headers[19], &stale));
    assert!(!follows(1, &headers[0], &headers[1]));
    let mut top = headers[5].clone();
    top.height = u64::MAX;
    assert!(!follows(LENGTH, &top, &headers[6]));
}

#[test]
fn a_client_skips_epochs_and_turns_on_a_quorum_of_attestations() {
    let (a, b) = (Group::new(0, 7, "a"), Group::new(4, 4, "b"));
    let headers = chain(&a, &[(39, &b)], 45);
    let (ka, kb) = (a.committee.encode(), b.committee.encode());
    let five = [0, 1, 3, 4, 6];
    assert!(Client::start(LENGTH, &headers[0], &kb).is_none());
    assert!(Client::start(LENGTH, &headers[1], &ka).is_none());
    assert!(Client::start(1, &headers[0], &ka).is_none());
    let mut client = Client::start(LENGTH, &headers[0], &ka).unwrap();

    // Three epochs up on one list.
    let list = a.finalize(&five, &headers[33], 8);
    assert!(!client.step(&headers[33], 9, 7, &list));
    assert!(!client.step(&headers[33], 8, 6, &list));
    assert!(!client.step(&headers[34], 8, 7, &list));
    assert!(!client.step(&headers[33], 8, 7, &a.finalize(&five[..4], &headers[33], 8)));
    let notarize = vote::body(&Subject::Notarize(proposal(&headers[33], 8)));
    assert!(!client.step(&headers[33], 8, 7, &a.list(&five, client.domain(), &notarize)));
    let mut elsewhere = proposal(&headers[33], 8);
    elsewhere.epoch = 2;
    let elsewhere = vote::body(&Subject::Finalize(elsewhere));
    assert!(!client.step(&headers[33], 8, 7, &a.list(&five, client.domain(), &elsewhere)));
    assert_eq!(client.height(), 0);
    assert!(client.step(&headers[33], 8, 7, &list));
    assert!(!client.step(&headers[33], 8, 7, &list));
    assert!(client.finalized(&headers[12], 3, 2, &a.finalize(&five, &headers[12], 3)));

    // From f + 1 attestations up to the quorum.
    for count in 2..=6 {
        let list = a.attest(&[0, 1, 2, 3, 4, 5][..count], &headers[35]);
        assert_eq!(client.attested(&headers[35], count, &list), (3..=5).contains(&count));
    }
    assert!(client.step_attested(&headers[35], 3, &a.attest(&five[..3], &headers[35])));

    // A turn can be read on a finalization or on fewer attestations, and moves nothing.
    let turn = &headers[39];
    assert!(client.finalized(turn, 20, 19, &a.finalize(&five, turn, 20)));
    assert!(!client.step(turn, 20, 19, &a.finalize(&five, turn, 20)));
    assert!(!client.step_attested(turn, 5, &a.attest(&five, turn)));
    assert!(!client.turn(turn, &a.finalize(&five, turn, 20), &kb));
    assert!(!client.turn(turn, &a.attest(&five[..4], turn), &kb));
    assert!(!client.turn(turn, &a.attest(&five, turn), &ka));
    assert!(!client.turn(&headers[38], &a.attest(&five, &headers[38]), &kb));
    assert!(!client.finalized(&headers[41], 2, 1, &b.finalize(&[0, 1, 2], &headers[41], 2)));
    assert_eq!((client.height(), client.committee().size()), (35, 7));
    assert!(client.turn(turn, &a.attest(&five, turn), &kb));
    assert_eq!((client.height(), client.committee().size()), (39, 4));

    // The new committee signs under the new domain, and the old one has no say.
    assert!(!client.step(&headers[41], 2, 1, &a.finalize(&five, &headers[41], 2)));
    assert!(client.step(&headers[41], 2, 1, &b.finalize(&[0, 1, 2], &headers[41], 2)));
}

#[test]
fn a_header_must_name_the_domain_of_the_term() {
    let (a, b) = (Group::new(0, 4, "a"), Group::new(4, 4, "b"));
    let headers = chain(&a, &[(9, &b)], 9);
    for foreign in [false, true] {
        let mut client = Client::start(LENGTH, &headers[0], &a.committee.encode()).unwrap();
        let (mut turn, domain) = (headers[9].clone(), *client.domain());
        turn.domain[0] ^= foreign as u8;
        // The members sign under the domain of the term in both cases.
        let finalize = vote::body(&Subject::Finalize(proposal(&turn, 3)));
        let attest = a.list(&[0, 1, 2], &domain, &vote::attestation(9, &turn.digest()));
        assert_eq!(client.finalized(&turn, 3, 2, &a.list(&[0, 1, 2], &domain, &finalize)), !foreign);
        assert_eq!(client.attested(&turn, 3, &attest), !foreign);
        assert_eq!(client.turn(&turn, &attest, &b.committee.encode()), !foreign);
    }
}

#[test]
fn a_false_step_does_not_bar_the_turn() {
    let (a, b) = (Group::new(0, 4, "a"), Group::new(4, 4, "b"));
    let headers = chain(&a, &[(9, &b)], 10);
    let mut client = Client::start(LENGTH, &headers[0], &a.committee.encode()).unwrap();
    // Two keys that leaked after the term attest a header that the chain never had.
    let mut high = headers[5].clone();
    high.height = u64::MAX;
    assert!(client.step_attested(&high, 2, &a.attest(&[0, 1], &high)));
    let (list, next) = (a.attest(&[0, 2, 3], &headers[9]), b.committee.encode());
    assert!(client.turn(&headers[9], &list, &next));
    assert_eq!(client.height(), 9);
    assert!(!client.turn(&headers[9], &list, &next));
    assert!(client.step(&headers[10], 1, 0, &b.finalize(&[0, 1, 2], &headers[10], 1)));
}

#[test]
fn a_sibling_of_the_turn_opens_another_domain() {
    let (a, b) = (Group::new(0, 4, "a"), Group::new(4, 4, "b"));
    let headers = chain(&a, &[(9, &b)], 10);
    let mut sibling = headers[9].clone();
    sibling.body[0] ^= 1;
    let above = child(&sibling, NONE);
    let mut client = Client::start(LENGTH, &headers[9], &b.committee.encode()).unwrap();
    assert!(!client.step(&above, 1, 0, &b.finalize(&[0, 1, 2], &above, 1)));
    assert!(client.step(&headers[10], 1, 0, &b.finalize(&[0, 1, 2], &headers[10], 1)));
}
