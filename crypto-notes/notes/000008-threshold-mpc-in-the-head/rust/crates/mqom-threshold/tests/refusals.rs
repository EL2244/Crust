//! False requests and shifted shares in the two signing rounds.

mod common;

use common::{Group, Prepared, REP3, SHAMIR};
use mqom::{FAST, SecretKey};
use mqom_threshold::{KeyShare, Order, PartySet, Presignature, Request, RoundPrice, Share, Store, Ticket};
use mqom_threshold::{MemoryStore, Rule, default_quorum, round1, round2};
use tf_net::{Error, Result};

/// A group with two presignatures, of which the tests use the first unless they say otherwise.
struct Pool {
    keys: Vec<KeyShare>,
    prepared: Vec<Prepared>,
}

impl Pool {
    fn new(group: Group) -> Self {
        let keys =
            mqom_threshold::split(&SecretKey::generate(&FAST), group.threshold, group.parties).unwrap();
        let prepared = group.in_the_clear().presign(&keys, &group.request(2, RoundPrice::ZERO)).unwrap();
        Self { keys, prepared }
    }

    fn presignature(&self, index: usize) -> &Presignature {
        &self.prepared[0].batch[index]
    }

    fn round1(&self, index: usize, party: u8, quorum: PartySet, message: &[u8]) -> Result<Share> {
        let order = Order { sid: self.presignature(index).sid(), quorum, message };
        round1(&self.keys[usize::from(party)], &self.prepared[usize::from(party)].store, &order)
    }

    fn round2(&self, party: u8, message: &[u8], ticket: &Ticket) -> Result<Share> {
        let (i, sid) = (usize::from(party), self.presignature(0).sid());
        round2(&self.keys[i], &self.prepared[i].store, sid, message, ticket)
    }

    fn answers(&self, index: usize, quorum: PartySet, message: &[u8]) -> Vec<Share> {
        quorum.iter().map(|party| self.round1(index, party, quorum, message).unwrap()).collect()
    }

    fn tickets(&self, index: usize, message: &[u8], answers: &[Share]) -> Result<Vec<Ticket>> {
        self.presignature(index).tickets(self.keys[0].public_key(), message, answers)
    }

    fn combine(&self, message: &[u8], ticket: &Ticket, shares: &[Share]) -> Result<Vec<u8>> {
        self.presignature(0).combine(self.keys[0].public_key(), message, ticket, shares)
    }
}

fn refused<T>(result: Result<T>) -> bool {
    matches!(result, Err(Error::Refused(_)))
}

fn fails<T>(result: Result<T>, check: &str) -> bool {
    matches!(result, Err(Error::Abort(failed)) if failed == check)
}

fn flip(mut bytes: Vec<u8>, position: usize) -> Vec<u8> {
    bytes[position] ^= 1;
    bytes
}

const MAC: &str = "the MAC of the ticket";

#[test]
fn a_signer_consents_to_one_message_only() {
    let (pool, all) = (Pool::new(REP3), PartySet::all(3));
    assert_eq!(pool.round1(0, 0, all, b"m").unwrap(), pool.round1(0, 0, all, b"m").unwrap());
    assert!(refused(pool.round1(0, 0, all, b"other")));
    for quorum in [&[1][..], &[0, 2], &[1, 3], &[0, 1, 2, 3]] {
        assert!(refused(pool.round1(0, 1, PartySet::new(quorum.iter().copied()), b"m")));
    }
    let order = Order { sid: pool.presignature(0).sid(), quorum: all, message: b"m" };
    assert!(refused(round1(&pool.keys[1], &pool.prepared[1].store, &Order { sid: [0; 32], ..order })));
    assert!(refused(round1(&pool.keys[1], &pool.prepared[2].store, &order)));
    assert_eq!(pool.prepared.iter().map(|own| own.store.unused().unwrap()).collect::<Vec<_>>(), [1, 2, 2]);
}

#[test]
fn round_2_refuses_every_false_ticket() {
    for (group, quorum) in [(REP3, PartySet::new([0, 1])), (SHAMIR, PartySet::new([0, 1, 4]))] {
        let pool = Pool::new(group);
        let tickets = pool.tickets(0, b"m", &pool.answers(0, quorum, b"m")).unwrap();
        let bytes = tickets[0].to_bytes();
        for position in 0..bytes.len() {
            let altered = Ticket::from_bytes(&flip(bytes.clone(), position)).unwrap();
            assert!(fails(pool.round2(0, b"m", &altered), MAC));
        }
        assert!(fails(pool.round2(0, b"other", &tickets[0]), MAC));
        assert!(fails(pool.round2(0, b"m", &tickets[1]), MAC));
        let of_another_presignature = pool.tickets(1, b"m", &pool.answers(1, quorum, b"m")).unwrap();
        assert!(fails(pool.round2(0, b"m", &of_another_presignature[0]), MAC));
        for length in [0, 64, 79, 81, 96] {
            assert!(Ticket::from_bytes(&vec![0; length]).is_err());
        }
        // A signer outside the quorum may answer the right ticket.
        assert!((0..3).all(|party| pool.round2(party, b"m", &tickets[usize::from(party)]).is_ok()));
    }
}

#[test]
fn there_are_no_tickets_without_the_whole_quorum() {
    let (pool, quorum) = (Pool::new(SHAMIR), PartySet::all(4));
    let answers = pool.answers(0, quorum, b"m");
    assert!(refused(pool.tickets(0, b"m", &answers[..2])));
    assert!(refused(pool.tickets(0, b"m", &[0, 1, 2, 2].map(|i| answers[i].clone()))));
    // As many answers as the threshold do not suffice if the quorum is larger, or if a member has
    // answered for another quorum or message.
    let others = [(PartySet::all(5), 3, &b"m"[..]), (PartySet::new([0, 1, 2, 4]), 4, b"other")];
    let others = others.map(|(quorum, party, message)| pool.round1(0, party, quorum, message).unwrap());
    for last in [None].into_iter().chain(others.map(Some)) {
        let answers: Vec<_> = answers[..3].iter().cloned().chain(last).collect();
        let tickets = pool.tickets(0, b"m", &answers).unwrap();
        assert!((0..5).all(|party| fails(pool.round2(party, b"m", &tickets[usize::from(party)]), MAC)));
    }
}

#[test]
fn a_shifted_answer_gives_no_signature() {
    let (pool, quorum) = (Pool::new(REP3), PartySet::new([0, 2]));
    let answers = pool.answers(0, quorum, b"m");
    // The elements are the hidden value and then one MAC for each signer, of which party 0 checks the first.
    for element in 0..5 {
        let shifted = Share::from_bytes(2, &flip(answers[1].to_bytes(), 16 * element)).unwrap();
        let tickets = pool.tickets(0, b"m", &[answers[0].clone(), shifted]).unwrap();
        assert!(fails(pool.round2(0, b"m", &tickets[0]), MAC));
    }

    let tickets = pool.tickets(0, b"m", &answers).unwrap();
    let [first, second] = [0, 2].map(|party| pool.round2(party, b"m", &tickets[usize::from(party)]).unwrap());
    assert!(pool.combine(b"m", &tickets[0], &[first.clone(), second.clone()]).is_ok());
    assert!(refused(pool.combine(b"m", &tickets[0], &[first.clone(), first.clone()])));
    for element in 0..FAST.tau * FAST.depth {
        let shifted = Share::from_bytes(2, &flip(second.to_bytes(), 16 * element)).unwrap();
        let result = pool.combine(b"m", &tickets[0], &[first.clone(), shifted]);
        assert!(fails(result, "verification of the combined signature"));
    }
}

#[test]
fn a_damaged_or_moved_record_is_refused() {
    let (pool, all) = (Pool::new(REP3), PartySet::all(3));
    let (key, [sid, other]) = (&pool.keys[0], [0, 1].map(|i| pool.presignature(i).sid()));
    let record = pool.prepared[0].store.read(sid).unwrap();
    let damaged = (0..record.len()).map(|position| (sid, flip(record.to_vec(), position)));
    for (sid, record) in damaged.chain([(other, record.to_vec())]) {
        let store = MemoryStore::new(key);
        store.insert(&[(sid, record.into())]).unwrap();
        assert!(refused(round1(key, &store, &Order { sid, quorum: all, message: b"m" })));
    }
}

#[test]
fn presigning_refuses_unsuitable_requests() {
    let (keys, group) = (Pool::new(SHAMIR).keys, SHAMIR.in_the_clear());
    let request = group.request(1, RoundPrice::ZERO);
    for signers in [PartySet::all(2), PartySet::all(6)] {
        assert!(refused(group.presign(&keys, &Request { signers, ..request })));
    }
    assert!(refused(group.presign(&keys, &Request { count: 0, ..request })));
    // Three parties withstand one corruption, which is too few for a threshold of three.
    let keys = mqom_threshold::split(&SecretKey::generate(&FAST), 3, 3).unwrap();
    assert!(refused(REP3.presign(&keys, &REP3.request(1, RoundPrice::ZERO))));
    assert!(refused(REP3.run(|abb| mqom_threshold::generate(abb, &FAST, 3))));

    let keys = Pool::new(REP3).keys;
    let differing = REP3.run(|abb| {
        let request = REP3.request(1 + abb.net().me() / 2, RoundPrice::ZERO);
        common::presign(abb, &keys, &request)
    });
    assert!(fails(differing, "agreement on the session"));
}

/// Whether `corrupt` and the coordinator can get all honest members of one quorum to consent to one
/// message, and all honest members of a quorum to consent to another.
fn two_messages_are_completed(group: Group, signers: usize, rule: Rule) -> bool {
    let keys = Pool::new(group).keys;
    let request = Request { signers: PartySet::all(signers), rule, ..group.request(3, RoundPrice::ZERO) };
    let prepared = group.in_the_clear().presign(&keys, &request).unwrap();
    let sets = || (0..1u32 << group.parties).map(|bits| PartySet::from_bytes(bits.to_le_bytes()));
    let mut completed = false;
    for sid in prepared[0].batch.iter().map(Presignature::sid) {
        let quorum = default_quorum(&keys[0], &prepared[0].store, sid).unwrap();
        assert_eq!(quorum.is_none(), rule == Rule::External);
        for corrupt in sets().filter(|set| set.len() == group.threshold - 1) {
            let quorums = || sets().filter(|set| set.len() >= group.threshold);
            for (first, second) in quorums().flat_map(|first| quorums().map(move |second| (first, second))) {
                let stores: Vec<_> = keys.iter().map(MemoryStore::new).collect();
                for (store, own) in stores.iter().zip(&prepared).take(signers) {
                    store.insert(&[(sid, own.store.read(sid).unwrap())]).unwrap();
                }
                let complete = |quorum: PartySet, message| {
                    let honest = quorum.iter().filter(|&i| !corrupt.contains(i)).map(usize::from);
                    honest
                        .filter(|&i| round1(&keys[i], &stores[i], &Order { sid, quorum, message }).is_err())
                        .count()
                        == 0
                };
                assert!(Some(first) != quorum || first != second || complete(first, b"m"));
                completed |= complete(first, b"m") && complete(second, b"other");
            }
        }
    }
    completed
}

#[test]
fn the_rules_allow_one_message_for_each_presignature() {
    for (group, signers) in [(REP3, 3), (SHAMIR, 4), (SHAMIR, 5)] {
        assert!(!two_messages_are_completed(group, signers, Rule::Overlap));
        assert!(!two_messages_are_completed(group, signers, Rule::Allot));
        // Here the signers' records do not suffice, and the callers need a log.
        assert!(two_messages_are_completed(group, signers, Rule::External));
    }
}

/// Two honest signers answer for different messages. The hidden value must stay hidden.
#[test]
fn answers_for_different_messages_do_not_open_the_hidden_value() {
    let (pool, pair) = (Pool::new(REP3), PartySet::all(2));
    let mixed = [pool.round1(0, 0, pair, b"m").unwrap(), pool.round1(0, 1, pair, b"other").unwrap()];
    let guess = pool.tickets(0, b"m", &mixed).unwrap()[0].to_bytes();
    let right = pool.tickets(0, b"m", &pool.answers(0, PartySet::new([0, 2]), b"m")).unwrap()[0].to_bytes();
    assert!(guess.chunks(16).zip(right.chunks(16)).all(|(guess, right)| guess != right));
}
