//! The view fixes the set of key tags with which an evaluator proves. A party that lost its writes takes its sets anew
//! under the same names of pair keys, so a corrupt giver can hand it another set and, as dealer, run one session again.
mod common;

use common::{Approves, FAILS, SIGNS, STAMP, World, coordinator};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::Status;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{
    Delivery, Reply, Request, decrypt_named, encrypt_named, formatted, next_view, slot_hash, slot_place,
};
use nunatak_stateless::oracle::View;
use nunatak_stateless::party::Party;

const SEEDS: Seeds = Seeds::Fixed("held sets");
/// The replies in which the evaluators prove (E + 1), and in which E2 and E1 first show tags, on plan 1.
const PROOFS: usize = 4;
const STEP_SIX: usize = 7;
const STEP_SEVEN: usize = 8;

/// One request of the session for attempts, with the number of its reply.
struct Turn {
    party: usize,
    round: usize,
    request: Vec<u8>,
    reply: Result<Vec<u8>, Abort>,
}

impl Turn {
    /// The message to the role in a place.
    fn to(&self, place: usize) -> Option<Vec<u8>> {
        Reply::decode(self.reply.as_ref().ok()?).ok()?.out[place].clone()
    }
}

/// The first session for attempts of the triple (0, 1, 2).
fn session(stored: &[Vec<u8>], approved: &[u8]) -> Vec<Turn> {
    let mut parties: Vec<Party> = stored.iter().map(|b| Party::decode(b).unwrap()).collect();
    let (pk, kd) = (parties[0].keys().pk.clone(), parties[0].keys().kd);
    let mut c = coordinator(&pk, kd, approved, 1, 1, 0, 2, vec![[0, 1, 2]]).unwrap().with_passes(1);
    let (mut turns, mut rounds, mut attempts) = (Vec::new(), [0; 4], false);
    while *c.status() == Status::Going {
        for (party, request) in c.requests() {
            if let Ok(Request::Start(s, _)) = Request::decode(&request) {
                if attempts && rounds[party] > 0 {
                    return turns;
                }
                attempts = s.items.len() == 2;
                rounds[party] = 0;
            }
            let reply = parties[party].answer_on(&request, approved);
            if attempts {
                let (request, reply) = (request.clone(), reply.clone());
                turns.push(Turn { party, round: rounds[party], request, reply });
                rounds[party] += 1;
            }
            c.take(party, &request, reply);
        }
    }
    turns
}

fn turn(turns: &[Turn], party: usize, round: usize) -> &Turn {
    turns.iter().find(|t| t.party == party && t.round == round).expect("a turn")
}

/// Generated keys, and a message whose first attempt fails and whose second signs.
fn generated() -> (Vec<Vec<u8>>, Vec<u8>) {
    let world = World::keygen(&mut Meter::new(4), SEEDS);
    let message = world.message_with("held sets", &[(0, 0, FAILS), (0, 1, SIGNS)]);
    (world.stored.iter().map(|b| b.to_vec()).collect(), formatted(b"", &message).unwrap())
}

/// The stored keys with one value changed in the set that an evaluator holds from a giver for the other evaluator.
fn with_other_set(stored: &[Vec<u8>], party: usize, giver: usize, at: usize) -> Vec<Vec<u8>> {
    let mut keys = Keys::decode(&stored[party]).unwrap();
    let value = &mut keys.key_tags[3 - party][giver][at / 9][at % 9];
    *value = if *value == 0 { 1 } else { *value - 1 };
    let mut out = stored.to_vec();
    out[party] = keys.encode().to_vec();
    out
}

/// The pairs of unequal messages between the evaluators in two runs that agree in many bytes after the name, as two
/// texts under one pad do, and the number of unequal pairs.
fn under_one_pad(a: &[Turn], b: &[Turn]) -> (Vec<(usize, usize)>, usize) {
    let (mut found, mut unequal) = (Vec::new(), 0);
    for x in a.iter().filter(|t| t.party != 0) {
        let Some(y) = b.iter().find(|t| (t.party, t.round) == (x.party, x.round)) else { continue };
        if let (Some(m), Some(n)) = (x.to(3 - x.party), y.to(3 - x.party))
            && m != n
        {
            unequal += 1;
            let equal = m[64..].iter().zip(&n[64..]).filter(|(p, q)| p == q).count();
            if equal > 8 + m.len() / 32 {
                found.push((x.party, x.round));
            }
        }
    }
    (found, unequal)
}

#[test]
fn another_set_from_the_dealer_puts_no_two_messages_under_one_pad() {
    let (stored, approved) = generated();
    let first = session(&stored, &approved);
    for (party, shows) in [(2, STEP_SIX), (1, STEP_SEVEN)] {
        // All of polynomials 5 to 10 change, so that each tag of steps 6 and 7 reads a changed value.
        let mut other = stored.clone();
        for at in 1280..2816 {
            other = if at % 16 == 0 { with_other_set(&other, party, 0, 9 * at) } else { other };
        }
        let second = session(&other, &approved);
        assert_ne!(turn(&first, party, shows).to(3 - party), turn(&second, party, shows).to(3 - party));
        let (found, unequal) = under_one_pad(&first, &second);
        assert!(found.is_empty() && unequal > 0, "party {party}: {found:?} of {unequal}");
    }
}

#[test]
fn each_value_of_the_dealers_set_enters_the_view_and_no_other_set_does() {
    let (stored, approved) = generated();
    let first = session(&stored, &approved);
    let replay = |stored: &[Vec<u8>], party: usize| {
        let mut p = Party::decode(&stored[party]).unwrap();
        let asked = first.iter().filter(|t| t.party == party);
        asked.map(|t| p.answer_on(&t.request, &approved)).collect::<Vec<_>>()
    };
    for party in [1, 2] {
        let replies: Vec<_> = first.iter().filter(|t| t.party == party).map(|t| t.reply.clone()).collect();
        assert!(replay(&stored, party) == replies);
        assert!(replay(&with_other_set(&stored, party, 3, 0), party) == replies, "the other giver's set");
        for at in [0, 8, 9 * 1280, 9 * 2816 - 1] {
            let again = replay(&with_other_set(&stored, party, 0, at), party);
            assert!(again[..PROOFS] == replies[..PROOFS] && again[PROOFS] != replies[PROOFS], "value {at}");
            assert_eq!(again[PROOFS + 1], Err(Abort::Link), "value {at}");
        }
    }
}

/// D's answer after the round of the proofs, with a change of the plain message of the evaluator in a place.
fn dealer_on(
    stored: &[Vec<u8>],
    approved: &[u8],
    place: usize,
    change: fn(&mut Vec<u8>),
) -> (usize, Option<Abort>) {
    let turns = session(stored, approved);
    let mut dealer = Party::decode(&stored[0]).unwrap();
    let mut before: View = [0; 64];
    for round in 0..=PROOFS {
        let request = &turn(&turns, 0, round).request;
        dealer.answer_on(request, approved).unwrap();
        if let Ok(Request::Next(view, _)) = Request::decode(request) {
            before = view;
        }
    }
    let Ok(Request::Next(_, d)) = Request::decode(&turn(&turns, 0, PROOFS + 1).request) else {
        panic!("no round")
    };
    let keys = Keys::decode(&stored[0]).unwrap();
    let (pair, name) = (&keys.pair[place], &keys.names[place]);
    let mut plain = decrypt_named(pair, name, &before, place, 0, d.inbox[place].as_ref().unwrap()).unwrap();
    let length = plain.len();
    change(&mut plain);
    let sealed = encrypt_named(pair, name, &before, place, 0, &plain);
    let Delivery { mut inbox, mut slots } = d;
    slots[slot_place(place, 0)] = Some(slot_hash(&keys.kd, &sealed));
    inbox[place] = Some(sealed);
    let request = Request::Next(next_view(&before, &slots), Delivery { inbox, slots });
    (length, dealer.answer_on(&request.encode(&STAMP), approved).err())
}

#[test]
fn the_dealer_takes_the_hash_at_its_length_under_named_keys_alone() {
    let (named, approved) = generated();
    let world = World::generate(SEEDS);
    let dealt: Vec<Vec<u8>> = world.stored.iter().map(|b| b.to_vec()).collect();
    for place in [1, 2] {
        assert_eq!(dealer_on(&named, &approved, place, |_| {}), (352, None));
        assert_eq!(dealer_on(&named, &approved, place, |m| m[351] ^= 1), (352, None));
        assert_eq!(dealer_on(&named, &approved, place, |m| m.truncate(288)), (352, Some(Abort::Malformed)));
        assert_eq!(dealer_on(&named, &approved, place, |m| m.push(0)), (352, Some(Abort::Malformed)));
        assert_eq!(dealer_on(&dealt, &approved, place, |_| {}), (288, None));
        assert_eq!(dealer_on(&dealt, &approved, place, |m| m.resize(352, 0)), (288, Some(Abort::Malformed)));
    }
}

/// The move itself: party 2 loses its writes, and party 0 gives a false set in the repair.
#[cfg(feature = "cheat")]
#[test]
fn a_false_set_in_a_repair_keeps_the_names_and_changes_the_view() {
    use common::{drive_keygen, first_coordinator, keygen_parties};
    use nunatak_stateless::keygen::{self, Lie};
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let (mut meter, mut c, mut kept) = (Meter::new(4), first_coordinator(&purpose), vec![None; 4]);
    assert!(drive_keygen(&mut meter, &mut c, &mut parties, &mut kept).done);
    let stored: Vec<Vec<u8>> = kept.iter().map(|b| b.as_ref().unwrap().to_vec()).collect();
    let (_, secret) = nunatak_stateless::ext::identity(&SEEDS.get("identity", 2, 0));
    parties[2] = keygen::Party::after_loss(2, &purpose, &secret, &parties[2].disk().encode()).unwrap();
    parties[0].cheat(Lie::FalseKeyTags);
    assert!(c.repair(2) && drive_keygen(&mut meter, &mut c, &mut parties, &mut kept).done);
    let mut other = stored.clone();
    other[2] = kept[2].as_ref().unwrap().to_vec();
    let (old, new) = (Keys::decode(&stored[2]).unwrap(), Keys::decode(&other[2]).unwrap());
    assert!(old.names == new.names && old.key_tags[1][0] != new.key_tags[1][0]);
    let approved = formatted(b"", b"after a repair").unwrap();
    let (first, second) = (session(&stored, &approved), session(&other, &approved));
    let view = |turns: &[Turn]| match Request::decode(&turn(turns, 2, STEP_SIX).request) {
        Ok(Request::Next(view, _)) => view,
        _ => panic!("no round"),
    };
    assert_ne!(view(&first), view(&second));
}
