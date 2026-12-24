//! Stored keys that lack a pair key or a giver's key tags, as key generation can leave them. A party names no such
//! peer in a session, makes no MAC for it, and proves with the key tags of the session's dealer. A pair key that can
//! change has a name, which each message carries into its slot. Each refusal has a twin that passes.
mod common;

use common::{Approves, CALM, STAMP, World, all_roles};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::Status;
use nunatak_stateless::keys::{ENCODED_LEN, Keys, givers, pair_name};
use nunatak_stateless::link::{
    Delivery, Fact, Given, Kind, NAME_BYTES, Proof, Reply, Reported, Request, Session, Slots, UNNAMED,
    directed, encrypt, formatted, slot_hash, slot_place,
};
use nunatak_stateless::params::{NONCE_LEN, Q};
use nunatak_stateless::party::Party;
use nunatak_stateless::sign;
use nunatak_stateless::tags::{LASTING, TAG_BYTES, Tag};

const ZERO: [u8; 32] = [0; 32];

/// A dealt key with a name on each pair key, as after key generation, whose stored keys a change has altered, each
/// party decoded again from its new bytes.
fn world_with(change: impl Fn(&mut Keys)) -> World {
    let mut world = World::generate(Seeds::Run(41));
    for i in 0..4 {
        let mut k = Keys::decode(&world.stored[i]).unwrap();
        for l in 0..4 {
            if l != i {
                k.names[l] = pair_name(&k.kd, &k.pair[l], &k.pair[l]);
            }
        }
        change(&mut k);
        world.stored[i] = k.encode();
        world.parties[i] = Party::decode(&world.stored[i]).expect("altered keys decode");
    }
    world.passes = Some(1);
    world
}

/// Takes the pair key with party l from the keys, as a missing part does.
fn drop_pair(k: &mut Keys, l: usize) {
    if k.me != l {
        k.pair[l] = ZERO;
        k.lacks[l] = true;
        k.names[l] = UNNAMED;
    }
}

/// A set of key tags that fails each proof: a challenge has an odd number of signs, so the change never cancels.
fn spoil(set: &mut [Tag]) {
    for tag in set {
        tag[0] = (tag[0] + 1) % Q;
    }
}

/// A session on one item.
fn session(kind: Kind, roles: [usize; 3]) -> Session {
    Session { kind, plan: 1, roles, message: formatted(b"", b"flags").unwrap(), items: vec![(0, 0)] }
}

/// A party's answer to a request.
fn answer(world: &mut World, party: usize, request: Request) -> Result<Vec<u8>, Abort> {
    world.parties[party].answer_on(&request.encode(&STAMP), &formatted(b"", b"flags").unwrap())
}

/// Whether one choice of roles signs in one pass.
fn signs(world: &mut World, roles: [usize; 3]) -> bool {
    world.sign(&mut Meter::new(4), b"", b"flags", CALM, &[roles]).is_ok()
}

#[test]
fn a_pair_key_is_zero_exactly_under_its_flag() {
    // Keys in the short form carry no flags, so each of their pair keys must be held.
    let mut dealt = Keys::decode(&World::generate(Seeds::Run(41)).stored[0]).unwrap();
    assert!(Keys::decode(&dealt.encode()).is_ok());
    dealt.pair[2] = ZERO;
    assert!(matches!(Keys::decode(&dealt.encode()), Err(Abort::Key)));
    let world = world_with(|_| {});
    for (zero, flag, fits) in
        [(false, false, true), (true, true, true), (true, false, false), (false, true, false)]
    {
        let mut k = Keys::decode(&world.stored[0]).unwrap();
        if zero {
            k.pair[2] = ZERO;
        }
        k.lacks[2] = flag;
        if flag {
            k.names[2] = UNNAMED;
        }
        match Keys::decode(&k.encode()) {
            Ok(back) => {
                assert!(fits, "zero {zero}, flag {flag}");
                assert_eq!((*back.pair, back.lacks), (*k.pair, [false, false, flag, false]));
            }
            Err(e) => assert_eq!((fits, e), (false, Abort::Key), "zero {zero}, flag {flag}"),
        }
    }
}

#[test]
fn each_givers_set_comes_back_at_its_place() {
    let world = world_with(|_| {});
    let set = LASTING * TAG_BYTES;
    for me in 0..4 {
        for w in 0..4 {
            if w == me {
                continue;
            }
            let g = givers(me, w);
            assert!(g[0] < g[1] && !g.contains(&me) && !g.contains(&w));
            // Neither set, each alone, two that differ, and one that both gave.
            for (lower, higher, differ) in [
                (false, false, false),
                (true, false, false),
                (false, true, false),
                (true, true, true),
                (true, true, false),
            ] {
                let mut k = Keys::decode(&world.stored[me]).unwrap();
                if differ {
                    k.key_tags[w][g[1]][LASTING - 1][8] ^= 1;
                }
                if !lower {
                    k.key_tags[w][g[0]].clear();
                }
                if !higher {
                    k.key_tags[w][g[1]].clear();
                }
                let bytes = k.encode();
                let sets = if differ { 2 } else { (lower || higher) as usize };
                assert_eq!(bytes.len(), ENCODED_LEN - set + sets * set + 4 * NAME_BYTES + 4);
                let back = Keys::decode(&bytes).unwrap();
                assert!(back.key_tags == k.key_tags, "{me} {w} {lower} {higher} {differ}");
                assert_eq!(back.encode(), bytes);
            }
        }
    }
}

#[test]
fn a_session_that_names_a_flagged_peer_is_refused() {
    let mut flagged = world_with(|k| drop_pair(k, 2));
    let mut whole = world_with(|_| {});
    for roles in all_roles() {
        for party in roles {
            if party == 2 {
                continue;
            }
            let s = session(Kind::Nonces, roles);
            let start = answer(&mut flagged, party, Request::Start(s.clone(), Vec::new()));
            let replay = answer(&mut flagged, party, Request::Replay(s.clone(), Vec::new(), Vec::new()));
            if roles.contains(&2) {
                assert_eq!((start, replay), (Err(Abort::Key), Err(Abort::Key)), "{roles:?} at {party}");
            } else {
                assert!(start.is_ok() && replay.is_ok(), "{roles:?} at {party}");
            }
            assert!(answer(&mut whole, party, Request::Start(s, Vec::new())).is_ok(), "{roles:?} at {party}");
        }
    }
}

#[test]
fn the_three_that_hold_their_pair_keys_sign() {
    let mut world = world_with(|k| drop_pair(k, 2));
    assert!(signs(&mut world, [3, 0, 1]));
    assert!(!signs(&mut world, [0, 1, 2]));
    assert_eq!(world.refusals[0].1, Abort::Key);
}

/// Party 0's answer, as E1 beside D = 1 and E2 = 2, to a rounding under a MAC of party 1 and one in party 2's name
/// under the key that party 0 stores for it.
fn fact_from_one_and_two(world: &mut World) -> Result<Vec<u8>, Abort> {
    let k = Keys::decode(&world.stored[0]).unwrap();
    let s = session(Kind::Attempts, [1, 0, 2]);
    let mu = sign::mu(&k.tr(), &s.message);
    let fact = Fact::Rounding(0, vec![5; NONCE_LEN]);
    let one = directed(&k.pair[1], &k.kd, &mu, 1, 0, &fact);
    let two = directed(&k.pair[2], &k.kd, &mu, 2, 0, &fact);
    answer(world, 0, Request::Start(s, vec![Given { fact, proof: Proof::Pair(one, two) }]))
}

#[test]
fn a_fact_under_a_flagged_pair_key_is_refused() {
    // Anyone can make the MAC under zeros, so a corrupt party 1 could alone prove a false rounding to party 0.
    assert_eq!(fact_from_one_and_two(&mut world_with(|k| drop_pair(k, 2))), Err(Abort::Key));
    assert!(fact_from_one_and_two(&mut world_with(|_| {})).is_ok());
}

/// The reports of parties 3, 0 and 1 in one signing, each with its sender.
fn reports(world: &mut World) -> Vec<(usize, Reported)> {
    let approved = formatted(b"", b"flags").unwrap();
    let s = CALM;
    let order = vec![[3, 0, 1]];
    let mut c =
        common::coordinator(&world.pk, world.kd, &approved, s.plan, s.nonces, s.spare, s.attempts, order)
            .unwrap()
            .with_passes(1);
    let mut out = Vec::new();
    for _ in 0..2000 {
        for (party, request) in c.requests() {
            let reply = world.parties[party].answer_on(&request, &approved);
            for r in Reply::decode(reply.as_ref().unwrap()).unwrap().report {
                out.push((party, r));
            }
            c.take(party, &request, reply);
        }
    }
    assert!(!out.is_empty());
    out
}

#[test]
fn a_report_holds_no_mac_for_a_flagged_peer() {
    for (party, r) in reports(&mut world_with(|k| drop_pair(k, 2))) {
        for x in 0..4 {
            assert_eq!(r.directed[x] == ZERO, x == party || x == 2, "from {party} to {x}");
        }
    }
    for (party, r) in reports(&mut world_with(|_| {})) {
        for x in 0..4 {
            assert_eq!(r.directed[x] == ZERO, x == party, "from {party} to {x}");
        }
    }
}

#[test]
fn a_stop_notice_holds_no_mac_for_a_flagged_peer() {
    let flagged = world_with(|k| drop_pair(k, 2)).parties[0].stop_notice(b"request", Abort::Tag);
    let whole = world_with(|_| {}).parties[0].stop_notice(b"request", Abort::Tag);
    assert_eq!(flagged[2], ZERO);
    assert_ne!(whole[2], ZERO);
    assert_eq!((flagged[1], flagged[3]), (whole[1], whole[3]));
}

#[test]
fn a_prover_uses_the_dealers_set() {
    // The provers 1 and 2 prove to each other beside the givers 0 and 3, and one giver's set at one prover is false.
    for (prover, verifier) in [(1, 2), (2, 1)] {
        for (liar, honest) in [(0, 3), (3, 0)] {
            let mut world = world_with(|k| {
                if k.me == prover {
                    spoil(&mut k.key_tags[verifier][liar]);
                }
            });
            for [e1, e2] in [[1, 2], [2, 1]] {
                assert!(signs(&mut world, [honest, e1, e2]), "{prover} {liar}: {:?}", world.refusals);
                assert!(!signs(&mut world, [liar, e1, e2]), "{prover} {liar}");
                assert_eq!(world.refusals, vec![(verifier, Abort::Tag)], "{prover} {liar}");
            }
        }
    }
}

#[test]
fn a_prover_that_lacks_the_dealers_set_refuses_the_attempts() {
    for (absent, held) in [(0, 3), (3, 0)] {
        let mut world = world_with(|k| {
            if k.me == 1 {
                k.key_tags[2][absent].clear();
            }
        });
        for [e1, e2] in [[1, 2], [2, 1]] {
            assert!(!signs(&mut world, [absent, e1, e2]));
            assert_eq!(world.refusals, vec![(1, Abort::Key)]);
            assert!(signs(&mut world, [held, e1, e2]), "{:?}", world.refusals);
            // A session for nonces uses no key tags, so it starts.
            let s = session(Kind::Nonces, [absent, e1, e2]);
            assert!(answer(&mut world, 1, Request::Start(s, Vec::new())).is_ok());
        }
        // The set for party 2 is not used toward the other verifiers.
        assert!(signs(&mut world, [2, 1, absent]) && signs(&mut world, [absent, held, 1]));
    }
}

/// The message of D = 0 to E2 = 2 in round 0 of a session for nonces.
fn first_message(world: &mut World) -> Vec<u8> {
    let start = Request::Start(session(Kind::Nonces, [0, 1, 2]), Vec::new());
    Reply::decode(&answer(world, 0, start).unwrap()).unwrap().out[2].clone().unwrap()
}

/// The slots of round 0 with this message from D to E2, and the answer of E2 to its delivery.
fn delivered(world: &mut World, message: &[u8]) -> (Slots, Result<Vec<u8>, Abort>) {
    let mut slots = [None; 6];
    slots[slot_place(0, 2)] = Some(slot_hash(&world.kd, message));
    let d = Delivery { inbox: [Some(message.to_vec()), None, None], slots };
    (slots, answer(world, 2, Request::Replay(session(Kind::Nonces, [0, 1, 2]), Vec::new(), vec![d])))
}

#[test]
fn a_message_carries_the_name_of_its_key_and_a_dealt_key_sends_none() {
    let mut named = world_with(|_| {});
    let mut dealt = World::generate(Seeds::Run(41));
    let (long, short) = (first_message(&mut named), first_message(&mut dealt));
    assert_eq!(long[..NAME_BYTES], named.parties[2].keys().names[0]);
    assert_eq!(long[NAME_BYTES..], short);
    assert!(delivered(&mut named, &long).1.is_ok() && delivered(&mut dealt, &short).1.is_ok());
    assert_eq!(delivered(&mut named, &short).1, Err(Abort::Link));
    assert!(signs(&mut named, [0, 1, 2]));
}

#[test]
fn one_ciphertext_under_a_changed_pair_key_is_refused_or_fills_another_slot() {
    let mut before = world_with(|_| {});
    let first = first_message(&mut before);
    let (old_slots, old_answer) = delivered(&mut before, &first);
    assert!(old_answer.is_ok());
    // The dealer's pair key with E2 changes, as a new part changes it, and the dealer makes the same ciphertext with
    // a MAC under the new key.
    let (key, name) = ([9; 32], [6; NAME_BYTES]);
    let mut after = world_with(|k| {
        if k.me == 2 {
            (k.pair[0], k.names[0]) = (key, name);
        }
    });
    let s = session(Kind::Nonces, [0, 1, 2]);
    let v0 = s.first_view(&after.kd, &sign::mu(&after.parties[2].keys().tr(), &s.message));
    let ciphertext = &first[NAME_BYTES..first.len() - 32];
    let pad = encrypt(&key, &v0, 0, 2, &vec![0; ciphertext.len()]);
    let plain: Vec<u8> = ciphertext.iter().zip(&pad).map(|(c, p)| c ^ p).collect();
    let again = encrypt(&key, &v0, 0, 2, &plain);
    assert_eq!(again[..ciphertext.len()], *ciphertext);
    // Under the old name E2 refuses. Under the new name it answers, and the slot holds that name.
    let (_, refused) = delivered(&mut after, &[&first[..NAME_BYTES], &again[..]].concat());
    assert_eq!(refused, Err(Abort::Link));
    let (new_slots, answered) = delivered(&mut after, &[&name[..], &again[..]].concat());
    assert!(answered.is_ok());
    assert_ne!(new_slots, old_slots);
}

/// Gives the evaluators in the list a new pair key and name for each other, as a new part of party 1 does.
fn new_pair(k: &mut Keys, at: &[usize]) {
    if at.contains(&k.me) {
        (k.pair[3 - k.me], k.names[3 - k.me]) = ([9; 32], [6; NAME_BYTES]);
    }
}

/// The messages of one reply, to each role.
type Sent = [Option<Vec<u8>>; 3];

/// One signing by D = 0, E1 = 1 and E2 = 2. After its first reply party 2 is made from these stored keys, if any.
/// The messages that party 2 sent, its refusals, and whether the signing ended.
fn run_with(world: &mut World, later: Option<Vec<u8>>) -> (Vec<Sent>, Vec<Abort>, bool) {
    let approved = formatted(b"", b"flags").unwrap();
    let s = CALM;
    let order = vec![[0, 1, 2]];
    let mut c =
        common::coordinator(&world.pk, world.kd, &approved, s.plan, s.nonces, s.spare, s.attempts, order)
            .unwrap()
            .with_passes(1);
    let (mut sent, mut refused, mut later) = (Vec::new(), Vec::new(), later);
    for _ in 0..2000 {
        for (party, request) in c.requests() {
            let reply = world.parties[party].answer_on(&request, &approved);
            if party == 2 {
                match &reply {
                    Ok(bytes) => sent.push(Reply::decode(bytes).unwrap().out),
                    Err(e) => refused.push(*e),
                }
                if let Some(bytes) = later.take() {
                    world.parties[2] = Party::decode(&bytes).unwrap();
                }
            }
            c.take(party, &request, reply);
        }
    }
    (sent, refused, matches!(c.status(), Status::Signed(_)))
}

#[test]
fn a_signer_with_a_new_pair_key_keeps_no_session_and_no_salt_of_the_old_one() {
    let mut paired = world_with(|k| new_pair(k, &[1, 2]));
    let stored = paired.stored[2].to_vec();
    let (want, none, signed) = run_with(&mut paired, None);
    assert!(signed && none.is_empty());
    // Party 2 starts under the old key and then takes the new one. It asks for the session whole, and each of its
    // messages, the levels of its proofs among them, equals that of a run under the new key from the start.
    let (sent, refused, signed) = run_with(&mut world_with(|k| new_pair(k, &[1])), Some(stored));
    assert_eq!((refused, signed), (vec![Abort::Cache], true));
    assert!(sent == want);
    // A party that keeps its old keys opens nothing under the new name.
    let (_, refused, signed) = run_with(&mut world_with(|k| new_pair(k, &[1])), None);
    assert_eq!((refused, signed), (vec![Abort::Link], false));
}
