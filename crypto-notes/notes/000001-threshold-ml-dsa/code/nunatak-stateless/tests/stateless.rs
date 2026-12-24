//! One signature for each message: every choice of roles, every schedule and plan, lost caches, copied parties
//! and repeated requests give the same signature bytes, which the definition in the clear fixes.
mod common;

use common::{CALM, ENDS_NONCE, FAILS, SIGNS, Schedule, World, all_roles, four_triples};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::formatted;
use nunatak_stateless::party::Party;
use nunatak_stateless::reference;

fn clear(world: &World, message: &[u8]) -> Vec<u8> {
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    reference::sign_in_clear(&keys, &formatted(b"", message).unwrap()).expect("in the clear").0
}

#[test]
fn every_choice_of_roles_gives_the_same_signature() {
    let mut world = World::generate(Seeds::Run(3));
    let want = clear(&world, b"roles");
    let mut meter = Meter::new(4);
    for roles in all_roles() {
        let (sig, counts) = world.sign(&mut meter, b"", b"roles", CALM, &[roles]).expect("a signature");
        assert_eq!(sig, want, "{roles:?}");
        assert_eq!(counts.failed_triples, 0);
    }
}

#[test]
fn every_schedule_and_plan_gives_the_same_signature() {
    let mut world = World::generate(Seeds::Run(4));
    // Nonce 0 fails at its second attempt and nonce 1 signs, while an attempt on nonce 2, which some schedules run
    // ahead, fails too.
    let wanted = [(0, 1, ENDS_NONCE), (1, 0, SIGNS), (0, 0, FAILS), (2, 0, FAILS)];
    let message = world.message_with("schedules", &wanted);
    let want = clear(&world, &message);
    let mut meter = Meter::new(4);
    let schedules = [
        Schedule { plan: 0, nonces: 1, spare: 0, attempts: 2 },
        Schedule { plan: 1, nonces: 1, spare: 0, attempts: 1 },
        Schedule { plan: 1, nonces: 2, spare: 0, attempts: 4 },
        Schedule { plan: 1, nonces: 4, spare: 0, attempts: 12 },
        Schedule { plan: 0, nonces: 3, spare: 0, attempts: 16 },
    ];
    // The attempts that the definition tests: all before the first pass of each nonce up to the signing one, and it.
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let approved = formatted(b"", &message).unwrap();
    let (_, signing, _) = reference::sign_in_clear(&keys, &approved).unwrap();
    // A lower nonce fails on this message, so the count below has more than one term.
    assert!(signing > 0);
    let mut tested = 0;
    for nu in 0..=signing {
        let mut a = 0;
        while !reference::verdict_in_clear(&keys, &approved, nu, a).unwrap().0 {
            a += 1;
        }
        tested += a as usize + 1;
    }
    for s in schedules {
        let (sig, counts) = world.sign(&mut meter, b"", &message, s, &four_triples()).expect("a signature");
        assert_eq!(sig, want, "{s:?}");
        // Honest parties never end a session early, whatever the schedule.
        assert_eq!(counts.failed_triples, 0, "{s:?} {:?}", world.refusals);
        // The rate of acceptance counts the same attempts on every schedule.
        assert_eq!(world.tested, tested, "{s:?}");
    }
}

#[test]
fn a_party_whose_replies_stop_coming_is_timed_out_and_outlasted() {
    // No reply of party 1 arrives from the fifth round on. Its request stays open until the caller's timer reports
    // it, in the first two triples, and the third, which does not hold it, signs. The twin loses no reply.
    let mut world = World::generate(Seeds::Run(27));
    let want = clear(&world, b"silent");
    let mut meter = Meter::new(4);
    let (sig, counts) = world.sign(&mut meter, b"", b"silent", CALM, &four_triples()).expect("a signature");
    assert_eq!((sig, counts.failed_triples, world.timed_out), (want.clone(), 0, 0));
    meter.tamper(|hop, m| if hop.from_party && hop.party == 1 && hop.step >= 4 { None } else { Some(m) });
    let (sig, counts) = world.sign(&mut meter, b"", b"silent", CALM, &four_triples()).expect("a signature");
    assert_eq!(sig, want);
    assert_eq!((counts.failed_triples, world.timed_out), (2, 2));
    assert_eq!(world.refusals, vec![(1, Abort::Link), (1, Abort::Link)]);
    assert_eq!(world.failed, vec![[0, 1, 2], [3, 0, 1]]);
}

#[test]
fn parties_that_lose_their_caches_replay_and_sign_the_same() {
    let mut world = World::generate(Seeds::Run(5));
    let want = clear(&world, b"replay");
    let mut meter = Meter::new(4);
    world.lose_caches = true;
    let (sig, counts) = world.sign(&mut meter, b"", b"replay", CALM, &four_triples()).expect("a signature");
    assert_eq!(sig, want);
    assert!(counts.replays > 0);
    // A lost cache costs a replay, never a failed triple.
    assert_eq!(counts.failed_triples, 0, "{:?}", world.refusals);
}

#[test]
fn a_party_restored_from_its_stored_keys_signs_the_same() {
    let mut world = World::generate(Seeds::Run(6));
    let want = clear(&world, b"copy");
    let mut meter = Meter::new(4);
    // Sign once, then replace every party by a copy made from its stored keys, and sign again: a copy holds
    // nothing that the original did not.
    let (first, one) = world.sign(&mut meter, b"", b"copy", CALM, &four_triples()).expect("a signature");
    for i in 0..4 {
        world.parties[i] = Party::decode(&world.stored[i]).unwrap();
    }
    let (second, two) = world.sign(&mut meter, b"", b"copy", CALM, &four_triples()).expect("a signature");
    assert_eq!(first, want);
    assert_eq!(second, want);
    assert_eq!((one.failed_triples, two.failed_triples), (0, 0));
}

#[test]
fn key_tags_made_under_an_earlier_version_of_the_rules_still_serve() {
    // Stored keys keep the version of the rules under which their key tags were made, and the lasting keys read it:
    // keys whose tags were made under version 0 sign, and give the signature that the definition fixes.
    let mut world = World::generate(Seeds::Run(23));
    let want = clear(&world, b"version");
    let mut keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    // The version reaches the lasting keys: under version 0 they differ from those under the present one.
    let seed = keys[1].seeds[0];
    let (_, old) = nunatak_stateless::tags::lasting(&seed, &keys[0].kd, 0, 2);
    let (_, new) = nunatak_stateless::tags::lasting(&seed, &keys[0].kd, nunatak_stateless::oracle::RULES, 2);
    assert!(old != new);
    for me in 0..4 {
        for w in 0..4 {
            if w != me {
                let seed = keys[(me + 1) % 4].seeds[me];
                let (chi, masks) = nunatak_stateless::tags::lasting(&seed, &keys[me].kd, 0, w);
                let set = nunatak_stateless::tags::key_tags(&chi, &masks, &keys[me].pieces[w]);
                for g in nunatak_stateless::keys::givers(me, w) {
                    keys[me].key_tags[w][g] = set.clone();
                }
            }
        }
    }
    for me in 0..4 {
        keys[me].rules = 0;
        world.stored[me] = keys[me].encode();
        // The digest of stored keys is taken under the version that they store.
        let n = world.stored[me].len();
        let digest = nunatak_stateless::oracle::view_at(0, b"stored-keys", &world.stored[me][..n - 64]);
        assert_eq!(&world.stored[me][n - 64..], &digest[..]);
        world.parties[me] = Party::decode(&world.stored[me]).unwrap();
    }
    let mut meter = Meter::new(4);
    let (sig, counts) = world.sign(&mut meter, b"", b"version", CALM, &four_triples()).expect("a signature");
    assert_eq!(sig, want);
    assert_eq!(counts.failed_triples, 0);
}

#[test]
fn keys_of_a_later_version_of_the_rules_are_refused() {
    // A later version may draw the lasting keys of tags in another way, so its keys do not load, though their digest
    // holds, in the short form and in the long one. Under the present version and an earlier one they do load.
    let world = World::generate(Seeds::Run(23));
    let now = nunatak_stateless::oracle::RULES;
    for (me, long) in [(0, false), (1, false), (2, true), (3, true)] {
        let mut keys = Keys::decode(&world.stored[me]).unwrap();
        for l in (0..4).filter(|&l| long && l != me) {
            keys.names[l] = [1 + l as u8; 64];
        }
        for (rules, loads) in [(0, true), (now, true), (now + 1, false), (1 << 8, false), (u32::MAX, false)] {
            keys.rules = rules;
            let stored = keys.encode();
            assert_eq!(stored.len() > nunatak_stateless::keys::ENCODED_LEN, long);
            let want = if loads { Ok(rules) } else { Err(Abort::Key) };
            assert_eq!(Keys::decode(&stored).map(|k| k.rules), want, "party {me}, version {rules}");
            assert_eq!(Party::decode(&stored).is_ok(), loads, "party {me}, version {rules}");
        }
    }
}

#[cfg(feature = "cheat")]
#[test]
fn a_triple_that_signs_a_later_message_leaves_the_memory_of_failed_triples() {
    use nunatak_stateless::{adder::Role, link::Kind, party::Lie};
    // Party 3 refuses on the first message, so the triple [2, 3, 0] fails and goes into the memory; for the next
    // message party 3 is whole again, the triple signs, and it leaves the memory.
    let mut world = World::generate(Seeds::Run(26));
    let mut meter = Meter::new(4);
    world.parties[3].cheat(Lie::Mute { kind: Kind::Nonces, role: Role::First, round: 0 });
    world.sign(&mut meter, b"", b"first", CALM, &[[2, 3, 0], [0, 1, 2]]).expect("a signature");
    assert!(world.failed.contains(&[2, 3, 0]), "{:?}", world.failed);
    world.parties[3] = Party::decode(&world.stored[3]).unwrap();
    world.sign(&mut meter, b"", b"second", CALM, &[[2, 3, 0]]).expect("a signature");
    assert!(!world.failed.contains(&[2, 3, 0]), "{:?}", world.failed);
}
