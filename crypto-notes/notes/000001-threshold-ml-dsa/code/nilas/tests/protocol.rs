//! Whole runs, honest and not. Each refusal has a twin that passes.
mod common;

use common::{DOMAIN, Live, Stop, World, numbers, terms};
use harness::meter::Hop;
use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase, stock};
use mldsa::{Q, Set};
use nilas::certificate::{Identity, Terms, VOUCH, check, false_vouch, head, statement};
use nilas::commit::{KEY, NONCE, SHARE, key_id, pad_bits, pad_mod_q};
use nilas::coordinator::{Fault, Opening};
use nilas::list::{Group, List};
use nilas::params::ROWS;
use nilas::party::{Bound, Nonce, Offer, Opened, Signer, Statement, message_of, signers_of, terms_of};
use nilas::suite::{RETIRE_BELOW, WORST};
use nilas::vector::{L, packed_len};
use nilas::{Abort, PK_LEN, ext};

fn start(label: &'static str, t: usize, n: usize) -> (World, Meter, Live) {
    let mut world = World::new(Set::MlDsa65, t, n, Seeds::Fixed(label));
    let mut meter = Meter::new(n);
    let live = world.keygen(&mut meter, &(n - t..n).collect::<Vec<_>>()).unwrap();
    (world, meter, live)
}

fn blamed(party: u8, why: Abort) -> Stop {
    Stop::Fault(Fault { party: Some(party), why })
}

/// Key generation and one signature at 3 of 5 by parties 3, 4 and 5, with one message altered on its way.
fn altered(at: (Phase, u64, usize, bool), change: impl Fn(&mut Vec<u8>) + 'static) -> Result<usize, Stop> {
    let mut world = World::new(Set::MlDsa65, 3, 5, Seeds::Fixed("altered"));
    let mut meter = Meter::new(5);
    let mut done = false;
    meter.tamper(move |hop: Hop, mut message| {
        if !done && (hop.phase, hop.step as u64, hop.party, hop.from_party) == at {
            done = true;
            change(&mut message);
        }
        Some(message)
    });
    let mut live = world.keygen(&mut meter, &[2, 3, 4])?;
    Ok(world.sign(&mut meter, &mut live, b"ctx", b"message")?.len())
}

/// Sets the last 23 bits of a message.
fn last_value(x: u32) -> impl Fn(&mut Vec<u8>) {
    move |m| {
        let at = m.len() - 3;
        let word = (x << 1 | (m[at] & 1) as u32).to_le_bytes();
        m[at..].copy_from_slice(&word[..3]);
    }
}

#[test]
fn every_row_signs_at_both_ends() {
    let mut low = 2;
    for row in ROWS {
        for t in [low, row.t_max] {
            let (mut world, mut meter, mut live) = start("rows", t, (t + 2).min(128));
            let key = check(world.group.list(), &live.certificate).unwrap();
            for ctx in [&b""[..], b"context"] {
                let signature = world.sign(&mut meter, &mut live, ctx, b"message").unwrap();
                assert!(key.verify(100, ctx, b"message", &signature));
                stock::assert_refused(&key.pk, ctx, b"other", &signature);
            }
        }
        low = row.t_max + 1;
    }
}

#[test]
fn identity_keys_may_be_larger() {
    let mut world = World::new(Set::MlDsa87, 2, 3, Seeds::Fixed("larger"));
    let live = world.keygen(&mut Meter::new(3), &[0, 2]).unwrap();
    assert_eq!(live.certificate.len(), 1 + 2 + PK_LEN + 17 + 2 * 4627);
    assert!(check(world.group.list(), &live.certificate).is_ok());
}

#[test]
fn a_new_key_signs_in_three_rounds() {
    let mut world = World::new(Set::MlDsa65, 3, 5, Seeds::Fixed("first"));
    let mut meter = Meter::new(5);
    let (live, signature) = world.first(&mut meter, &[0, 1, 4], b"message").unwrap();
    assert_eq!(meter.of(Phase::Online).rounds, 3);
    assert!(check(world.group.list(), &live.certificate).unwrap().verify(
        200,
        b"",
        b"message",
        &signature.unwrap()
    ));
}

#[test]
fn sessions_overlap_and_finish_in_any_order() {
    let (mut world, mut meter, mut live) = start("overlap", 3, 5);
    let nonces: Vec<_> = (0..3).map(|_| world.commit(&mut meter, &mut live).unwrap()).collect();
    let group = &world.group;
    let mut open = Vec::new();
    for (k, (nonces, sent)) in nonces.into_iter().enumerate() {
        let (session, request) = live.key.reveal(group, &sent, &[k as u8; 32], b"", &[k as u8]).unwrap();
        let signers = live.signers.iter_mut().zip(nonces);
        let moves = signers.map(|(s, y)| s.reveal(group, y, &request, b"", &[k as u8]).unwrap());
        let (bound, openings): (Vec<_>, Vec<_>) = moves.unzip();
        assert!(bound[0].accepts(group, &live.signers[0], 1, &openings[1]));
        assert!(!bound[0].accepts(group, &live.signers[0], 1, &openings[2]));
        open.push((k, bound, session.answer(group, &live.key, &openings).unwrap()));
    }
    for (k, bound, (asked, request)) in open.into_iter().rev() {
        let most = (group.row().budget - 1500) / WORST as u32;
        assert!(live.key.fits(group, &asked, most) && !live.key.fits(group, &asked, most + 1));
        assert!(!live.key.fits(group, &asked, 1 << 31));
        let signers = live.signers.iter_mut().zip(bound);
        let responses: Vec<_> = signers.map(|(s, b)| s.answer(group, b, &request).unwrap()).collect();
        let signature = live.key.combine(group, asked, &responses).unwrap().unwrap();
        stock::assert_verifies(live.key.public_key(), b"", &[k as u8], &signature);
    }
}

#[test]
fn signers_stop_at_the_budget() {
    let (mut world, mut meter, mut live) = start("budget", 68, 68);
    live.careful = false;
    let (mut sessions, mut retired) = (0, None);
    let stop = loop {
        if retired.is_none() && live.key.spent(&world.group) {
            retired = Some(sessions);
        }
        let nonces = world.commit(&mut meter, &mut live).unwrap();
        match world.session(&mut meter, &mut live, nonces, b"", b"message") {
            Ok(_) => sessions += 1,
            Err(stop) => break stop,
        }
    };
    assert_eq!(stop, Stop::Refused(1, Abort::Budget));
    let cap = world.group.row().cap;
    assert!(sessions > cap * 3 / 4 && sessions < cap && retired.unwrap() <= sessions);
}

#[test]
fn dropped_sessions_use_up_the_budget() {
    let (mut world, mut meter, mut live) = start("dropped", 68, 68);
    let drops = (world.group.row().budget - 1500) / WORST as u32;
    for k in 0..=drops {
        // While the reserve leaves room, a session still signs. One more dropped session ends that.
        let nonces = world.commit(&mut meter, &mut live).unwrap();
        assert!(live.key.room_beside(&world.group, k));
        let result = world.session(&mut meter, &mut live, nonces, b"", b"message");
        assert!(result.is_ok(), "{k}");
        let (nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
        let (_, request) = live.key.reveal(&world.group, &sent, &[0; 32], b"", b"dropped").unwrap();
        for (signer, nonce) in live.signers.iter_mut().zip(nonces) {
            signer.reveal(&world.group, nonce, &request, b"", b"dropped").unwrap();
        }
    }
    assert!(!live.key.room_beside(&world.group, drops + 1));
    live.open = drops + 1;
    let nonces = world.commit(&mut meter, &mut live).unwrap();
    assert_eq!(world.session(&mut meter, &mut live, nonces, b"", b"message"), Err(Stop::Retired));
    live.careful = false;
    let nonces = world.commit(&mut meter, &mut live).unwrap();
    let result = world.session(&mut meter, &mut live, nonces, b"", b"message");
    assert_eq!(result, Err(Stop::Refused(1, Abort::Budget)));
}

#[test]
fn parties_refuse_false_requests() {
    use Phase::{Keygen, Online};
    assert!(altered((Keygen, 1, 3, false), |_| ()).is_ok());
    let refused = |why| Err(Stop::Refused(4, why));
    let flip = |at: usize| move |m: &mut Vec<u8>| m[at] ^= 1;
    let (terms, sum) = (17, 17 + 3 + 192 + 32);
    // Open: terms, signer set, own digest, a value above q, length.
    assert_eq!(altered((Keygen, 1, 3, false), |m| m[15] = 1), refused(Abort::Disagreement));
    assert_eq!(altered((Keygen, 1, 3, false), move |m| m[terms + 1] = 2), refused(Abort::SignerSet));
    assert_eq!(altered((Keygen, 1, 3, false), move |m| m[terms] = 4), refused(Abort::SignerSet));
    assert_eq!(altered((Keygen, 1, 3, false), move |m| m[terms + 2] = 6), refused(Abort::SignerSet));
    assert_eq!(altered((Keygen, 1, 3, false), flip(terms + 3 + 64)), refused(Abort::OwnCommitment));
    assert_eq!(altered((Keygen, 1, 3, false), move |m| m[sum..sum + 3].fill(255)), refused(Abort::Malformed));
    assert_eq!(altered((Keygen, 1, 3, false), last_value(Q)), refused(Abort::Malformed));
    assert_ne!(altered((Keygen, 1, 3, false), last_value(Q - 1)), refused(Abort::Malformed));
    assert_eq!(altered((Keygen, 1, 3, false), |m| m.push(0)), refused(Abort::Malformed));
    // Finish and Answer: each opening, the own one too, and the length.
    for (phase, step) in [(Keygen, 2), (Online, 1)] {
        for at in [0, 48, 143] {
            assert_eq!(altered((phase, step, 3, false), flip(at)), refused(Abort::Opening));
        }
        assert_eq!(altered((phase, step, 3, false), |m| m.truncate(143)), refused(Abort::Malformed));
    }
    // Reveal: context, message, own digest and length. A false digest of another party shows at Answer.
    for back in [1, 8, 11] {
        let change = move |m: &mut Vec<u8>| *m.iter_mut().nth_back(back - 1).unwrap() ^= 1;
        assert_eq!(altered((Online, 0, 3, false), change), refused(Abort::Disagreement));
    }
    assert_eq!(altered((Online, 0, 3, false), flip(32 + 64)), refused(Abort::OwnCommitment));
    assert_eq!(altered((Online, 0, 3, false), |m| m.truncate(100)), refused(Abort::Malformed));
    assert_eq!(altered((Online, 0, 3, false), flip(32)), refused(Abort::Opening));
}

#[test]
fn a_party_with_another_view_yields_no_certificate_or_signature() {
    use Phase::{Keygen, Online};
    // Another salt or sum at Open gives that party another key, so its vouch does not fit.
    for at in [17 + 3 + 192, 17 + 3 + 192 + 32] {
        assert_eq!(
            altered((Keygen, 1, 3, false), move |m| m[at..at + 23].fill(1)),
            Err(blamed(4, Abort::Vouch))
        );
    }
    // Another salt or sum at Reveal gives it another challenge.
    assert_eq!(altered((Online, 0, 3, false), |m| m[0] ^= 1), Err(blamed(4, Abort::Response)));
    assert_eq!(altered((Online, 0, 3, false), |m| m[224..324].fill(7)), Err(blamed(4, Abort::Response)));
}

#[test]
fn the_coordinator_names_false_replies() {
    use Phase::{Keygen, Offline, Online};
    let flip = |at: usize| move |m: &mut Vec<u8>| m[at] ^= 64;
    for (phase, step) in [(Keygen, 0), (Keygen, 1), (Keygen, 2), (Offline, 0), (Online, 0), (Online, 1)] {
        assert_eq!(altered((phase, step, 4, true), |m| m.push(0)), Err(blamed(5, Abort::Malformed)));
    }
    assert_eq!(altered((Keygen, 0, 4, true), |m| m[64..67].fill(255)), Err(blamed(5, Abort::Malformed)));
    assert_eq!(altered((Keygen, 0, 4, true), last_value(Q)), Err(blamed(5, Abort::Malformed)));
    assert_ne!(altered((Keygen, 0, 4, true), last_value(Q - 1)), Err(blamed(5, Abort::Malformed)));
    assert_eq!(altered((Keygen, 1, 4, true), flip(0)), Err(blamed(5, Abort::Opening)));
    assert_eq!(altered((Keygen, 2, 4, true), flip(100)), Err(blamed(5, Abort::Vouch)));
    assert_eq!(altered((Online, 0, 4, true), flip(47)), Err(blamed(5, Abort::Opening)));
    assert_eq!(altered((Online, 1, 4, true), flip(0)), Err(blamed(5, Abort::Response)));
    // A false offer or opening is named at the earlier places too.
    for i in [2, 3] {
        let named = |why| Err(blamed(i as u8 + 1, why));
        assert_eq!(altered((Keygen, 0, i, true), last_value(Q)), named(Abort::Malformed));
        assert_eq!(altered((Keygen, 1, i, true), flip(0)), named(Abort::Opening));
        assert_eq!(altered((Online, 0, i, true), flip(47)), named(Abort::Opening));
    }
    // A party that alters its padded share or nonce has no short response for it.
    assert_eq!(altered((Keygen, 0, 4, true), |m| m[64..400].fill(1)), Err(blamed(5, Abort::Response)));
    assert_eq!(altered((Offline, 0, 4, true), |m| m[64..400].fill(1)), Err(blamed(5, Abort::Response)));
}

#[test]
fn nonces_serve_their_own_signer_alone() {
    let (mut world, mut meter, mut live) = start("foreign", 2, 2);
    let mut other = world.keygen(&mut meter, &[0, 1]).unwrap();
    let (mut nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
    let group = &world.group;
    let (_, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
    let refused = other.signers[1].reveal(group, nonces.pop().unwrap(), &request, b"", b"m");
    assert_eq!(refused.err(), Some(Abort::OwnCommitment));
    let (bound, opening) = live.signers[0].reveal(group, nonces.pop().unwrap(), &request, b"", b"m").unwrap();
    let refused = live.signers[1].answer(group, bound, &[opening.clone(), opening].concat());
    assert_eq!(refused.err(), Some(Abort::OwnCommitment));
}

#[test]
fn all_states_of_a_run_give_the_name_of_its_key() {
    let world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("name"));
    let group = &world.group;
    let run = |salt: [u8; 32]| {
        let offer = |i: u8| Offer::new(group, i, &[i; 64], &[0; 64]).unwrap();
        let (offers, sent): (Vec<_>, Vec<_>) = [1, 3].map(offer).into_iter().unzip();
        let digests = [&sent[0][..64], &sent[1][..64]].concat();
        let kid = key_id(&KEY, &group.list().hash, &[1, 3], &digests, &salt, &terms().encode());
        let (opening, request) = Opening::new(group, &[1, 3], &sent, &salt, &terms()).unwrap();
        assert_eq!(*opening.kid(), kid);
        let (opened, openings): (Vec<_>, Vec<_>) =
            offers.into_iter().map(|x| x.open(group, &request, &terms()).unwrap()).unzip();
        let (key, request) = opening.finish(group, &openings).unwrap();
        assert_eq!(*key.kid(), kid);
        for x in opened {
            assert_eq!(*x.kid(), kid);
            assert_eq!(*x.finish(group, &request).unwrap().0.kid(), kid);
        }
        kid
    };
    assert_ne!(run([0; 32]), run([1; 32]));
}

#[test]
fn a_repeated_seed_gives_another_nonce() {
    let (world, _, mut live) = start("repeat", 2, 3);
    let (_, first) = live.signers[0].commit(&world.group, &[1; 64]).unwrap();
    let (_, second) = live.signers[0].commit(&world.group, &[1; 64]).unwrap();
    assert_ne!(first[..64], second[..64]);
}

#[test]
fn long_contexts_and_foreign_identities_are_refused() {
    let (mut world, mut meter, mut live) = start("context", 2, 3);
    assert!(world.sign(&mut meter, &mut live, &[1; 255], b"m").is_ok());
    let (mut nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
    let group = &world.group;
    assert!(live.key.reveal(group, &sent, &[0; 32], &[1; 256], b"m").is_err());
    let (_, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
    let refused = live.signers[1].reveal(group, nonces.pop().unwrap(), &request, &[1; 256], b"m");
    assert_eq!(refused.err(), Some(Abort::Disagreement));

    assert_eq!(Offer::new(group, 0, &[0; 64], &[0; 64]).err(), Some(Abort::SignerSet));
    assert_eq!(Offer::new(group, 4, &[0; 64], &[0; 64]).err(), Some(Abort::SignerSet));
    let (offers, sent): (Vec<_>, Vec<_>) =
        [1, 2].map(|i| Offer::new(group, i, &[i; 64], &[0; 64]).unwrap()).into_iter().unzip();
    let (opening, request) = Opening::new(group, &numbers(&[0, 1]), &sent, &[0; 32], &terms()).unwrap();
    let (mut opened, openings): (Vec<_>, Vec<_>) =
        offers.into_iter().map(|o| o.open(group, &request, &terms()).unwrap()).unzip();
    assert!(opened[0].accepts(group, 1, &openings[1]) && !opened[0].accepts(group, 1, &openings[0]));
    let (_, request) = opening.finish(group, &openings).unwrap();
    let (_, statement) = opened.pop().unwrap().finish(group, &request).unwrap();
    assert!(statement.vouch(group, &world.identities[1], &[0; 32]).is_ok());
    assert_eq!(statement.vouch(group, &world.identities[0], &[0; 32]).err(), Some(Abort::Identity));
    let keys = [1, 0, 2].map(|i| world.identities[i].public_key().to_vec());
    let swapped = Group::new(&List::encode(Set::MlDsa65, 2, 1000, &keys), &DOMAIN).unwrap();
    assert_eq!(statement.vouch(&swapped, &world.identities[0], &[0; 32]).err(), Some(Abort::List));
}

#[test]
fn an_identity_key_vouches_in_a_process_of_its_own() {
    let world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("apart"));
    let group = &world.group;
    let (offers, sent): (Vec<_>, Vec<_>) =
        [1, 3].map(|i| Offer::new(group, i, &[i; 64], &[0; 64]).unwrap()).into_iter().unzip();
    let (opening, request) = Opening::new(group, &[1, 3], &sent, &[0; 32], &terms()).unwrap();
    let (opened, openings): (Vec<_>, Vec<_>) =
        offers.into_iter().map(|o| o.open(group, &request, &terms()).unwrap()).unzip();
    let (key, request) = opening.finish(group, &openings).unwrap();
    let made: Vec<_> = opened.into_iter().map(|o| o.finish(group, &request).unwrap().1).collect();
    // Only bytes cross to the process of the key, and the vouch is the one that the run's own value gives.
    let vouch = |i: u8, key: usize, bytes: &[u8]| {
        Statement::load(group, i, bytes)?.vouch(group, &world.identities[key], &[i; 32])
    };
    let vouches = [vouch(1, 0, made[0].bytes()).unwrap(), vouch(3, 2, made[1].bytes()).unwrap()];
    assert_eq!(vouches[1], made[1].vouch(group, &world.identities[2], &[3; 32]).unwrap());
    assert!(check(&List::decode(&world.list).unwrap(), &key.certificate(group, &vouches).unwrap()).is_ok());
    assert_eq!(vouch(1, 2, made[0].bytes()).err(), Some(Abort::Identity));

    let changed = |i, change: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = made[0].bytes().to_vec();
        change(&mut bytes);
        Statement::load(group, i, &bytes).err()
    };
    let (pk, dates) = (67, 67 + PK_LEN);
    assert_eq!([0, 1, 2, 3, 4].map(|i| changed(i, &|_| ()).is_none()), [false, true, false, true, false]);
    assert_eq!(changed(2, &|_| ()), Some(Abort::SignerSet));
    for (at, to, why) in [
        (0, 1, Abort::List),
        (63, 1, Abort::List),
        (64, 1, Abort::Malformed),
        (66, 2, Abort::SignerSet),
        (66, 7, Abort::SignerSet),
        (pk, 1, Abort::List),
        (pk + 31, 1, Abort::List),
        (dates + 1, 1, Abort::Terms),
        (dates + 10, 1, Abort::Terms),
        (dates + 16, 1, Abort::Malformed),
    ] {
        assert_eq!(changed(1, &|b| b[at] ^= to), Some(why), "byte {at}");
    }
    assert_eq!(changed(1, &|b| b.push(0)), Some(Abort::Malformed));
    for len in [0, 1, 64, pk, dates, dates + 16] {
        assert_eq!(changed(1, &|b| b.truncate(len)), Some(Abort::Malformed));
    }
    let noted = |b: &mut Vec<u8>| (b[dates + 16] = 1, b.push(0)).1;
    assert_eq!(changed(1, &noted), None);
}

#[test]
fn verifiers_refuse_false_certificates() {
    let (mut world, mut meter, mut live) = start("certificate", 3, 5);
    let signature = world.sign(&mut meter, &mut live, b"", b"m").unwrap();
    let list = world.group.list();
    let key = check(list, &live.certificate).unwrap();
    let times = [99, 100, 200, 201].map(|now| key.verify(now, b"", b"m", &signature));
    assert_eq!(times, [false, true, true, false]);
    assert!(!key.verify(100, b"", b"n", &signature) && !key.verify(100, b"c", b"m", &signature));
    let all = &live.certificate[4 + PK_LEN + 17..];
    let v = statement(list, &key.signers, &key.pk, &key.terms);
    let bad = |vouches: &[u8]| false_vouch(&VOUCH, list, &key.signers, &v, vouches);
    assert_eq!((bad(all), bad(&all[1..]), bad(&[all, &[0]].concat())), (None, Some(0), Some(0)));
    let changed = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut certificate = live.certificate.clone();
        change(&mut certificate);
        check(list, &certificate).err()
    };
    let (pk, dates, vouches) = (4, 4 + PK_LEN, 4 + PK_LEN + 17);
    assert_eq!(changed(&|c| c[0] = 2), Some(Abort::Malformed));
    assert_eq!(changed(&|c| c[1] = 4), Some(Abort::SignerSet));
    assert_eq!(changed(&|c| c[1] = 1), Some(Abort::Vouch));
    assert_eq!(changed(&|c| c[pk + 40] ^= 1), Some(Abort::Vouch));
    assert_eq!(changed(&|c| c[dates] ^= 1), Some(Abort::Vouch));
    assert_eq!(changed(&|c| c[dates + 10] = 1), Some(Abort::Terms));
    assert_eq!(changed(&|c| c[dates + 16] = 1), Some(Abort::Malformed));
    for j in 0..3 {
        assert_eq!(changed(&|c| c[vouches + 3309 * j + 60] ^= 1), Some(Abort::Vouch));
    }
    // One party's vouch does not stand for another, and no prefix passes.
    assert_eq!(changed(&|c| c.copy_within(vouches..vouches + 3309, vouches + 3309)), Some(Abort::Vouch));
    for len in [0, 1, 3, dates, vouches, live.certificate.len() - 1] {
        assert_eq!(changed(&|c| c.truncate(len)), Some(Abort::Malformed));
    }
    // The same keys under another end date form another list.
    let mut other = world.list.clone();
    other[3] ^= 1;
    assert_eq!(check(&List::decode(&other).unwrap(), &live.certificate).err(), Some(Abort::Vouch));
}

#[test]
fn a_key_that_stands_twice_is_refused() {
    let world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("twice"));
    let pk = vec![7; PK_LEN];
    // Parties 1 and 2 of the list vouch. With a key at both places, one holder gives both vouches.
    for (holders, refusal) in [([0, 1, 2], None), ([0, 0, 2], Some(Abort::Malformed))] {
        let keys = holders.map(|i| world.identities[i].public_key().to_vec());
        let bytes = List::encode(Set::MlDsa65, 2, 1000, &keys);
        let list = List::decode(&bytes).unwrap();
        let v = statement(&list, &[1, 2], &pk, &terms());
        let secret = |i| ext::keygen(Set::MlDsa65, &world.seeds.get("identity", i, 0)).unwrap().1;
        let vouch = |j| ext::sign(Set::MlDsa65, &secret(holders[j]), &VOUCH, &v, &[0; 32]).unwrap();
        let vouches = [vouch(0), vouch(1)].concat();
        assert_eq!(false_vouch(&VOUCH, &list, &[1, 2], &v, &vouches), None);
        let certificate = [head(&[1, 2], &pk, &terms()), vouches].concat();
        assert_eq!(check(&list, &certificate).err(), refusal);
        assert_eq!(Group::new(&bytes, &DOMAIN).err(), refusal);
        let domain = fixed("domain", 0);
        let (loose, strict) =
            (Group::of(&bytes, &domain).unwrap(), Group::new(&world.list, &domain).unwrap());
        assert_eq!((loose.list().hash, loose.basis().rho), (list.hash, strict.basis().rho));
        assert_eq!(loose.row().budget, world.group.row().budget);
        assert_eq!(Group::of(&bytes[1..], &DOMAIN).err(), Some(Abort::Malformed));
    }
}

#[test]
fn malformed_lists_and_terms_are_refused() {
    let world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("list"));
    let changed = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut list = world.list.clone();
        change(&mut list);
        List::decode(&list).map(|list| list.distinct())
    };
    assert_eq!(changed(&|_| ()), Ok(true));
    assert_eq!(changed(&|l| l.copy_within(11..11 + 1952, 11 + 2 * 1952)), Ok(false));
    for (at, value) in [(0, 44), (0, 87), (1, 1), (1, 4), (2, 2), (2, 200)] {
        assert_eq!(changed(&|l| l[at] = value), Err(Abort::Malformed));
    }
    for len in [0, 2, 10] {
        assert_eq!(changed(&|l| l.truncate(len)), Err(Abort::Malformed));
    }
    let of_lengths =
        |t, lengths: [usize; 3]| List::encode(Set::MlDsa65, t, 0, &lengths.map(|len| vec![0; len]));
    assert!(List::decode(&of_lengths(2, [1952; 3])).is_ok());
    assert!(of_lengths(2, [1952, 2 * 1952, 0]).is_empty() && of_lengths(258, [1952; 3]).is_empty());
    assert!(of_lengths(2, [1952, 1951, 1952]).is_empty() && of_lengths(2, [1952, 1952, 1953]).is_empty());
    let encoded = |n| !List::encode(Set::MlDsa65, 2, 0, &vec![vec![0; 1952]; n]).is_empty();
    assert!(encoded(255) && !encoded(256));
    let of_size = |n| List::decode(&List::encode(Set::MlDsa65, 2, 0, &vec![vec![0; 1952]; n])).is_ok();
    assert!(of_size(128) && !of_size(129));
    assert!(world.group.list().key(0).is_empty() && world.group.list().key(4).is_empty());

    let with_note = |len| Terms { note: vec![7; len], ..terms() };
    assert_eq!(Terms::decode(&with_note(255).encode(), 0), Ok((with_note(255), 272)));
    assert!(with_note(255).fit(world.group.list()) && !with_note(256).fit(world.group.list()));
    assert!(Terms::decode(&with_note(3).encode()[..19], 0).is_err() && Terms::decode(&[0; 17], 1).is_err());
    assert!(Terms::decode(&[0; 16], 0).is_err() && Terms::decode(&[0; 17], 0).is_ok());
}

#[test]
fn a_share_serves_under_its_own_list_and_matrix_alone() {
    let world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("own list"));
    let mut bytes = world.list.clone();
    bytes[3] ^= 1;
    let others = [Group::new(&bytes, &DOMAIN).unwrap(), Group::new(&world.list, &[0; 32]).unwrap()];
    let group = &world.group;
    // Step k of the second party gets another group. With k = 5 no step does.
    for (k, other) in (0..6).flat_map(|k| others.iter().map(move |other| (k, other))) {
        let pick = |step: usize| if step == k { other } else { group };
        let run = || {
            let (mut offers, sent): (Vec<_>, Vec<_>) =
                [1, 2].map(|i| Offer::new(group, i, &[i; 64], &[0; 64]).unwrap()).into_iter().unzip();
            let (opening, request) = Opening::new(group, &[1, 2], &sent, &[0; 32], &terms()).unwrap();
            let (b, op_b) = offers.pop().unwrap().open(pick(0), &request, &terms())?;
            let (a, op_a) = offers.pop().unwrap().open(group, &request, &terms())?;
            let (key, request) = opening.finish(group, &[op_a, op_b]).unwrap();
            let ((mut a, _), (mut b, _)) = (a.finish(group, &request)?, b.finish(pick(1), &request)?);
            let ((y_a, cm_a), (y_b, cm_b)) = (a.commit(group, &[1; 64])?, b.commit(pick(2), &[2; 64])?);
            let (session, request) = key.reveal(group, &[cm_a, cm_b], &[0; 32], b"", b"m").unwrap();
            let (_, op_a) = a.reveal(group, y_a, &request, b"", b"m")?;
            let (bound, op_b) = b.reveal(pick(3), y_b, &request, b"", b"m")?;
            let (_, request) = session.answer(group, &key, &[op_a, op_b]).unwrap();
            b.answer(pick(4), bound, &request)
        };
        assert_eq!(run().err(), if k < 5 { Some(Abort::List) } else { None });
    }
}

#[test]
fn a_disagreement_is_a_refusal_before_any_opening() {
    let (mut world, mut meter, mut live) = start("disagree", 2, 3);
    let first = world.commit(&mut meter, &mut live).unwrap();
    let (mut nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
    let group = &world.group;
    let (_, request) = live.key.reveal(group, &sent, &[0; 32], b"ctx", b"one").unwrap();
    assert_eq!(message_of(group, &request), Ok((b"ctx".to_vec(), b"one".to_vec())));
    assert_eq!(message_of(group, &request[..request.len() - 4]), Err(Abort::Malformed));
    let refused = live.signers[1].reveal(group, nonces.pop().unwrap(), &request, b"ctx", b"two");
    assert_eq!(refused.err(), Some(Abort::Disagreement));
    assert!(world.session(&mut meter, &mut live, first, b"ctx", b"two").unwrap().is_some());

    // Terms that the application approves are still tested against the list.
    let group = &world.group;
    let open = |asked: Terms, approved: Terms| {
        let (mut offers, sent): (Vec<_>, Vec<_>) =
            [1, 2].map(|i| Offer::new(group, i, &[i; 64], &[0; 64]).unwrap()).into_iter().unzip();
        let (_, request) = Opening::new(group, &[1, 2], &sent, &[0; 32], &terms()).unwrap();
        let request = [&asked.encode(), &request[17..]].concat();
        assert_eq!((terms_of(&request), signers_of(group, &request)), (Ok(asked), Ok(vec![1, 2])));
        assert_eq!(signers_of(group, &request[..18]), Err(Abort::Malformed));
        offers.pop().unwrap().open(group, &request, &approved).err()
    };
    let (late, crossed) = (|| Terms { not_after: 1001, ..terms() }, || Terms { not_before: 201, ..terms() });
    let to_the_end = || Terms { not_after: 1000, ..terms() };
    assert_eq!((open(terms(), terms()), open(to_the_end(), to_the_end())), (None, None));
    assert_eq!(open(terms(), late()), Some(Abort::Disagreement));
    assert_eq!(open(late(), late()), Some(Abort::Terms));
    assert_eq!(open(crossed(), crossed()), Some(Abort::Terms));
}

#[test]
fn a_coordinator_that_mixes_two_keys_blames_nobody() {
    let (mut world, mut meter, mut live) = start("mixed", 2, 2);
    let mut other = world.keygen(&mut meter, &[0, 1]).unwrap();
    let own = Fault { party: None, why: Abort::List };
    for mixed_at_answer in [true, false] {
        let (nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
        let group = &world.group;
        let (session, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
        let moves = live
            .signers
            .iter_mut()
            .zip(nonces)
            .map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap());
        let openings: Vec<_> = moves.map(|x| x.1).collect();
        if mixed_at_answer {
            assert_eq!(session.answer(group, &other.key, &openings).err(), Some(own));
        } else {
            let (asked, _) = session.answer(group, &live.key, &openings).unwrap();
            assert!(live.key.fits(group, &asked, 0) && !other.key.fits(group, &asked, 0));
            assert_eq!(other.key.combine(group, asked, &[]), Err(own));
        }
    }
}

#[test]
fn a_response_of_a_wrong_length_charges_the_key() {
    // The sessions, up to 80, after which the key has room beside one open session less.
    let sessions = |change: fn(&mut Vec<Vec<u8>>), refusal: Option<Fault>| {
        let (mut world, mut meter, mut live) = start("charged", 2, 2);
        let most = (world.group.row().budget - RETIRE_BELOW) / WORST as u32;
        let mut count = 0;
        while count < 80 && live.key.room_beside(&world.group, most) {
            let (nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
            let group = &world.group;
            let (session, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
            let revealing = live.signers.iter_mut().zip(nonces);
            let (bound, openings): (Vec<_>, Vec<_>) =
                revealing.map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap()).unzip();
            let (asked, request) = session.answer(group, &live.key, &openings).unwrap();
            let answering = live.signers.iter_mut().zip(bound);
            let mut responses = answering.map(|(s, b)| s.answer(group, b, &request).unwrap()).collect();
            change(&mut responses);
            assert_eq!(live.key.combine(group, asked, &responses).err(), refusal);
            count += 1;
        }
        count
    };
    let malformed = |party| Some(Fault { party, why: Abort::Malformed });
    let whole = sessions(|_| (), None);
    assert!(0 < whole && whole < 80);
    assert_eq!(sessions(|z| z[1].truncate(7), malformed(Some(2))), whole);
    assert_eq!(sessions(|z| z[0].push(0), malformed(Some(1))), whole);
    assert_eq!(sessions(|z| z[1].clear(), malformed(Some(2))), whole);
    // A wrong number of responses is the caller's fault. The session is not charged, and the caller counts it as open.
    assert_eq!(sessions(|z| z.truncate(1), malformed(None)), 80);
    assert_eq!(sessions(|z| z.push(Vec::new()), malformed(None)), 80);
}

#[test]
fn the_coordinator_stops_at_its_own_budget() {
    let (mut world, mut meter, mut live) = start("own budget", 2, 2);
    let (nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
    let group = &world.group;
    let request = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap().1;
    let revealing = live.signers.iter_mut().zip(nonces);
    let openings: Vec<_> =
        revealing.map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap().1).collect();
    // False responses of the right length are charged and blamed, until a challenge no longer fits.
    let responses = vec![vec![0; packed_len(L, group.row().z_bits)]; 2];
    let last = (0..=group.row().cap as u64).find_map(|i| {
        let session = live.key.reveal(group, &sent, &fixed("salt", i), b"", b"m").unwrap().0;
        let asked = session.answer(group, &live.key, &openings).unwrap().0;
        let fits = live.key.fits(group, &asked, 0);
        let fault = live.key.combine(group, asked, &responses).unwrap_err();
        assert_eq!(fault.party.is_some(), fits);
        (!fits).then_some(fault.why)
    });
    assert_eq!(last, Some(Abort::Budget));
}

#[test]
fn an_identity_signs_no_other_string_under_a_context_of_vouches() {
    let world = World::new(Set::MlDsa65, 2, 2, Seeds::Fixed("reserved"));
    let identity = &world.identities[0];
    for ctx in [&b"nilas/vouch"[..], b"nilas-87/vouch"] {
        assert_eq!(identity.sign(ctx, b"m", &[0; 32]), Err(Abort::Identity));
        for near in [&ctx[..ctx.len() - 1], &ctx[1..], &[ctx, b"0"].concat()] {
            let signature = identity.sign(near, b"m", &[0; 32]).unwrap();
            stock::assert_verifies(identity.public_key(), near, b"m", &signature);
        }
    }
    assert!(identity.sign(&[1; 255], b"m", &[0; 32]).is_ok());
    assert_eq!(identity.sign(&[1; 256], b"m", &[0; 32]), Err(Abort::Identity));
}

#[test]
fn a_coordinator_that_mixes_two_groups_blames_nobody() {
    let world = World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("two groups"));
    let mut bytes = world.list.clone();
    bytes[3] ^= 1;
    let others = [Group::new(&bytes, &DOMAIN).unwrap(), Group::new(&world.list, &[0; 32]).unwrap()];
    let group = &world.group;
    // Step k of the coordinator gets another group. With k = 5 no step does.
    for (k, other) in (0..6).flat_map(|k| others.iter().map(move |other| (k, other))) {
        let pick = |step: usize| if step == k { other } else { group };
        let apart = |test: &dyn Fn(&Group) -> bool| assert!(test(group) && !test(other));
        let run = || {
            let (offers, sent): (Vec<_>, Vec<_>) =
                [1, 2].map(|i| Offer::new(group, i, &[i; 64], &[0; 64]).unwrap()).into_iter().unzip();
            let (opening, request) = Opening::new(group, &[1, 2], &sent, &[0; 32], &terms())?;
            let (opened, openings): (Vec<_>, Vec<_>) =
                offers.into_iter().map(|o| o.open(group, &request, &terms()).unwrap()).unzip();
            apart(&|g| opening.accepts(g, 0, &openings[0]));
            let (mut key, request) = opening.finish(pick(0), &openings)?;
            let (mut signers, statements): (Vec<_>, Vec<_>) =
                opened.into_iter().map(|o| o.finish(group, &request).unwrap()).unzip();
            let vouching = statements.iter().zip(&world.identities);
            let vouches: Vec<_> = vouching.map(|(s, id)| s.vouch(group, id, &[0; 32]).unwrap()).collect();
            apart(&|g| key.accepts_vouch(g, 0, &vouches[0]));
            apart(&|g| !key.spent(g));
            apart(&|g| key.room_beside(g, 0));
            key.certificate(pick(1), &vouches)?;
            let (nonces, sent): (Vec<_>, Vec<_>) =
                signers.iter_mut().map(|s| s.commit(group, &[0; 64]).unwrap()).unzip();
            let (session, request) = key.reveal(pick(2), &sent, &[0; 32], b"", b"m")?;
            let revealing = signers.iter_mut().zip(nonces);
            let (bound, openings): (Vec<_>, Vec<_>) =
                revealing.map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap()).unzip();
            apart(&|g| session.accepts(g, &key, 0, &openings[0]));
            let (asked, request) = session.answer(pick(3), &key, &openings)?;
            apart(&|g| key.fits(g, &asked, 0));
            let answering = signers.iter_mut().zip(bound);
            let responses: Vec<_> = answering.map(|(s, b)| s.answer(group, b, &request).unwrap()).collect();
            apart(&|g| key.accepts_response(g, &asked, 0, &responses[0]));
            key.combine(pick(4), asked, &responses)
        };
        assert_eq!(run().err(), (k < 5).then_some(Fault { party: None, why: Abort::List }));
    }
}

#[test]
fn a_share_makes_a_bounded_number_of_nonces() {
    let (world, _, mut live) = start("cap", 68, 68);
    for _ in 0..world.group.row().cap {
        live.signers[0].commit(&world.group, &[0; 64]).unwrap();
    }
    assert_eq!(live.signers[0].commit(&world.group, &[0; 64]).err(), Some(Abort::Budget));
}

#[test]
fn an_honest_session_may_fail_with_nobody_to_blame() {
    let (mut world, mut meter, mut live) = start("unlucky", 9, 9);
    let mut count = 0;
    while meter.of(Phase::Online).begun == count {
        world.sign(&mut meter, &mut live, b"", b"m").unwrap();
        count += 1;
    }
    // The Commit of a repeat follows the message, so it counts as online.
    let failed = meter.of(Phase::Online).begun - count;
    let rounds = [Phase::Offline, Phase::Online].map(|phase| meter.of(phase).rounds);
    assert_eq!(rounds, [count, 2 * count + 3 * failed]);
}

#[test]
fn a_party_keeps_list_domain_seed_and_lasting_secret() {
    assert_eq!(World::new(Set::MlDsa65, 2, 3, Seeds::Fixed("kept")).lasting(), 5867 + 32 + 32 + 64);
}

#[test]
fn the_coordinator_tests_its_own_input_and_names_the_first_cheater() {
    let (mut world, mut meter, mut live) = start("own input", 2, 3);
    let (_, mut sent) = world.commit(&mut meter, &mut live).unwrap();
    let (_, offers) = world.offers(&mut meter, &[0, 1]).unwrap();
    let group = &world.group;
    let open = |signers: &[u8], offers: &[Vec<u8>], terms| {
        Opening::new(group, signers, offers, &[0; 32], &terms).err()
    };
    let own = |why| Some(Fault { party: None, why });
    assert_eq!(open(&[1, 2], &offers, terms()), None);
    for signers in [&[2, 1][..], &[1, 4], &[1], &[1, 2, 3]] {
        assert_eq!(open(signers, &offers, terms()), own(Abort::SignerSet));
    }
    assert_eq!(open(&[1, 2], &offers, Terms { not_after: 1001, ..terms() }), own(Abort::Terms));
    assert_eq!(open(&[1, 2], &offers[..1], terms()), own(Abort::Malformed));
    sent.iter_mut().for_each(|reply| reply.push(0));
    let fault = live.key.reveal(group, &sent, &[0; 32], b"", b"m").err();
    assert_eq!(fault, Some(Fault { party: Some(2), why: Abort::Malformed }));
    // A fresh key has room for a session while the reserve and the margin are left.
    let most = (group.row().budget - RETIRE_BELOW) / WORST as u32;
    assert!(live.key.room_beside(group, most) && !live.key.room_beside(group, most + 1));
}

#[test]
fn an_honest_coordinator_retires_a_key_and_blames_nobody() {
    let (mut world, mut meter, mut live) = start("retire", 68, 68);
    let stop = (0..).find_map(|_| world.sign(&mut meter, &mut live, b"", b"m").err());
    assert_eq!(stop, Some(Stop::Retired));
    assert!(live.key.spent(&world.group));
}

#[test]
fn the_coordinator_can_test_each_reply_on_arrival() {
    let (world, _, other) = start("arrival", 2, 2);
    let group = &world.group;
    // A reply passes at its own place alone, and not when it is cut short.
    let only_at = |place: usize, reply: &[u8], accepts: &dyn Fn(usize, &[u8]) -> bool| {
        assert!((0..3).all(|at| accepts(at, reply) == (at == place)) && !accepts(place, &reply[1..]));
    };
    let (offers, sent): (Vec<_>, Vec<_>) =
        [1, 2].map(|i| Offer::new(group, i, &[i; 64], &[0; 64]).unwrap()).into_iter().unzip();
    let (opening, request) = Opening::new(group, &[1, 2], &sent, &[0; 32], &terms()).unwrap();
    let (opened, openings): (Vec<_>, Vec<_>) =
        offers.into_iter().map(|o| o.open(group, &request, &terms()).unwrap()).unzip();
    only_at(1, &openings[1], &|at, reply| opening.accepts(group, at, reply));
    only_at(1, &openings[1], &|at, reply| opened[0].accepts(group, at, reply));
    let (key, request) = opening.finish(group, &openings).unwrap();
    let (mut signers, statements): (Vec<_>, Vec<_>) =
        opened.into_iter().map(|o| o.finish(group, &request).unwrap()).unzip();
    let vouch = statements[0].vouch(group, &world.identities[0], &[0; 32]).unwrap();
    only_at(0, &vouch, &|at, reply| key.accepts_vouch(group, at, reply));
    let (nonces, sent): (Vec<_>, Vec<_>) =
        signers.iter_mut().map(|s| s.commit(group, &[0; 64]).unwrap()).unzip();
    let (session, request) = key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
    let moves = signers.iter_mut().zip(nonces).map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap());
    let (mut bound, openings): (Vec<_>, Vec<_>) = moves.unzip();
    only_at(1, &openings[1], &|at, reply| session.accepts(group, &key, at, reply));
    only_at(1, &openings[1], &|at, reply| bound[0].accepts(group, &signers[0], at, reply));
    assert!(!session.accepts(group, &other.key, 1, &openings[1]));
    let (asked, request) = session.answer(group, &key, &openings).unwrap();
    let response = signers[1].answer(group, bound.pop().unwrap(), &request).unwrap();
    only_at(1, &response, &|at, reply| key.accepts_response(group, &asked, at, reply));
    assert!(!other.key.accepts_response(group, &asked, 1, &response));
}

#[test]
fn a_commitment_to_an_opening_of_another_length_is_not_opened() {
    let (mut world, mut meter, mut live) = start("lengths", 2, 2);
    for len in [47, 48, 49] {
        let (mut nonces, mut sent) = world.commit(&mut meter, &mut live).unwrap();
        let (group, odd) = (&world.group, vec![5; len]);
        sent[1][..64].copy_from_slice(&pad_bits(&NONCE, live.key.kid(), 2, &odd, group.row().w_bits).0);
        let (session, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
        let bound = live.signers[0].reveal(group, nonces.remove(0), &request, b"", b"m").unwrap().0;
        let (offer, own) = Offer::new(group, 1, &[1; 64], &[0; 64]).unwrap();
        let other = [&pad_mod_q(&SHARE, &group.list().hash, 2, &odd).0, &own[64..]].concat();
        let (opening, request) = Opening::new(group, &[1, 2], &[own, other], &[0; 32], &terms()).unwrap();
        let opened = offer.open(group, &request, &terms()).unwrap().0;
        let passes = [
            session.accepts(group, &live.key, 1, &odd),
            bound.accepts(group, &live.signers[0], 1, &odd),
            opening.accepts(group, 1, &odd),
            opened.accepts(group, 1, &odd),
        ];
        assert_eq!(passes, [len == 48; 4]);
    }
}

#[test]
fn a_bound_nonce_beside_a_signer_of_another_threshold_passes_nothing() {
    let bound = |t| {
        let (mut world, mut meter, mut live) = start("thresholds", t, 3);
        let (mut nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
        let (session, request) = live.key.reveal(&world.group, &sent, &[0; 32], b"", b"m").unwrap();
        let bound = live.signers[0].reveal(&world.group, nonces.remove(0), &request, b"", b"m").unwrap().0;
        (world.group, live.signers.remove(0), bound, session, live.key)
    };
    let (two, three) = (bound(2), bound(3));
    assert!(!two.2.accepts(&two.0, &three.1, 2, &[0; 48]) && !three.2.accepts(&three.0, &two.1, 2, &[0; 48]));
    // The same holds for a session of the coordinator beside another key.
    assert!(!two.3.accepts(&three.0, &three.4, 2, &[0; 48]));
}

/// Whether a type has Clone. The call of the type itself comes first, where its bound holds.
struct Probe<T>(std::marker::PhantomData<T>);
trait Fallback {
    fn clones(&self) -> bool {
        false
    }
}
impl<T> Fallback for Probe<T> {}
impl<T: Clone> Probe<T> {
    fn clones(&self) -> bool {
        true
    }
}

#[test]
fn no_value_that_holds_a_secret_can_be_copied() {
    macro_rules! clones {
        ($($t:ty),*) => { [$(Probe::<$t>(std::marker::PhantomData).clones()),*] };
    }
    assert_eq!(clones!(Offer, Opened, Signer, Nonce, Bound, Identity), [false; 6]);
    assert_eq!(clones!(Terms), [true]);
}

#[test]
fn a_further_reveal_waits_for_a_session_that_needs_the_room() {
    let (mut world, mut meter, mut live) = start("waits", 68, 68);
    while live.key.room_beside(&world.group, 1) {
        world.sign(&mut meter, &mut live, b"", b"m").unwrap();
    }
    for _ in 0..15 {
        world.sign(&mut meter, &mut live, b"", b"m").unwrap();
    }
    for careless in [false, true] {
        let (first, second) =
            (world.commit(&mut meter, &mut live).unwrap(), world.commit(&mut meter, &mut live).unwrap());
        let group = &world.group;
        let mut reveal = |(nonces, sent): (Vec<_>, Vec<_>)| {
            let (session, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
            let signers = live.signers.iter_mut().zip(nonces);
            let (bound, openings): (Vec<_>, Vec<_>) =
                signers.map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap()).unzip();
            (bound, session.answer(group, &live.key, &openings).unwrap())
        };
        let (mut bound, (asked, request)) = reveal(first);
        if careless {
            reveal(second);
        }
        // Near the end of the budget the session fits alone, and not beside one more.
        assert!(live.key.fits(group, &asked, 0) && !live.key.fits(group, &asked, 1));
        let refusal = live.signers[67].answer(group, bound.pop().unwrap(), &request).err();
        assert_eq!(refusal, careless.then_some(Abort::Budget));
    }
}

#[test]
fn a_bound_nonce_answers_under_its_own_share_alone() {
    let (mut world, mut meter, mut live) = start("bound", 2, 2);
    let mut other = world.keygen(&mut meter, &[0, 1]).unwrap();
    // All four signers have a session open, so that no count refuses first.
    let mut reveal = |live: &mut Live| {
        let (nonces, sent) = world.commit(&mut meter, live).unwrap();
        let (_, request) = live.key.reveal(&world.group, &sent, &[0; 32], b"", b"m").unwrap();
        let signers = live.signers.iter_mut().zip(nonces);
        let moves = signers.map(|(s, y)| s.reveal(&world.group, y, &request, b"", b"m").unwrap());
        let (bound, openings): (Vec<_>, Vec<_>) = moves.unzip();
        (bound, openings.concat())
    };
    let ((mut bound, request), (mut twin, twin_request)) = (reveal(&mut live), reveal(&mut other));
    let group = &world.group;
    let refused = Some(Abort::OwnCommitment);
    assert_eq!(live.signers[0].answer(group, bound.pop().unwrap(), &request).err(), refused);
    assert_eq!(other.signers[0].answer(group, bound.pop().unwrap(), &request).err(), refused);
    assert!(other.signers[1].answer(group, twin.pop().unwrap(), &twin_request).is_ok());
}
