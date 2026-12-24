//! Votes, certificates and leaders in one epoch.

mod single;

use chain_prepared::{Announced, FromTable, elector::leader, fields::Field};
use chain_relay::Layout;
use chain_seeded::pair;
use commonware_codec::{Decode, Encode, FixedSize};
use commonware_consensus::{
    simplex::types::{Finalization, Finalize, Notarization, Notarize, Nullification, Nullify, Subject, Vote},
    types::{Round, View},
};
use commonware_cryptography::certificate::{Attestation, Scheme as _, Verifier as _};
use commonware_p2p::{Recipients, Sender as _};
use commonware_parallel::Sequential;
use commonware_runtime::{Runner, deterministic};
use commonware_utils::{Participant, non_empty, test_rng};
use single::*;
use std::collections::BTreeMap;
use varve::Plan;

fn keys(n: u16, late: &[u16]) -> Keys {
    Keys::new(&mut test_rng(), n, Plan { spare: 32, ..Plan::plain(16) }, late, 0)
}

fn notarization(schemes: &[Both], view: u64) -> Notarization<Both, Digest> {
    let votes: Vec<_> = schemes.iter().map(|s| Notarize::sign(s, proposal(view, 0)).unwrap()).collect();
    Notarization::from_notarizes(&schemes[0], non_empty![@votes.iter()], &Sequential).unwrap()
}

#[test]
fn each_kind_of_certificate_holds_the_seed_of_its_view() {
    let keys = keys(7, &[2, 6]);
    let all: Vec<_> = (0..7).map(|i| keys.both(i)).collect();
    // Views 40 and 41 read two different spare rows.
    let mut seeds = Vec::new();
    for view in [4, 5, 40, 41] {
        let finalize: Vec<_> =
            all[1..6].iter().map(|s| Finalize::sign(s, proposal(view, 1)).unwrap()).collect();
        let nullify: Vec<_> =
            all[2..].iter().map(|s| Nullify::sign::<Digest>(s, round(view)).unwrap()).collect();
        let a = notarization(&all[..5], view);
        let b = Finalization::from_finalizes(&all[0], non_empty![@finalize.iter()], &Sequential).unwrap();
        let c = Nullification::from_nullifies(&all[0], non_empty![@nullify.iter()], &Sequential).unwrap();
        let watcher = keys.watcher();
        assert!(a.verify(&mut test_rng(), &watcher, &Sequential));
        assert!(b.verify(&mut test_rng(), &watcher, &Sequential));
        assert!(c.verify::<_, Digest>(&mut test_rng(), &watcher, &Sequential));
        assert_eq!(a.certificate.side.seed, b.certificate.side.seed);
        assert_eq!(a.certificate.side.seed, c.certificate.side.seed);
        assert!(!seeds.contains(&a.certificate.side.seed.unwrap()));
        seeds.push(a.certificate.side.seed.unwrap());
    }
}

#[test]
fn a_false_field_voids_the_vote() {
    let keys = keys(7, &[6]);
    let about = proposal(4, 0);
    let subject = || Subject::Notarize { proposal: &about };
    let passes = |signer: u32, field: Field<9>| {
        let vote = Attestation::<Side> { signer: Participant::new(signer), signature: field.into() };
        keys.side(0).verify_attestation(&mut test_rng(), subject(), &vote, &Sequential)
    };
    for (signer, len) in [(1, 32), (5, 16 + 3 * 32)] {
        let field = keys.side(signer as usize).sign(subject()).unwrap().signature.get().cloned().unwrap();
        let bytes = field.keys(len).unwrap().to_vec();
        assert!(passes(signer, field.clone()));
        assert!(!passes(signer - 1, field.clone()) && !passes(7, field));
        assert!(!passes(signer, Field::new(5, &bytes).unwrap()));
        let later = keys.side(signer as usize).sign(Subject::Nullify::<Digest> { round: round(5) }).unwrap();
        assert!(!passes(signer, later.signature.get().cloned().unwrap()));
        assert!(!passes(signer, Field::new(4, &[&bytes[..], &[1]].concat()).unwrap()));
        assert!(!passes(signer, Field::new(4, &[]).unwrap()));
        for at in 0..len {
            let mut changed = bytes.clone();
            changed[at] ^= 1;
            assert!(!passes(signer, Field::new(4, &changed).unwrap()));
        }
    }
}

#[test]
fn a_certificate_passes_only_with_the_seed_that_its_fields_open() {
    let keys = keys(7, &[6]);
    let all: Vec<_> = (0..7).map(|i| keys.both(i)).collect();
    let good = notarization(&all[2..], 4);
    let check = |scheme: &Both, change: &dyn Fn(&mut chain_prepared::fields::Certificate)| {
        let mut certificate = good.clone();
        change(&mut certificate.certificate.side);
        certificate.verify(&mut test_rng(), scheme, &Sequential)
    };
    let other = notarization(&all[2..], 5).certificate.side;
    let changes: [&dyn Fn(&mut chain_prepared::fields::Certificate); 8] = [
        &|c| c.seed = Some([9; 32]),
        &|c| c.seed = None,
        &|c| *c = Default::default(),
        &|c| *c = other.clone(),
        &|c| c.tail = vec![0; 3].into(),
        &|c| c.voters[0] ^= 0b101,
        &|c| c.fields = c.fields.slice(32..),
        &|c| c.fields = [&c.fields[..], &[0]].concat().into(),
    ];
    assert!(check(&keys.watcher(), &|_| {}));
    for change in changes {
        assert!(!check(&keys.watcher(), change));
        assert!(check(&keys.stored(), change));
    }
    assert!(!check(&keys.unseeded(0), &|_| {}));
    assert!(check(&keys.unseeded(0), &|c| *c = Default::default()));
    let bare = |c: &mut chain_prepared::fields::Certificate| {
        *c = Default::default();
        c.seed = Some([9; 32]);
    };
    assert!(!check(&keys.unseeded(0), &bare));
}

#[test]
fn fields_count_in_one_epoch_and_for_distinct_voters() {
    let keys = keys(4, &[]);
    let later = Round::new(EPOCH.next(), View::new(4));
    let vote = |i: usize| keys.side(i).sign(Subject::Nullify::<Digest> { round: round(4) }).unwrap();
    let assemble = |side: &Side, who: &[usize]| {
        side.assemble(non_empty![@who.iter().map(|i| vote(*i)).collect::<Vec<_>>().into_iter()], &Sequential)
    };
    let (side, mut rng) = (keys.side(0), test_rng());
    let certificate = assemble(&side, &[0, 1, 2]).unwrap();
    for (round, passes) in [(round(4), true), (later, false)] {
        let subject = || Subject::Nullify::<Digest> { round };
        assert_eq!(side.sign(subject()).is_some(), passes);
        assert_eq!(side.verify_attestation(&mut rng, subject(), &vote(1), &Sequential), passes);
        assert_eq!(side.verify_certificate(&mut rng, subject(), &certificate, &Sequential), passes);
    }
    assert!(assemble(&side, &[0, 1]).is_err() && assemble(&side, &[0, 1, 1]).is_err());
    let stored = keys.stored();
    let subject = Subject::Nullify::<Digest> { round: round(4) };
    assert!(!stored.side().verify_attestation(&mut rng, subject, &vote(1), &Sequential));
    assert!(assemble(stored.side(), &[0, 1, 2]).is_err());
    let empty = |signer| Attestation {
        signer: Participant::new(signer),
        signature: Field::new(4, &[]).unwrap().into(),
    };
    for (scheme, signer, passes) in
        [(keys.unseeded(0), 3, true), (keys.unseeded(0), 4, false), (stored, 3, false)]
    {
        let subject = Subject::Nullify::<Digest> { round: round(4) };
        assert_eq!(scheme.side().verify_attestation(&mut rng, subject, &empty(signer), &Sequential), passes);
    }
}

/// The adversary holds every secret of the table. It opens all seeds, and makes no certificate.
#[test]
fn finality_does_not_rest_on_the_table() {
    let keys = keys(7, &[]);
    let (real, forged) = (proposal(4, 0), proposal(4, 1));
    let fields = (0..5).map(|i| keys.side(i).sign(Subject::Finalize { proposal: &forged }).unwrap());
    let side =
        keys.side(0).assemble(non_empty![@fields.collect::<Vec<_>>().into_iter()], &Sequential).unwrap();
    let votes: Vec<_> = (0..5).map(|i| Finalize::sign(&keys.both(i), real.clone()).unwrap()).collect();
    let list = Finalization::from_finalizes(&keys.both(0), non_empty![@votes.iter()], &Sequential).unwrap();
    let certificate = pair::Certificate { side, main: list.certificate.main };
    for scheme in [keys.watcher(), keys.stored()] {
        let passes = |proposal| {
            scheme.verify_certificate(
                &mut test_rng(),
                Subject::Finalize { proposal },
                &certificate,
                &Sequential,
            )
        };
        assert!(passes(&real));
        assert!(!passes(&forged));
    }
}

#[test]
fn the_largest_certificate_keeps_to_its_bound() {
    let plan = Plan { first: 2, every: 1, count: 1, ..Plan::plain(2) };
    let keys = Keys::new(&mut test_rng(), 25, plan, &[1, 2, 3, 4, 5, 6, 7, 8], 0);
    let all: Vec<_> = (0..25).map(|i| keys.both(i)).collect();
    let (worst, best) = (notarization(&all[..17], 2), notarization(&all[8..], 1));
    let side = worst.certificate.side.encode();
    assert!(side.len() <= Side::max_certificate_size(25) && side.len() + 8 >= Side::max_certificate_size(25));
    assert_eq!(best.certificate.side.encode().len(), 33 + 1 + 16 + 2 + 17 * 32);
    assert!(chain_prepared::fields::Certificate::decode_cfg(side.clone(), &25).is_ok());
    assert!(chain_prepared::fields::Certificate::decode_cfg(side, &22).is_err());
}

/// The relay rebuilds fields and signatures from votes, and announces the rest.
#[test]
fn announced_certificates_are_rebuilt_from_votes() {
    let (keys, layout) = (keys(7, &[2, 6]), Announced::of::<9>());
    for (seeded, frame_len) in [(true, 54), (false, 22)] {
        let all: Vec<_> = (0..7).map(|i| if seeded { keys.both(i) } else { keys.unseeded(i) }).collect();
        let body = notarization(&all, 4).certificate.encode();
        let arranged = layout.arrange(7, &body).unwrap();
        let frame = layout.frame(7, &arranged).unwrap();
        let shape = layout.shape(7, &frame).unwrap();
        assert_eq!((frame.len(), &shape.signers[..]), (frame_len, &[0, 1, 2, 3, 4][..]));
        let mut rebuilt = frame.clone();
        for i in shape.signers {
            let vote = Notarize::sign(&all[i as usize], proposal(4, 0)).unwrap();
            rebuilt.extend(layout.part(&vote.attestation.signature.encode()).unwrap());
        }
        assert_eq!(layout.restore(7, &rebuilt).unwrap(), &body[..]);
        assert!(layout.shape(7, &body).is_none());
        let mut mixed = notarization(&all, 4).certificate;
        mixed.side = notarization(&all[2..], 4).certificate.side;
        assert_eq!(layout.arrange(7, &mixed.encode()).is_some(), !seeded);
        for cut in (0..body.len()).step_by(97) {
            let _ = (layout.arrange(7, &body[..cut]), layout.restore(7, &arranged[..cut]));
        }
    }
}

/// A side certificate with a seed and no fields, the head of a list with all n signers, and these bytes of parts.
fn arranged(n: usize, parts: usize) -> Vec<u8> {
    let side = chain_prepared::fields::Certificate { seed: Some([7; 32]), ..Default::default() };
    let bits = (0..n.div_ceil(8)).map(|at| (0xff_u16 >> (8 * (at + 1)).saturating_sub(n)) as u8);
    let head = (n as u16).to_be_bytes().into_iter().chain(bits);
    side.encode().into_iter().chain(head).chain(vec![1; parts]).collect()
}

#[test]
fn a_body_is_restored_only_from_one_part_for_each_signer() {
    let layout = Announced::of::<9>();
    let part = layout.part_len();
    for n in [1, 7, 1024] {
        assert!(layout.restore(n, &arranged(n, n * part)).is_some());
        for parts in [(n + 1) * part, (n - 1) * part, n * part - 1, n * part + 1] {
            assert!(layout.restore(n, &arranged(n, parts)).is_none(), "{n} {parts}");
        }
    }
}

#[test]
fn the_layout_refuses_sizes_that_no_committee_has() {
    let layout = Announced::of::<9>();
    for (n, fits) in [(0, false), (1, true), (1024, true), (1025, false)] {
        let (frame, body) = (arranged(n, 0), arranged(n, n * layout.part_len()));
        assert_eq!(layout.shape(n, &frame).is_some(), fits);
        assert_eq!(layout.frame(n, &body).is_some(), fits);
        assert_eq!(layout.restore(n, &body).is_some(), fits);
    }
    assert!(layout.arrange(0, &arranged(0, 0)).is_none());
}

/// One of four validators is down and one was left out of the dealing. The table ends at view 20.
#[test]
fn leaders_follow_the_seeds_and_then_go_in_turn() {
    deterministic::Runner::default().start(|mut context| async move {
        let keys = Keys::new(&mut context, 4, Plan::plain(20), &[3], 1);
        let oracle = network_for::<Both>(&context, &keys.ids).await;
        let relay = relay();
        let mut reporters = Vec::new();
        for i in 1..4 {
            let elector = FromTable::default();
            reporters.push(validator(&context, &oracle, &relay, &keys.ids[i], keys.both(i), elector).await);
        }
        let (mut seeds, mut nullified) = (BTreeMap::new(), 0);
        for reporter in &reporters {
            assert!(reaches(&context, reporter, 30, 200).await);
            reporter.assert_no_faults();
            reporter.assert_no_invalid();
            let mut record = |view: &View, seed| assert_eq!(*seeds.entry(view.get()).or_insert(seed), seed);
            reporter.notarizations.lock().iter().for_each(|(view, c)| record(view, c.certificate.side.seed));
            reporter
                .finalizations
                .lock()
                .iter()
                .for_each(|(view, (c, _))| record(view, c.certificate.side.seed));
            reporter.nullifications.lock().iter().for_each(|(view, c)| record(view, c.certificate.side.seed));
            nullified += reporter.nullifications.lock().len();
        }
        assert!(nullified > 0);
        let mut in_turn = 0;
        for view in 1..29u64 {
            let turn = ((EPOCH.get() + view + 1) % 4) as usize;
            let expected = seeds[&view].map_or(turn, |seed| usize::from(leader(&seed, 4)));
            assert_eq!(seeds[&view].is_some(), view <= 20);
            for reporter in &reporters {
                assert_eq!(reporter.leaders.lock()[&View::new(view + 1)], keys.ids[expected]);
            }
            in_turn += usize::from(view <= 20 && expected == turn);
        }
        assert!(in_turn < 14);
    });
}

/// The fourth validator sends nullify votes alone. It is blocked if one byte of their fields is false.
#[test]
fn a_voter_with_false_fields_is_blocked() {
    for lies in [false, true] {
        deterministic::Runner::default().start(|mut context| async move {
            let keys = Keys::new(&mut context, 4, Plan::plain(40), &[], 1);
            let oracle = network_for::<Both>(&context, &keys.ids).await;
            let relay = relay();
            let mut reporters = Vec::new();
            for i in 0..3 {
                let elector = FromTable::default();
                reporters
                    .push(validator(&context, &oracle, &relay, &keys.ids[i], keys.both(i), elector).await);
            }
            let (mut votes, _) = channel(&oracle, &keys.ids[3], 0).await;
            for view in 1..20 {
                assert!(reaches(&context, &reporters[0], view - 1, 200).await);
                let vote = Nullify::sign::<Digest>(&keys.both(3), round(view + 1)).unwrap();
                let mut bytes = Vote::<Both, Digest>::Nullify(vote).encode().to_vec();
                let key = bytes.len() - 3309 - Field::<9>::SIZE + 8;
                bytes[key] ^= u8::from(lies);
                votes.send(Recipients::All, bytes, true);
            }
            let blocked = oracle.blocked().await.unwrap();
            assert_eq!(blocked.len(), if lies { 3 } else { 0 });
            assert!(blocked.iter().all(|(_, peer)| *peer == keys.ids[3]));
        });
    }
}

/// A validator whose secret does not fit the table follows the epoch and casts no vote.
#[test]
fn a_member_with_another_secret_does_not_sign() {
    let keys = keys(4, &[]);
    let (other, table) = (Keys::new(&mut test_rng(), 4, Plan::plain(1), &[], 2), &keys.prepared.table);
    let voter = varve::lab::voter(&other.identities[0], 1, &table.head, &table.capsules).unwrap();
    assert!(Nullify::sign::<Digest>(&keys.both(0), round(1)).is_some());
    assert!(Nullify::sign::<Digest>(&keys.both_with(0, voter), round(1)).is_none());
}
