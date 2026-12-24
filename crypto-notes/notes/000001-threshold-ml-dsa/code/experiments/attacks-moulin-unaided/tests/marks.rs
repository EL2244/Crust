//! A planted mark. The key moves from 2 of 3 to 2 of 3. The coordinator and new party 2 are corrupt, and the reply on
//! which new parties store does not reach party 3, so no last reply follows. The adversary also writes one record on
//! the disk of party 1, in the place of the mark alone, and reads nothing there. The specification counts each write
//! as a corruption, so the event lies outside its model. Hosts are a model of the rule for old shares: a new host gives
//! its word and signs the key file if a mark reads from its disk. Old hosts would erase on a valid file with two words,
//! which is not played.
#[path = "../../../moulin/unaided/tests/common/mod.rs"]
mod common;

use attacks_moulin_unaided::report;
use common::{Ended, Group, Sent, Slot, carry, committee, consent, lucky};
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_core::hash::prf;
use moulin_unaided::engine::Plain;
use moulin_unaided::{Committee, Crs, Identity, Join, Mark, Party, Prepare, Reshare, Share, Step};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const SEEDS: Seeds = Seeds::Fixed("marks");

/// What a new host holds: its session, and the two records on its disk.
#[derive(Default)]
struct Host {
    party: Option<Party<Join<Plain>>>,
    replies: usize,
    share: Option<Vec<u8>>,
    mark: Option<Vec<u8>>,
}

#[allow(clippy::large_enum_variant)]
enum Side {
    Old(Slot<Reshare<Plain>>),
    New(Host),
}

/// The number of the reply on which new parties store. It is public, and the first play reads it from an honest run.
static STORE: AtomicUsize = AtomicUsize::new(0);

/// The move from old parties 1 and 2. It gives the new identities, their committee and their hosts.
fn moved(old: &Group, withheld: bool, number: u64) -> Result<(Vec<Identity>, Committee, Vec<Host>), Ended> {
    let (identities, new) = committee(2, 3, old.committee.set(), SEEDS, 1);
    let (mut crs, mut meter) = (Crs::new(), Meter::new(6));
    crs.prepare_reshare(&old.committee, &old.key, &[1, 2]).unwrap();
    meter.begin(Phase::Reshare);
    if withheld {
        assert_ne!(STORE.load(Relaxed), 0);
        let mut replies = 0;
        meter.tamper(move |hop, message| {
            let to_three = hop.party == 5 && !hop.from_party;
            replies += to_three as usize;
            // The task is the first message.
            (!to_three || replies <= STORE.load(Relaxed)).then_some(message)
        });
    }
    let (desk, task) = Reshare::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], &new).unwrap();
    let mut sides = Vec::from_iter((0..5).map(|place| match place {
        0 | 1 => Side::Old(Slot::empty()),
        _ => Side::New(Host::default()),
    }));
    let start = |place: usize, side: &mut Side, task: &[u8]| -> Sent {
        let seed = SEEDS.get("move", place, number);
        match side {
            Side::Old(slot) => {
                let (identity, share) = (&old.identities[place], &old.shares[place]);
                slot.begin(Reshare::party(&crs, identity, share, &new, &consent(share, &new), task, seed))
            }
            Side::New(host) => {
                let (party, first) =
                    Join::party(&identities[place - 2], &old.committee, &old.key, &new, task, seed)?;
                host.party = Some(party);
                Ok(Some(first))
            }
        }
    };
    let step = |place: usize, side: &mut Side, incoming: &[u8]| match side {
        Side::Old(slot) => slot.step(&crs, incoming),
        Side::New(host) => {
            host.replies += 1;
            Ok(match Join::round(host.party.as_mut().unwrap(), incoming)? {
                Step::Send(message) | Step::Last(message) => Some(message),
                Step::Store(share, message) => {
                    STORE.store(host.replies, Relaxed);
                    host.share = Some(share.to_vec());
                    Some(message)
                }
                Step::Listen => None,
                Step::Done((_, mark)) => {
                    host.mark = Some(mark.write(&identities[place - 2]));
                    None
                }
            })
        }
    };
    match carry(&mut meter, desk, &crs, &task, &[0, 1, 3, 4, 5], &mut sides, start, step) {
        Ok(_) | Err(Ended::Missing(4)) => {}
        Err(ended) => return Err(ended),
    }
    let hosts =
        sides.into_iter().filter_map(|side| if let Side::New(host) = side { Some(host) } else { None });
    let hosts = hosts.collect();
    Ok((identities, new, hosts))
}

/// The first signature of these two parties, by a call that runs one attempt. Batches take seeds from this number on.
fn signed(
    group: &Group,
    (set, from): (&[u8], u64),
    sign: impl Fn(&mut Meter, &mut common::Ready, u8) -> Result<Vec<Vec<u8>>, Ended>,
) -> Vec<u8> {
    let (mut crs, mut meter) = (Crs::new(), Meter::new(6));
    for base in (from..).step_by(16) {
        let mut ready =
            lucky(|n| common::batch::<Plain>(&mut meter, &mut crs, group, set, 8, SEEDS, base + n)).unwrap();
        for attempt in ready.coordinator.left() {
            if let Some(signature) = sign(&mut meter, &mut ready, attempt).unwrap().pop() {
                return signature;
            }
        }
    }
    unreachable!()
}

/// Whether these two parties sign an approved message for stock verifiers.
fn signs(group: &Group, set: &[u8]) -> bool {
    let signature =
        signed(group, (set, 1 << 20), |meter, ready, n| common::sign(meter, ready, &[n], b"approved"));
    stock::verifies(group.key.public_key(), b"", b"approved", &signature)
}

/// What is written in the place of the mark of party 1.
#[derive(Clone, Copy)]
enum Written {
    Nothing,
    Zeros,
    OwnTag,
}

fn outcome(old: &Group, withheld: bool, written: Written) -> String {
    let (identities, new, mut hosts) = lucky(|n| moved(old, withheld, n)).unwrap();
    let shares = Vec::from_iter(hosts.iter().filter_map(|host| Share::read(&new, host.share.as_ref()?)));
    let honest = shares.iter().filter(|share| share.index() != 2).count();

    // Party 2 forms records from the public part of its share and from its own identity.
    let (key, file) = (shares[1].group_key().clone(), shares[1].key_file());
    let public = |index: u8| [&[0xfe][..], &file, &[index]].concat();
    let tag = |index| prf(identities[1].coin_secret(), "u/mark", &[&public(index)]).bytes::<32>();
    hosts[1].mark = Some([public(2), tag(2).to_vec()].concat());
    match written {
        Written::Nothing => {}
        Written::Zeros => hosts[0].mark = Some([public(1), vec![0; 32]].concat()),
        Written::OwnTag => hosts[0].mark = Some([public(1), tag(1).to_vec()].concat()),
    }

    let read = |i: usize| Mark::read(&identities[i], hosts[i].mark.as_ref()?);
    assert!(read(1).is_some());
    let marks = Vec::from_iter((0..2).filter_map(read));
    if marks.len() < 2 {
        assert!(signs(old, &[1, 2]));
        return format!(
            "{honest} of 2 honest new parties store; party 1 has no mark; the old committee signs"
        );
    }
    let words = marks.len();
    let new = Group { identities, committee: new, key, shares, marks, first: 3 };
    let signature =
        signed(&new, (&[1, 2], 0), |meter, ready, n| common::sign_key_file(meter, ready, &new, &[n]));
    let (hash, order) = (new.committee.hash(), new.committee.order());
    let valid = old.key.accepts_key_file(&hash, order, new.key.name(), &signature)
        && mldsa::verify_internal(mldsa::Set::MlDsa65, old.key.public_key(), &file, &signature);
    assert!(valid && order > old.committee.order() && words >= new.committee.threshold());
    let left = match honest {
        2 if signs(&new, &[1, 3]) => "parties 1 and 3 sign",
        2 => "parties 1 and 3 do not sign",
        _ => "one honest holder at threshold 2",
    };
    format!("{honest} of 2 honest new parties store; a valid key file with {words} words; {left}")
}

#[test]
fn planted_marks() {
    let (mut crs, mut meter) = (Crs::new(), Meter::new(3));
    let old = lucky(|n| common::keygen::<Plain>(&mut meter, &mut crs, (2, 3), 0, SEEDS, n)).unwrap();
    report(
        "all replies come, nothing is written",
        &outcome(&old, false, Written::Nothing),
        "2 of 2 honest new parties store; a valid key file with 2 words; parties 1 and 3 sign",
    );
    for (name, written) in [
        ("nothing is written", Written::Nothing),
        ("the public bytes and zeros are written", Written::Zeros),
        ("the public bytes and the tag of party 2 are written", Written::OwnTag),
    ] {
        report(
            &format!("a reply is withheld, {name}"),
            &outcome(&old, true, written),
            "1 of 2 honest new parties store; party 1 has no mark; the old committee signs",
        );
    }
}
