//! The names of runs and groups, against a party that follows `docs/protocols` by hand.

use super::prover::Spy;
use super::*;
use crate::keygen::{confirm, generate, split};
use crate::potluck::presign;
use crate::reshare::{Terms, hand_over};
use crate::session::{Purpose, Session, agree_on_name};
use crate::{MemoryStore, PartySet, Request};
use tf_core::shake::tagged_hash;
use tf_net::memory;

#[test]
fn a_session_is_named_by_its_purpose_and_request() {
    let v3 = SecretKey::generate(Scheme { variant: Variant::V3, ..SCHEME });
    let signing = (split(&v3, 2, 3).unwrap(), Purpose::SignV3([7; 32]), [&b"sign v3"[..], &[7; 32]].concat());
    let (committee, sets) = (PartySet::new([0, 2]), [5, 0, 0, 0]);
    for (keys, purpose, name) in [(shares(2, 3), Purpose::Presign, b"presign".to_vec()), signing] {
        let sids = memory::run(2, |mut net| {
            if net.me() == 0 {
                let request = Request::new(committee, committee, 1);
                return Session::agree(&mut net, &keys[0], &request, purpose).unwrap().sids()[0];
            }
            let terms: [&[u8]; _] =
                [&name, &keys[2].group_digest(), &sets, &sets, &[1, 0, 0, 0], &[0, 0], &[0; 4]];
            tagged_hash("threshold-faest sid", &[&agree_on_name(&mut net, &terms).unwrap(), &[0; 4]]).bytes()
        });
        assert_eq!(sids[0], sids[1]);
    }
}

#[test]
fn the_second_step_of_a_resharing_is_named_after_the_first() {
    let old = shares(2, 2);
    let terms = Terms { public_key: old[0].public_key, access: 2.into(), holders: 3 };
    memory::run(3, |mut net| {
        if let Some(old) = old.get(net.me()) {
            let handover = hand_over(&mut net, &terms, Some(old)).unwrap().unwrap();
            return assert!(handover.finish(&mut Spy::new(net, 1, 1)).is_err());
        }
        let offers = net.exchange(&[0; 33]).unwrap().concat();
        let first = agree_on_name(&mut net, &[b"hand over", &terms.public_key.label(), &[3, 2, 0], &offers]);
        net.recv(0, 48).and(net.recv(1, 48)).unwrap();
        let purpose = [&b"reshare"[..], &first.unwrap()].concat();
        agree_on_name(&mut net, &[&purpose, &SCHEME.id(), &[2, 0]]).unwrap();
    });
}

#[test]
fn the_name_of_a_group_covers_its_size() {
    let share = shares(2, 3).remove(0);
    let mut larger = share.clone();
    larger.parties += 1;
    assert_ne!(share.group_digest(), larger.group_digest());
}

#[test]
fn nothing_is_sent_for_a_wrong_shape_store_or_position() {
    let (keys, both) = (shares(2, 2), PartySet::all(2));
    // The other ends are closed, so any use of the channels is another error.
    let net = |parties| memory::named(memory::mesh(parties).remove(0));
    for threshold in [1, 3] {
        assert!(is_refused(&generate(&mut Spy::new(net(2), 1, 2), SCHEME, threshold)));
    }
    assert!(is_refused(&confirm(&mut net(3), &keys[0])) && is_refused(&confirm(&mut net(2), &keys[1])));
    let (store, request) = (MemoryStore::new(&keys[1]), Request::new(both, both, 1));
    assert!(is_refused(&presign(&mut Spy::new(net(2), 1, 1), &keys[0], &store, &request)));
    assert!(Request { count: 1024, ..request }.check(&keys[0]).is_ok());
    assert!(is_refused(&Request { count: 1025, ..request }.check(&keys[0])));
}

#[test]
fn a_session_becomes_part_of_the_channels_name() {
    memory::run(2, |mut net| {
        let before = net.name();
        let name = agree_on_name(&mut net, &[]).unwrap();
        assert_eq!(net.name(), tagged_hash("tf-net session name", &[&before, &name]).bytes());
    });
}
