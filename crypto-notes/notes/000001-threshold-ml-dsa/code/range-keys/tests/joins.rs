//! What the coordinator takes in rounds 1 and 2.
mod common;
use common::{committee, evil, terms};
use harness::seed::Seeds;
use range_keys::coordinator::{Fault, Opened, lives};
use range_keys::keygen::JOIN;
use range_keys::shape::EK_LEN;
use range_keys::{Shape, label};

const SHAPE: Shape = Shape { nonces: 2, spare_nonces: 1, spare_keys: 1 };

#[test]
fn a_party_with_no_hello_gets_zeros() {
    let c = committee(4, Seeds::Fixed("hellos"));
    let hellos = [vec![1; 64], vec![2; 63], vec![3; 64]];
    assert_eq!(lives(&c.group, &hellos), [[1; 64], [0; 64], [3; 64], [0; 64]].concat());
    assert_eq!(lives(&c.group, &[]), [0; 256]);
}

#[test]
fn a_session_opens_only_on_a_fitting_shape_and_one_life_for_each_party() {
    let c = committee(4, Seeds::Fixed("opens"));
    let (all, joins) = (evil::lives(&c), Vec::from_iter((0..4).map(|i| evil::join(&c, SHAPE, i).1)));
    let opened = |shape, lives: &[u8]| Opened::new(&c.group, shape, &terms(), lives, &joins).err();
    assert_eq!(opened(SHAPE, &all), None);
    assert_eq!(opened(Shape { nonces: 0, ..SHAPE }, &all), Some(Fault::Request));
    assert_eq!(opened(SHAPE, &all[1..]), Some(Fault::Request));
    assert_eq!(opened(SHAPE, &[&all[..], &[0]].concat()), Some(Fault::Request));
}

/// Party 1 sends its keys under a false signature, and then a key out of range under a true one.
#[test]
fn a_join_needs_sound_keys_and_a_signature() {
    let c = committee(4, Seeds::Fixed("admits"));
    let (all, joins) = (evil::lives(&c), Vec::from_iter((0..4).map(|i| evil::join(&c, SHAPE, i).1)));
    let admitted = |join: Vec<u8>| {
        let joins = [&[join][..], &joins[1..]].concat();
        !Opened::new(&c.group, SHAPE, &terms(), &all, &joins).unwrap().1[0].is_empty()
    };
    let signed = |keys: &[u8]| {
        let digests = [[0; 64]].into_iter().chain(keys.chunks(EK_LEN).map(label::key));
        let message = label::join(&evil::sid(&c, SHAPE, &all), 1, &Vec::from_iter(digests).concat());
        [keys, &c.signers[0].sign(&JOIN, &message, &[0; 32]).unwrap()].concat()
    };
    let mut keys = joins[0][..3 * EK_LEN].to_vec();
    assert!(admitted(signed(&keys)));
    let mut forged = joins[0].clone();
    forged[3 * EK_LEN] ^= 1;
    assert!(!admitted(forged));
    keys[..2].fill(255);
    assert!(!admitted(signed(&keys)));
}
