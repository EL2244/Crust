//! The stored form of a share: it reads back whole, and each slip or fault in it is refused beside a twin.
mod common;

use harness::Meter;
use harness::seed::Seeds;
use mldsa::{Q, Xof};
use nunatak::Roles;
use nunatak::keygen::{S1_LEN, S2_LEN, SEAL, Share};
use nunatak::params::PK_LEN;
use nunatak::party::Party;
use nunatak::store::STORED_LEN;

const HELD: usize = 64 + 3 * (S1_LEN + S2_LEN);
const PIECES: usize = 2 + PK_LEN + 3 * S2_LEN + SEAL;
const BODY: usize = STORED_LEN - 32;

fn shares(name: &'static str) -> Vec<Share> {
    common::imported(&mut Meter::new(3), Seeds::Fixed(name)).1.unwrap()
}

/// The string with its digest formed again, as only a reader of the whole string can.
fn closed_again(mut bytes: Vec<u8>) -> Vec<u8> {
    let digest = Xof::labelled(b"nunatak/stored-share").with(&bytes[..BODY]).digest32();
    bytes[BODY..].copy_from_slice(&digest);
    bytes
}

#[test]
fn a_share_reads_back_whole_and_its_parties_sign() {
    let made = shares("store/back");
    let mut world = common::World::import(Seeds::Fixed("store/back"));
    for (i, s) in made.iter().enumerate() {
        let bytes = s.encode().unwrap();
        assert_eq!(bytes.len(), 23_682);
        assert_eq!(bytes.capacity(), STORED_LEN, "the buffer never grew");
        let loaded = Share::decode(&bytes).unwrap();
        let b = loaded.share();
        assert!(b.party() == i && b.keys() == s.keys() && b.salts() == s.salts() && b.seal() == s.seal());
        assert!(b.s1() == s.s1() && b.s2() == s.s2() && b.pk() == s.pk() && b.t0() == s.t0());
        assert_eq!(*b.encode().unwrap(), *bytes);
        world.parties[i] = Party::from_share(b).unwrap();
    }
    let roles = Roles::new(2, 0, 1).unwrap();
    world.sign(&mut Meter::new(3), roles, b"", b"after a load", 1, 8).expect("a signature");
}

#[test]
fn the_layout_is_that_of_the_specification() {
    let s = &shares("store/layout")[1];
    let three = |v: &[u32]| v.iter().flat_map(|x| x.to_le_bytes()[..3].to_vec()).collect::<Vec<u8>>();
    let held = |j: usize| [&s.keys()[j][..], &s.salts()[j], &three(&s.s1()[j]), &three(&s.s2()[j])].concat();
    let body = [&[1, 1][..], s.pk(), &three(s.t0()), s.seal(), &held(0), &held(2), &[0; 32]].concat();
    assert_eq!(*s.encode().unwrap(), closed_again(body));
}

/// A signer that loads its two pieces in each other's place shows a corrupt dealer the piece that it lacks.
#[test]
fn pieces_keys_or_blocks_in_each_others_place_are_refused_beside_a_twin() {
    let bytes = shares("store/swap")[0].encode().unwrap().to_vec();
    assert!(Share::decode(&bytes).is_some());
    for (from, len) in [(64, HELD - 64), (64, 3 * S1_LEN), (0, 32), (32, 32), (0, HELD)] {
        let mut moved = bytes.clone();
        let (first, second) = moved[PIECES..BODY].split_at_mut(HELD);
        first[from..from + len].swap_with_slice(&mut second[from..from + len]);
        assert!(Share::decode(&moved).is_none(), "{from} {len}");
    }
}

#[test]
fn parts_of_another_share_and_each_changed_field_are_refused_beside_a_twin() {
    let (own, other) = (shares("store/own"), shares("store/other"));
    let bytes = own[0].encode().unwrap().to_vec();
    let ends = [
        0,
        1,
        2,
        2 + PK_LEN,
        PIECES - SEAL,
        PIECES,
        PIECES + 32,
        PIECES + 64,
        PIECES + HELD,
        BODY,
        STORED_LEN,
    ];
    for strange in [own[1].encode().unwrap(), other[0].encode().unwrap()] {
        for w in ends.windows(2) {
            let mut mixed = bytes.clone();
            mixed[w[0]..w[1]].copy_from_slice(&strange[w[0]..w[1]]);
            assert_eq!(Share::decode(&mixed).is_some(), mixed == bytes, "{w:?}");
        }
    }
    let places = ends.windows(2).flat_map(|w| [w[0], w[1] - 1]).chain(BODY..STORED_LEN);
    for at in places.chain((0..BODY).step_by(97)) {
        let mut flipped = bytes.clone();
        flipped[at] ^= 1;
        assert!(Share::decode(&flipped).is_none(), "byte {at}");
    }
    for len in [0, 1, BODY, STORED_LEN - 1] {
        assert!(Share::decode(&bytes[..len]).is_none());
    }
    assert!(Share::decode(&[&bytes[..], &[0]].concat()).is_none());
}

#[test]
fn a_version_number_or_value_out_of_range_is_refused_under_a_true_digest_beside_twins() {
    let bytes = shares("store/range")[2].encode().unwrap().to_vec();
    for (at, value, taken) in [(0, 1, true), (0, 0, false), (0, 2, false), (1, 0, true), (1, 3, false)] {
        let mut changed = bytes.clone();
        changed[at] = value;
        assert_eq!(Share::decode(&closed_again(changed)).is_some(), taken, "{at} {value}");
    }
    let s2 = PIECES + 64 + 3 * S1_LEN;
    for at in [2 + PK_LEN, PIECES - SEAL - 3, PIECES + 64, s2 - 3, s2, PIECES + HELD + 64, BODY - 3] {
        for (value, taken) in [(Q - 1, true), (Q, false), ((1 << 24) - 1, false)] {
            let mut changed = bytes.clone();
            changed[at..at + 3].copy_from_slice(&value.to_le_bytes()[..3]);
            assert_eq!(Share::decode(&closed_again(changed)).is_some(), taken, "{at} {value}");
        }
    }
}
