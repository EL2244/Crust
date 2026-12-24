//! Descriptions, certificates, stored strings and requests for keys: each refusal beside a twin that passes.
#[allow(dead_code)]
mod common;

use glaze_keygen::run::{KeyGen, Relay};
use glaze_keygen::{Abort, Alone, store};
use harness::Meter;
use harness::seed::Seeds;

const SEEDS: Seeds = Seeds::Fixed("store");
const KEYS: usize = 2592 + 1568;
const SIGNATURE: usize = 4627;

#[test]
fn a_description_has_one_form() {
    let (own, good) = common::enrolled(&common::list(&[1, 101], &[0b11111, 0b1111100]), SEEDS);
    let start = |d: &[u8], i: usize| KeyGen::start(&own[i], i, d, 1, &[1; 64]).err();
    let keys = good.len() - 7 * KEYS;
    assert_eq!((keys, start(&good, 2)), (3 + 2 + 4 + 8 + 64, None));
    let changed = |at: usize, to: u8| {
        let mut d = good.clone();
        d[at] = to;
        (start(&d, 2), Relay::new(&d).err())
    };
    // The version, the level, rows of another class or order, sets that do not rise, lie outside or have another size,
    // and the digest of the numbers.
    let bad = [
        (0, 2),
        (1, 128),
        (3, 2),
        (3, 101),
        (4, 102),
        (4, 200),
        (9, 0b1111101),
        (10, 1),
        (13, 0b11111),
        (13, 0b11),
        (13, 0b1001_1110),
    ];
    for (at, to) in bad.into_iter().chain([(keys - 64, good[keys - 64] ^ 1), (keys - 1, good[keys - 1] ^ 1)])
    {
        assert_eq!(changed(at, to), (Some(Abort::Refused), Some(Abort::Refused)), "byte {at}");
    }
    // The digest of the numbers also refuses rows in another order, so the list's own test is played apart.
    assert!(glaze::list::List::new(&glaze::list::row(1).unwrap(), &[101, 1], &[]).is_none());
    // The other level and another set of five pass, and a set of six does not.
    assert_eq!((changed(1, 228), changed(13, 0b1110110)), ((None, None), (None, None)));
    assert_eq!(changed(13, 0b1111110), (Some(Abort::Refused), Some(Abort::Refused)));
    // Counts and lengths.
    for (at, to) in [(2, 3), (5, 3), (8, 255)] {
        assert!(changed(at, to).0.is_some());
    }
    for len in [0, 2, 9, keys, good.len() - 1, good.len() + 1] {
        let mut d = good.clone();
        d.resize(len, 0);
        assert_eq!(start(&d, 2), Some(Abort::Malformed));
    }
    // A repeated identity key or encapsulation key, an encapsulation key that fails its check, and a place that holds
    // another key than the own one.
    let last = [(5 * KEYS, 6 * KEYS, 2592), (5 * KEYS + 2592, 6 * KEYS + 2592, 1568)];
    for (from, to, len) in [(0, 6 * KEYS, 2592), (2592, 6 * KEYS + 2592, 1568)].into_iter().chain(last) {
        let mut d = good.clone();
        d.copy_within(keys + from..keys + from + len, keys + to);
        assert_eq!(start(&d, 2), Some(Abort::Refused));
    }
    let mut d = good.clone();
    d[keys + 2592..keys + 2594].fill(0xff);
    assert_eq!((start(&d, 2), Relay::new(&d).err()), (Some(Abort::Refused), Some(Abort::Refused)));
    for at in [2 * KEYS, 3 * KEYS - 1] {
        let (own_place, relay) = changed(keys + at, good[keys + at] ^ 1);
        assert_eq!((own_place, relay), (Some(Abort::Refused), None));
    }
    assert_eq!(KeyGen::start(&own[2], 3, &good, 1, &[1; 64]).err(), Some(Abort::Refused));
    assert_eq!(KeyGen::start(&own[2], 7, &good, 1, &[1; 64]).err(), Some(Abort::Refused));
    // Bytes of zero, as an erased buffer holds, bytes that copy the seed, and a seed of zero.
    for fresh in [[0; 64], own[2]] {
        assert_eq!(KeyGen::start(&own[2], 2, &good, 1, &fresh).err(), Some(Abort::Refused));
    }
    assert!(store::enrol(&[0; 64]).is_empty() && KeyGen::start(&[0; 64], 2, &good, 1, &[1; 64]).is_err());
    // The count of runs enters all draws, up to its cap.
    let first = |count| KeyGen::start(&own[2], 2, &good, count, &[1; 64]).map(|k| k.1);
    assert!(
        first(1) == first(1) && first(1) != first(1 << 20) && first((1 << 20) + 1) == Err(Abort::Refused)
    );
    assert!(first(1 << 20).is_ok());
    assert_eq!(first(0), Err(Abort::Refused));
    // A class with N = T, a list of keys that is short, and two keys that are cut at another place.
    let mut enrolled: Vec<_> = (1..9).map(|i| store::enrol(&[i; 64])).collect();
    let describe = |row, keys: &[Vec<u8>]| store::describe(&common::list(&[row], &[]), 192, keys).err();
    assert_eq!((describe(17, &enrolled), describe(1, &enrolled[..7])), (Some(Abort::Refused), None));
    assert_eq!(describe(1, &enrolled[..6]), Some(Abort::Malformed));
    let last = enrolled[0].pop().unwrap();
    enrolled[1].insert(0, last);
    assert_eq!(describe(1, &enrolled[..7]), Some(Abort::Malformed));
}

#[test]
fn a_record_needs_each_signature_at_its_place() {
    let made = common::passing(&mut Meter::new(7), &common::list(&[1], &[]), SEEDS, &Alone);
    let [record, certificate] = &made.strings;
    let verify = |r: &[u8], c: &[u8]| store::verify(&made.description, &store::kid(r), r, c).err();
    assert_eq!(verify(record, certificate), None);
    assert_eq!(store::verify(&made.description, &[0; 64], record, certificate).err(), Some(Abort::Refused));
    for j in 0..7 {
        let mut other = certificate.clone();
        other[SIGNATURE * j + 70] ^= 1;
        assert_eq!(verify(record, &other), Some(Abort::Refused));
    }
    let mut turned = certificate.clone();
    turned.rotate_left(SIGNATURE);
    assert_eq!(verify(record, &turned), Some(Abort::Refused));
    for at in [0, 64, 128, 192, 256, 288, record.len() - 3] {
        let mut other = record.clone();
        other[at] ^= 1;
        assert_eq!(verify(&other, certificate), Some(Abort::Refused));
    }
    let mut past = record.clone();
    past[288..291].fill(0xff);
    assert_eq!(verify(&past, certificate), Some(Abort::Malformed));
    assert_eq!(verify(&[record, &[0; 736][..]].concat(), certificate), Some(Abort::Malformed));
    for more in [false, true] {
        let resized = |x: &[u8]| if more { [x, &[0]].concat() } else { x[1..].to_vec() };
        assert_eq!(verify(&resized(record), certificate), Some(Abort::Malformed));
        assert_eq!(verify(record, &resized(certificate)), Some(Abort::Malformed));
    }
}

#[test]
fn a_store_serves_listed_rows_and_sets_that_hold_its_party() {
    for sets in [&[][..], &[0b11111, 0b1111100]] {
        let made = common::passing(&mut Meter::new(7), &common::list(&[1], sets), SEEDS, &Alone);
        let ask = |i: usize, row, set: &[usize]| made.stores[i].keys(&[(row, set)], &Alone).err();
        assert_eq!((ask(2, 1, &[0, 1, 2, 3, 4]), ask(2, 1, &[2, 3, 4, 5, 6])), (None, None));
        let unlisted = if sets.is_empty() { None } else { Some(Abort::Refused) };
        assert_eq!(ask(2, 1, &[0, 1, 2, 3, 5]), unlisted);
        let bad: [(u8, &[usize]); 9] = [
            (101, &[0, 1, 2, 3, 4]),
            (2, &[0, 1, 2, 3, 4]),
            (0, &[0, 1, 2, 3, 4]),
            (1, &[1, 0, 2, 3, 4]),
            (1, &[0, 1, 2, 3, 3]),
            (1, &[0, 1, 2, 3, 7]),
            (1, &[0, 1, 2, 3, 40]),
            (1, &[0, 1, 2, 3]),
            (1, &[0, 1, 2, 3, 4, 5]),
        ];
        for (row, set) in bad {
            assert_eq!(ask(2, row, set), Some(Abort::Refused), "{row} {set:?}");
        }
        assert_eq!(ask(5, 1, &[0, 1, 2, 3, 4]), Some(Abort::Refused));
        // One call for two sets gives what two calls give, and the shares of a set add up to D times the key.
        let mut both = made.stores[3].keys(&[(1, &[2, 3, 4, 5, 6]), (1, &[0, 1, 2, 3, 4])], &Alone).unwrap();
        for (key, set) in both.iter().zip([[2, 3, 4, 5, 6], [0, 1, 2, 3, 4]]) {
            let keys = made.keys(1, &set, &Alone).unwrap();
            let keys: Vec<_> = keys.iter().map(|k| &k[0]).collect();
            let own = keys.iter().find(|k| k.id == 3).unwrap();
            assert!(key.share == own.share && key.tested.rest.x == own.tested.rest.x && key.set == set);
            let sum = |j: usize| core::array::from_fn(|c| keys.iter().map(|k| k.share[j][c]).sum());
            let (public, sum) = (made.record.public(), (0..11).map(sum).collect::<Vec<_>>());
            let t =
                |r: usize| core::array::from_fn(|c| 6 * (((public.t1[r][c] as i64) << 13) + public.t0[r][c]));
            assert!((0..6).all(|r| public.image(&sum)[r] == glaze::fips::reduce(&t(r))));
            assert!(keys.iter().all(|a| keys.iter().all(|b| a.id == b.id || a.pairs[b.id] == b.pairs[a.id])));
            // The own key reads the name, the party and all pair keys.
            for k in &keys {
                let mut x = mldsa::keccak::Xof::labelled(b"glaze/key-own");
                x.absorb(made.record.kid());
                x.absorb(&(k.id as u16).to_le_bytes());
                (0..7).filter(|&j| j != k.id).for_each(|j| x.absorb(&k.pairs[j]));
                assert!(k.pairs[k.id] == x.digest32());
            }
        }
        // A key that is taken leaves an empty one, and the other keeps its place.
        assert!(both.take(0).unwrap().set == [2, 3, 4, 5, 6] && both.take(2).is_none());
        assert!(
            both[0].share.is_empty() && both[0].tested.kappa == [0; 256] && both[1].set == [0, 1, 2, 3, 4]
        );
    }
}

/// At 17 of 25 values of a share pass 3 q / 2, and a store keeps their residues.
#[test]
fn a_long_share_is_kept_modulo_q() {
    let q = glaze::params::Q;
    let share: [i64; 256] = core::array::from_fn(|c| (c as i64 / 2 - 64) * q / 16 + c as i64 % 2);
    let kept = glaze_keygen::lab::as_kept(&[share, share.map(|x| -x)]);
    for c in 0..256 {
        let centred = (share[c] + q / 2).rem_euclid(q) - q / 2;
        assert_eq!((kept[0][c], kept[1][c]), (centred, -centred), "{}", share[c]);
    }
}
