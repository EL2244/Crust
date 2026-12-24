//! The refusals of flat 3 and 8 in their order, each beside a twin that passes it, and changes that no file lists.
mod common;
use aggregate_flat_reference::class::{Category, Form};
use aggregate_flat_reference::flat::{Messages, verify};
use aggregate_flat_reference::hash::identifier;
use aggregate_flat_reference::keys::hold;
use aggregate_flat_reference::tables::{Tables, ones};
use aggregate_flat_reference::{Check, Refusal, bytes_of, derive::derive, registered, words_of};
use common::*;
use std::collections::BTreeSet;

/// One set for each form, on 64 keys.
fn forms() -> &'static [Vector] {
    &vectors()[..8]
}
fn proof<T>(verdict: Result<T, Refusal>) -> bool {
    matches!(verdict, Err(Refusal::Proof(_)))
}

#[test]
fn lists_of_keys() {
    let key = &keys("vectors", 1)[0][..];
    let held = |n: usize| hold(&vec![key; n]).err();
    let unsupported = Some(Refusal::Unsupported);
    assert_eq!([held(0), held(1), held(1024), held(1025)], [unsupported, None, None, unsupported]);
    let (short, long) = (&key[1..], &[key, &[0]].concat()[..]);
    assert_eq!(hold(&[key, short, long]).err(), Some(Refusal::KeyLength(1)));
    assert_eq!(hold(&[vec![key; 1025], vec![long]].concat()).err(), Some(Refusal::KeyLength(1025)));
    let derived = |keys: &[&[u8]]| derive(Category::One, keys).err();
    assert_eq!([derived(&[]), derived(&vec![key; 16_385])], [unsupported; 2]);
    assert_eq!(derived(&[key, long]), Some(Refusal::KeyLength(1)));
}

#[test]
fn other_tables() {
    let [t, kc] = tables().lists();
    assert!(Tables::from_lists(t.to_vec(), kc.to_vec()).is_ok());
    assert!(Tables::from_lists(t[1..].to_vec(), kc.to_vec()).is_err());
    assert!(Tables::from_lists(t.to_vec(), kc[1..].to_vec()).is_err());
    let [terms, constants] = diagrams();
    assert!(Tables::load(&constants, &terms).is_err());
    assert!(ones(&constants, 33_690).is_some() && ones(&constants, 33_689).is_none());
    // Each number of the head, and numbers spread over the nodes.
    for at in (0..170).step_by(4).chain((170..constants.len()).step_by(37)) {
        for mask in [1, 0x80] {
            let mut other = constants.clone();
            other[at] ^= mask;
            assert!(Tables::load(&terms, &other).is_err(), "{at}")
        }
    }
    assert!((0..200).all(|cut| ones(&constants[..cut], 33_690).is_none()));
    assert!((1..9).all(|more| ones(&[&constants[..], &vec![0; more]].concat(), 33_690).is_none()));
    // A file of m levels with no node, whose top is the constant 0.
    let empty = |m: usize| ones(&[&(m as u32).to_le_bytes()[..], &vec![0; 8 * m + 4]].concat(), 1);
    assert!(empty(64).is_some() && empty(65).is_none());
    assert!(ones(&[&[1][..], &[0; 23]].concat(), 1).is_none(), "a node of no level");
}

#[test]
fn lengths_and_bitmaps() {
    for v in forms() {
        let (o, refused) = (&v.object, |x: &[u8]| v.verifier.verify(&v.message, x).unwrap_err());
        assert_eq!([refused(&[]), refused(&o[..7]), refused(&o[..o.len() - 1])], [Refusal::Length; 3]);
        assert_eq!(refused(&[0; 8]), Refusal::Unsupported);
        assert_eq!(refused(&[&[0; 8], &o[8..]].concat()), Refusal::Unsupported);
        for cut in [8, 16, 800, o.len() - 8] {
            assert_eq!(refused(&o[..cut]), Refusal::Proof(Check::End), "{} {cut}", v.name)
        }
        assert_eq!(refused(&[o, &[0; 8][..]].concat()), Refusal::Proof(Check::WordLeft));
    }
}

/// On the lists of 12 keys, index 11 repeats index 0, index 7 does not sign, and index 12 is past the list.
#[test]
fn addresses_and_indices() {
    for v in &vectors()[8..12] {
        let with = |index: usize| {
            let mut x = v.object.clone();
            x[index / 8] ^= 1 << (index % 8);
            v.verifier.verify(&v.message, &x)
        };
        let digest = v.kind != KINDS[0];
        assert_eq!(with(11) == Err(Refusal::Address), digest, "{}", v.name);
        assert!(proof(with(7)) && (digest || proof(with(11))));
        assert_eq!([with(12), with(63)], [Err(Refusal::Length), Err(Refusal::Length)]);
    }
}

/// A set index with a short matrix is refused where the form has a digest, and an index that is not set is not read.
#[test]
fn a_short_matrix() {
    for v in &forms()[..6] {
        let Kind::Held(form) = v.kind else { unreachable!() };
        let with = |index: usize| {
            let mut held = hold(&slices(&v.keys)).unwrap();
            held.keys[index].matrix = None;
            verify(form, &held, tables(), Messages::One(&v.message), &v.object).err()
        };
        let digest = !matches!(form, Form::Whole1 { digest: false, .. });
        assert_eq!([with(1), with(3)], [digest.then_some(Refusal::Address), None]);
    }
}

#[test]
fn another_statement() {
    for v in forms() {
        for other in [&v.message[1..], &[], &[&v.message[..], &[0]].concat()] {
            assert!(proof(v.verifier.verify(other, &v.object)))
        }
        let Verifier::Held(form, held) = &v.verifier else { continue };
        // Index 3 does not sign: its message is not read, and its key is bound.
        let mut each = vec![&v.message[..]; 64];
        let check = |each: &[&[u8]]| verify(*form, held, tables(), Messages::Each(each), &v.object);
        assert_eq!(
            [check(&each[1..]), check(&[&each[..], &each[..1]].concat())],
            [const { Err(Refusal::Unsupported) }; 2]
        );
        each[3] = b"another";
        assert!(check(&each).is_ok());
        each[62] = b"another";
        assert!(proof(check(&each)));
        let mut keys = v.keys.clone();
        keys[3][100] ^= 1;
        assert!(proof(Verifier::Held(*form, hold(&slices(&keys)).unwrap()).verify(&v.message, &v.object)));
        for other in &KINDS[..6] {
            let Kind::Held(other) = *other else { unreachable!() };
            let verdict = verify(other, held, tables(), Messages::One(&v.message), &v.object);
            assert_eq!(verdict.is_ok(), other == *form)
        }
    }
}

#[test]
fn headers() {
    let v = &vectors()[11];
    let Verifier::Registered(category, id, cb) = &v.verifier else { unreachable!() };
    let check = |id: &[u8], cb: &[u8], message: &[u8]| {
        registered::verify(*category, (id, cb), tables(), message, &[]).unwrap_err()
    };
    let long = [1; 208];
    assert_eq!([check(id, cb, &long), check(id, cb, &long[1..])], [Refusal::Unsupported, Refusal::Length]);
    assert_eq!([check(&id[1..], cb, &long), check(id, &[], &long)], [Refusal::Header; 2]);
    assert_eq!(check(id, &[cb, &[0][..]].concat(), &long), Refusal::Header);
    for at in 0..cb.len() {
        let mut other = cb.clone();
        other[at] ^= 1;
        assert_eq!(check(id, &other, &long), Refusal::Header)
    }
    // Headers under their own identifiers, of which the shape alone decides.
    let shaped = |nk: u64, fl: u64, words: usize| {
        let cb = [vec![nk + (fl << 32)], vec![0; words - 1]].concat();
        check(&bytes_of(&identifier(&cb)), &bytes_of(&cb), &long) == Refusal::Unsupported
    };
    assert!(shaped(1, 0, 13) && shaped(16_384, 0, 13) && shaped(64, 1, 19) && shaped(65, 1, 22));
    assert!(!shaped(0, 0, 13) && !shaped(16_385, 0, 13) && !shaped(1, 0, 12) && !shaped(1, 0, 14));
    assert!(!shaped(64, 1, 13) && !shaped(64, 1, 20) && !shaped(64, 2, 25) && !shaped(64, 2, 13));
    let other = registered::verify(Category::Three, (id, cb), tables(), &v.message, &v.object);
    assert_eq!(other, Err(Refusal::Header));
    assert_eq!(words_of(cb)[0], 12 + (1 << 32));
}

/// Changes one bit in each word of this stride. It returns the checks that refused.
fn sweep(v: &Vector, stride: usize) -> BTreeSet<Check> {
    let first = |i: usize| {
        let (mut x, word) = (v.object.clone(), 1 + i * stride);
        x[8 * word + i % 8] ^= 1 << (i / 8 % 8);
        match v.verifier.verify(&v.message, &x) {
            Err(Refusal::Proof(check)) => check,
            other => panic!("{}, word {word}: {other:?}", v.name),
        }
    };
    spread((v.object.len() / 8 - 1).div_ceil(stride), first).into_iter().collect()
}

/// No change passes. No row names the checks on the twist and the tree of powers, so they are met here.
#[test]
fn changes_of_one_bit() {
    for v in forms() {
        let met = sweep(v, 47);
        let Kind::Registered(_) = v.kind else { continue };
        assert!(met.contains(&Check::Leaves) && met.contains(&Check::Twist), "{met:?}");
        let failed = v.verifier.failed(&v.message[1..], &v.object).unwrap();
        assert!(failed.contains(&Check::PowerBits) && failed.contains(&Check::PowerLeaves))
    }
}

#[test]
#[ignore = "each word of eight objects"]
fn a_change_in_each_word() {
    forms().iter().for_each(|v| println!("{}: {:?}", v.name, sweep(v, 1)))
}

/// Words of all zeros, all ones or noise over a part of an object cause no panic, also when the run goes on.
#[test]
fn hostile_bytes() {
    for v in forms() {
        let failed = |i: usize| {
            let (mut x, part) = (v.object.clone(), v.object.len() / 12);
            let noise = harness::vectors::digest(&[i as u8]);
            let to = if i.is_multiple_of(2) { x.len() } else { (i % 12 + 1) * part };
            for (j, byte) in x[(i % 12 * part).max(8)..to].iter_mut().enumerate() {
                *byte = [0, 0xff, noise[j % 31]][i / 12]
            }
            assert!(proof(v.verifier.verify(&v.message, &x)));
            v.verifier.failed(&v.message, &x).unwrap()
        };
        assert!(spread(36, failed).iter().all(|f| !f.is_empty()));
        // On zeros the last table is zero, which the opening of flat 6 refuses by itself.
        let zeros = [&v.object[..8], &vec![0; 2 * v.object.len()]].concat();
        let outer = matches!(v.kind, Kind::Held(Form::Whole1 { .. }));
        assert_eq!(v.verifier.failed(&v.message, &zeros).unwrap().contains(&Check::ZeroFactor), !outer)
    }
}
