//! Senders and readers.
mod common;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use varve::{Plan, ext, field};
use varve_keys::{certified, from_path, key};

#[test]
fn senders_and_readers() {
    let world = World::new(
        4,
        Plan { views: 6, spare: 0, first: 2, every: 2, count: 3, timely: true },
        Seeds::Fixed("seal"),
    );
    let (setup, (table, carries)) = (&world.setup, prepare(&world, &[4]));
    let (keys, proof, _) = keys(&mut Meter::new(4), &world, &table, carries, &mut Calm).unwrap();
    let (root, run) = (keys.root(), table.head.run);

    assert!(certified(setup, &table.root(), &root, &proof));
    assert!(!certified(setup, &root, &root, &proof) && !certified(setup, &table.root(), &run, &proof));
    assert!(!varve::certified(setup, &root, &proof));
    assert!(!certified(setup, &table.root(), &root, &proof[..proof.len() - 1 - ext::SIGNATURE]));

    assert!([3, 4, usize::MAX].iter().all(|&rank| keys.path(rank).is_empty()));
    let (leaf, path) = (key::leaf(&keys.keys[1]), keys.path(1));
    let key = from_path(setup, &root, &run, 4, &leaf, &path).unwrap().unwrap();
    // The same committee in another epoch refuses the leaf and the proof.
    let later = varve::Setup::new(&[1; 32], setup.plan, &world.listings).unwrap();
    assert!(from_path(&later, &root, &run, 4, &leaf, &path).is_none());
    assert!(!certified(&later, &table.root(), &root, &proof));
    // A view that is not keyed has no key, which the top of the tree shows under the root's own setup alone.
    for view in [0, 3, 8, 4 + (1 << 32), u64::MAX] {
        assert!(from_path(setup, &root, &run, view, &[], &[keys.top()]).unwrap().is_none());
        assert!(from_path(&later, &root, &run, view, &[], &[keys.top()]).is_none());
        assert!(from_path(setup, &root, &run, view, &leaf, &[keys.top()]).is_none());
        assert!(from_path(setup, &root, &run, view, &[], &[keys.top(); 2]).is_none());
        assert!(from_path(setup, &root, &run, view, &[], &[root]).is_none());
    }
    // A stale plan that does not key view 4, or ends before it, gives no verdict where others find a key.
    for plan in [Plan { every: 3, count: 2, ..setup.plan }, Plan { views: 3, count: 1, ..setup.plan }] {
        let stale = varve::Setup::new(&[1; 32], plan, &world.listings).unwrap();
        assert!(from_path(&stale, &root, &run, 4, &leaf, &path).is_none());
        assert!(from_path(&stale, &root, &run, 4, &[], &[keys.top()]).is_none());
    }
    for view in [2, 6] {
        assert!(from_path(setup, &root, &run, view, &leaf, &path).is_none());
    }
    assert!(from_path(setup, &root, &root, 4, &leaf, &path).is_none());
    assert!(from_path(setup, &root, &run, 4, &[], &path).is_none());
    // The top alone does not turn a keyed view into one with no key.
    assert!(from_path(setup, &root, &run, 4, &[], &[keys.top()]).is_none());
    assert!(from_path(setup, &root, &run, 4, &leaf, &path[1..]).is_none());
    for place in [0, 1567, leaf.len() - 2] {
        let mut other = leaf.clone();
        other[place] ^= 1;
        assert!(from_path(setup, &root, &run, 4, &other, &path).is_none());
    }

    let message = [7; 32];
    assert!(key.seal(setup, b"a", &message, 4, &[1; 32]).is_none());
    let sealed = key.seal(setup, b"a", &message, 3, &[1; 32]).unwrap();
    // A key that was kept from the epoch before is open already.
    assert!(key.seal(&later, b"a", &message, 3, &[1; 32]).is_none());
    let (capsule, shared) = ext::encapsulate(&key.ek, &[1; 32]).unwrap();
    let with = |setup, open| key.seal_with(setup, b"a", &message, open, &capsule, &shared);
    assert_eq!([with(setup, 3), with(setup, 4), with(&later, 3)], [Some(sealed.clone()), None, None]);
    assert!(keys.keys[1].as_ref().unwrap().seal(&later, b"a", &message, 3, &[1; 32]).is_none());

    // Each quorum releases the same secret, and no other candidate passes.
    let released = key.released(&value(&world, &table, 4, &[1, 2, 3])).unwrap();
    for voters in [[1, 2, 4], [1, 3, 4], [2, 3, 4]] {
        assert_eq!(key.released(&value(&world, &table, 4, &voters)).unwrap(), released);
    }
    assert!(key.released(&value(&world, &table, 3, &[1, 2, 3])).is_none());
    assert!(key.open(&key.released(&value(&world, &table, 2, &[1, 2, 3])).unwrap()).is_none());
    assert!(key.open(&key.offset).is_none());
    for place in [0, 100, 204] {
        for step in [1, 3328] {
            let mut other = released.clone();
            other[place] = field::add(other[place], step);
            assert!(key.open(&other).is_none());
        }
    }

    let opened = key.open(&released).unwrap();
    assert_eq!(opened.unseal(b"a", &sealed), Some(message));
    assert_eq!(opened.unseal(b"b", &sealed), None);
    assert_eq!(opened.unseal(b"a", &sealed[1..]), None);
    assert_eq!(opened.unseal(b"a", &[&sealed[..], &[0]].concat()), None);
    for place in (0..sealed.len()).step_by(17).chain([1567, 1568, 1599, 1600, 1631]) {
        let mut other = sealed.clone();
        other[place] ^= 4;
        assert_eq!(opened.unseal(b"a", &other), None);
    }

    // A message for another view is refused, and so is a false capsule under a guessed seed of rejection.
    let second = keys.keys[2].as_ref().unwrap();
    assert_eq!(opened.unseal(b"a", &second.seal(setup, b"a", &message, 0, &[1; 32]).unwrap()), None);
    let (capsule, mut guessed) = (vec![0; ext::CAPSULE], opened.dk.clone());
    let forge = |dk: &[u8]| {
        key.seal_with(setup, b"a", &message, 3, &capsule, &ext::decapsulate(dk, &capsule).unwrap()).unwrap()
    };
    assert_eq!(opened.unseal(b"a", &forge(&guessed)), Some(message));
    guessed[3136..].fill(0);
    assert_eq!(opened.unseal(b"a", &forge(&guessed)), None);
}
