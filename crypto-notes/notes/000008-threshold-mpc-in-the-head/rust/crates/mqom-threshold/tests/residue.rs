//! The guarded calls on secrets leave none in registers, on the stack or, in the rounds, in freed memory.

mod common;
#[path = "../../../../../000006-faest/potluck/rust/crates/tf-mpc/tests/support/refusing.rs"]
mod refusing;
#[path = "../../../../../000006-faest/potluck/rust/crates/tf-core/tests/support/remains.rs"]
mod remains;
#[path = "../../../../../000006-faest/potluck/rust/crates/tf-core/tests/support/residue.rs"]
mod residue;

use common::{Group, REP3, SHAMIR};
use mqom::{Params, SecretKey, VARIABLES, equations::Vectors, field::Field, hash, tree};
use mqom_threshold::{KeyShare, MemoryStore, Order, PartySet, RoundPrice, Share, Sid, Store};
use refusing::Refusing;
use remains::assert_wiped;
use residue::Heap::{Exempt, Searched};
use residue::{assert_cleared, both_ways, watch};
use std::sync::Mutex;
use tf_core::{BitMatrix, Gf128, prg::os_random, shake::tagged_hash};
use tf_net::{Result, memory};

type Secrets = Vec<Vec<u8>>;

fn bytes(elements: &[Gf128]) -> Vec<u8> {
    BitMatrix::from_elements(elements).to_bytes()
}

/// The shares and the pair keys.
fn held(key: &KeyShare) -> Secrets {
    let bytes = key.to_bytes();
    let (shares, pair_keys) = bytes[99..bytes.len() - 32].split_at(64);
    assert_eq!(pair_keys.len(), 32 * key.parties().len());
    vec![shares.into(), pair_keys.into()]
}

fn label(key: &KeyShare) -> [u8; 32] {
    tagged_hash("tmqom key", &[key.public_key().params.name().as_bytes(), &key.public_key().to_bytes()])
        .bytes()
}

/// The mask of parties 0 and 1 in round 1, when all signers are in the quorum.
fn mask(key: &KeyShare, &Order { sid, quorum, message }: &Order) -> Vec<u8> {
    let digest: [u8; 32] = tagged_hash("tmqom message", &[&label(key), &hash::message(message)]).bytes();
    let signers = Vec::from_iter(quorum.iter());
    let fields = [&held(key)[1][32..64], &label(key), &sid, &signers, &quorum.to_bytes(), &digest];
    tagged_hash("tmqom pair PRF", &fields).bytes::<64>().into()
}

/// The shares, the pair keys, a presignature's seed, and the MAC key and first pads that it gives, but for those that are `sent`.
fn stored(key: &KeyShare, store: &MemoryStore, sid: Sid, blocks: u32, sent: &[u8]) -> Secrets {
    let seed = store.read(sid).unwrap()[5..37].to_vec();
    let label = label(key);
    let block = |index: u32| {
        let input = [&index.to_le_bytes()[..], &seed, &label, &sid, &[key.me()]].concat();
        tagged_hash("tmqom seed PRF", &[&input]).bytes::<128>()
    };
    let rows = Vec::from_iter((0..blocks).flat_map(block));
    let kept = rows.chunks(16).filter(|&row| sent.chunks(16).all(|other| other != row));
    [held(key), vec![kept.flatten().copied().collect(), seed.clone()]].concat()
}

fn single_signer(params: &Params) {
    // Since a key and a presignature are returned by value, keeping them in place is up to the caller.
    let key = assert_cleared("generate", Exempt, || SecretKey::generate(params), |_| vec![]);
    let (x, seed) = (*key.solution(), key.public_key().seed);
    assert_cleared("new", Exempt, || SecretKey::new(params, x, seed), |_| vec![]);
    assert_cleared("sign", Exempt, || key.sign(b"m"), |_| vec![x.into()]);
    let [master, salt] = [(); 2].map(|_| Gf128::from_bytes(os_random()));
    let roots = tree::roots(params, salt, master);
    let secrets = || vec![x.into(), bytes(&roots)];
    assert_cleared("sign_with", Exempt, || key.sign_with(master, salt, b"m"), |_| secrets());
    let presignature = assert_cleared("presign", Exempt, || key.presign(&roots, salt), |_| secrets());
    let (hidden, boxed) = (bytes(&presignature.hidden), Box::new(presignature));
    assert_cleared("finish", Exempt, || boxed.finish(&hash::message(b"m")), |_| vec![x.into(), hidden])
        .unwrap();
}

fn group(group: Group, params: &Params) {
    let new_share = |key: &Result<KeyShare>| held(key.as_ref().unwrap());
    let keys = group.run(|abb| {
        let generate = || mqom_threshold::generate(abb, params, group.threshold);
        let key = assert_cleared("keygen", Exempt, generate, new_share)?;
        assert_cleared("confirm", Searched, || mqom_threshold::confirm(abb.net(), &key), |_| vec![])
            .map(|()| key)
    });
    let keys = keys.unwrap();
    let encoded = assert_cleared("to_bytes", Searched, || keys[0].to_bytes(), |_| held(&keys[0]));
    assert_cleared("from_bytes", Searched, || KeyShare::from_bytes(&encoded), new_share).unwrap();

    let (request, stores) =
        (group.request(2, RoundPrice::LOW), Vec::from_iter(keys.iter().map(MemoryStore::new)));
    let batch = group.run(|abb| {
        let (key, store) = (&keys[abb.net().me()], &stores[abb.net().me()]);
        let secrets = |batch: &Result<Vec<mqom_threshold::Presignature>>| {
            batch.as_ref().unwrap().iter().flat_map(|made| stored(key, store, made.sid(), 2, &[])).collect()
        };
        assert_cleared("presign", Exempt, || mqom_threshold::presign(abb, key, store, &request), secrets)
    });
    let batch = batch.unwrap().remove(0);

    let (sid, all, message) = (batch[0].sid(), PartySet::all(group.parties), &b"m"[..]);
    let order = Order { sid, quorum: all, message };
    let secrets = |party: usize| stored(&keys[party], &stores[party], sid, 4, &[]);
    let quorum = || mqom_threshold::default_quorum(&keys[0], &stores[0], sid);
    assert_cleared("default_quorum", Searched, quorum, |_| secrets(0)).unwrap();
    let round1 = |i: usize| {
        assert_cleared(
            "round 1",
            Searched,
            || mqom_threshold::round1(&keys[i], &stores[i], &order),
            |_| [secrets(i), vec![mask(&keys[0], &order)]].concat(),
        )
    };
    let shares = Vec::from_iter((0..group.parties).map(|party| round1(party).unwrap()));
    let tickets = batch[0].tickets(keys[0].public_key(), message, &shares).unwrap();
    for (ticket, accepted) in [(&tickets[0], true), (&tickets[1], false)] {
        let round2 = || mqom_threshold::round2(&keys[0], &stores[0], sid, message, ticket);
        let kept = |share: &Result<Share>| {
            stored(&keys[0], &stores[0], sid, 24, &share.as_ref().map_or(vec![], Share::to_bytes))
        };
        assert_eq!(assert_cleared("round 2", Searched, round2, kept).is_ok(), accepted);
    }
    let order = Order { sid: batch[1].sid(), ..order };
    memory::run(group.parties, |mut net| {
        let (key, store) = (&keys[net.me()], &stores[net.me()]);
        let sign = || mqom_threshold::sign(&mut net, key, store, &batch[1], &order);
        assert_cleared("both rounds", Searched, sign, |_| stored(key, store, order.sid, 2, &[])).unwrap()
    });

    let secret = SecretKey::generate(params);
    let everything = |keys: &Result<Vec<KeyShare>>| {
        keys.as_ref().unwrap().iter().flat_map(held).chain([secret.solution().into()]).collect()
    };
    let split = || mqom_threshold::split(&secret, group.threshold, group.parties);
    assert_cleared("split", Searched, split, everything).unwrap();
}

/// A party's inputs are wiped, which shows when the box makes no copies.
fn inputs() {
    let secret = SecretKey::generate(Params::ALL[0]);
    let keys = mqom_threshold::split(&secret, 2, 3).unwrap();
    memory::run(3, |net| {
        let (key, seen) = (&keys[net.me()], Mutex::default());
        let (abb, store) = (&mut Refusing(net, &seen), MemoryStore::new(key));
        let presign = || mqom_threshold::presign(abb, key, &store, &REP3.request(2, RoundPrice::LOW));
        assert!(assert_cleared("inputs", Searched, presign, |_| seen.lock().unwrap().clone()).is_err());
    });

    // For a threshold of two, the first share is the sum of the key and a coefficient.
    let coefficient = |keys: &Result<Vec<KeyShare>>| {
        let share = held(&keys.as_ref().unwrap()[0]).remove(0);
        vec![share.iter().zip(secret.solution()).map(|(share, key)| share ^ key).collect()]
    };
    assert_cleared("split", Searched, || mqom_threshold::split(&secret, 2, 3), coefficient).unwrap();
}

#[test]
#[cfg_attr(debug_assertions, ignore = "builds with checks have other frames")]
fn residue_of_calls_on_secrets() {
    both_ways(&[("from_bytes", 0), ("from_bytes", 1), ("round 2", 2), ("default_quorum", 3)], || {
        Params::ALL.into_iter().for_each(single_signer);
        inputs();
        group(REP3, Params::ALL[0]);
        group(SHAMIR, Params::ALL[0]);
        group(REP3.in_the_clear(), Params::ALL[1]);
    });
}

#[test]
fn dropped_values_are_wiped() {
    let key = SecretKey::generate(Params::ALL[0]);
    let share = mqom_threshold::split(&key, 2, 3).unwrap().remove(0);
    let secrets = held(&share);
    assert_wiped(share, &[&secrets[0], &secrets[1]]);
    let roots = tree::roots(Params::ALL[0], Gf128::ONE, Gf128::from_bytes(os_random()));
    let presignature = key.presign(&roots, Gf128::ONE);
    let secrets = [bytes(&presignature.hidden), bytes(&presignature.table)];
    assert_wiped(presignature, &[&secrets[0], &secrets[1]]);
    let coordinates = Vec::from_iter((0..8 * VARIABLES).map(|_| u16::from(os_random::<1>()[0])));
    let (last, mut multiple) = (&coordinates[8 * (VARIABLES - 1)..], [0; 8]);
    Field::Gf256.add_products(&mut multiple, &[16; 8], last);
    let multiple = multiple.map(u16::to_le_bytes);
    let (vectors, left) = watch(Searched, || Vectors::new(Field::Gf256, &coordinates));
    assert!(!left.find(multiple.as_flattened()).contains(&"heap"));
    assert_wiped(vectors.unwrap(), &[multiple.as_flattened()]);
    let solution = *key.solution();
    assert_wiped(key, &[&solution]);
}
