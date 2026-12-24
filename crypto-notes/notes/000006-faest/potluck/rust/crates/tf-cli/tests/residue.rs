//! The guarded calls on secrets leave none in registers, on the stack or, outside the MPC, in freed memory.

#[path = "../../tf-mpc/tests/support/refusing.rs"]
mod refusing;
#[path = "../../tf-core/tests/support/remains.rs"]
#[allow(dead_code)]
mod remains;
#[path = "../../tf-core/tests/support/residue.rs"]
mod residue;

use faest::{Coins, EM_128F, EM_128S, FAEST_128F, Params, Scheme, SecretKey, Variant, hash, owf, vole};
use refusing::Refusing;
use residue::Heap::{Exempt, Searched};
use residue::{assert_cleared, both_ways};
use std::sync::Mutex;
use tf_cli::Backend;
use tf_core::shake::{Shake128, tagged_hash};
use tf_core::{BitMatrix, Gf128, prg::os_random};
use tf_mpc::{Abb, Security};
use tf_net::{Net, memory};
use tf_threshold::potluck::{self, Order};
use tf_threshold::{KeyShare, MemoryStore, NodeCode, PartySet, Request, RoundPrice, Sid, Store};
use tf_threshold::{keygen, reshare, v3};

type Secrets = Vec<Vec<u8>>;

/// The shares and the pair keys.
fn held(key: &KeyShare) -> Secrets {
    let bytes = key.to_bytes();
    let (shares, pair_keys) = bytes[70..bytes.len() - 32].split_at(48);
    assert_eq!(pair_keys.len(), 32 * key.parties().len());
    vec![shares.into(), pair_keys.into()]
}

/// These, a presignature's seed, and the MAC key and first pads that it gives, but for those that are `sent`.
fn stored(key: &KeyShare, store: &MemoryStore, sid: Sid, blocks: u32, sent: &[u8]) -> Secrets {
    let seed = store.read(sid).unwrap()[7..39].to_vec();
    let block = |index: u32| {
        let input = [&index.to_le_bytes()[..], &seed, &key.public_key().label(), &sid, &[key.me()]].concat();
        tagged_hash("tfaest seed PRF", &[&input]).bytes::<128>()
    };
    let rows = Vec::from_iter((0..blocks).flat_map(block));
    let kept = rows.chunks(16).filter(|&row| sent.chunks(16).all(|other| other != row));
    [held(key), vec![kept.flatten().copied().collect(), seed.clone()]].concat()
}

/// The key, the witness and the root.
fn signing(key: &SecretKey, root: Gf128) -> Secrets {
    let witness = owf::extend_witness(&key.public_key().scheme.params, key.secret(), &key.public_key().x);
    vec![key.secret().into(), witness.to_bytes(), root.to_bytes().into()]
}

fn single_signer() {
    for scheme in Scheme::all() {
        let key = assert_cleared(
            "generate",
            Searched,
            || SecretKey::generate(scheme),
            |key| vec![key.secret().into()],
        );
        let (k, x) = (*key.secret(), key.public_key().x);
        assert_cleared(
            "new",
            Searched,
            || SecretKey::new(scheme, k, x),
            |_| vec![x.iter().zip(k).map(|(x, k)| x ^ k).collect()],
        );
        assert_cleared("sign", Searched, || key.sign(b"m"), |_| signing(&key, Gf128::ZERO));

        let (rho, mu) = (os_random(), key.public_key().mu(b"m"));
        let id: &[u8] = if scheme.variant == Variant::V3 { &[] } else { &scheme.id() };
        let mut h3 = Shake128::new();
        h3.absorb(&[id, &k, &mu, &rho, &[3]].concat());
        let root = Gf128::from_bytes(h3.finish().bytes());
        assert_cleared("sign_with", Searched, || key.sign_with(b"m", &rho), |_| signing(&key, root));

        let iv_pre = os_random();
        let iv = hash::iv(&iv_pre, &key.public_key().label_for(&mu));
        let made = vole::commit(&scheme.params, root, &vole::derive_u_hi(&scheme.params, root, &iv), &iv);
        let (u, v) =
            (made.correlation.u.to_bytes(), BitMatrix::from_elements(&made.correlation.v).to_bytes());
        // As an argument, the root is the caller's to clear.
        let secrets = |_: &_| [signing(&key, Gf128::ZERO), vec![u, v]].concat();
        assert_cleared(
            "sign_with_coins",
            Exempt,
            || key.sign_with_coins(&mu, Coins { root, iv_pre }),
            secrets,
        );
    }
}

fn start(backend: Backend, net: Net) -> Box<dyn Abb> {
    assert_cleared("start", Exempt, || backend.start(net, Security::Malicious128), |_| vec![]).unwrap()
}

fn group(backend: &str, threshold: usize, parties: usize, node_code: NodeCode, params: &'static Params) {
    let backend: Backend = backend.parse().unwrap();
    let scheme = Scheme { params: *params, variant: Variant::Prime };
    let new_share = |key: &tf_net::Result<KeyShare>| held(key.as_ref().unwrap());
    let keys = memory::run(parties, |net| {
        let abb = &mut *start(backend, net);
        let key =
            assert_cleared("keygen", Exempt, || keygen::generate(abb, scheme, threshold), new_share).unwrap();
        assert_cleared("confirm", Searched, || keygen::confirm(abb.net(), &key), |_| vec![]).unwrap();
        key
    });
    let bytes = assert_cleared("to_bytes", Searched, || keys[0].to_bytes(), |_| held(&keys[0]));
    assert_cleared("from_bytes", Searched, || KeyShare::from_bytes(&bytes), new_share).unwrap();

    let (all, stores) = (PartySet::all(parties), Vec::from_iter(keys.iter().map(MemoryStore::new)));
    let request = Request { node_code, ..Request::new(all, all, 2) };
    let batch = memory::run(parties, |net| {
        let (key, store) = (&keys[net.me()], &stores[net.me()]);
        let abb = &mut *start(backend, net);
        let secrets =
            |_: &_| store.ready().into_iter().flat_map(|sid| stored(key, store, sid, 2, &[])).collect();
        assert_cleared("presign", Exempt, || potluck::presign(abb, key, store, &request), secrets).unwrap()
    })
    .remove(0);

    let (sid, message) = (batch[0].sid(), &b"m"[..]);
    let order = Order { sid, quorum: all, message };
    let secrets = |party: usize| stored(&keys[party], &stores[party], sid, 4, &[]);
    assert_cleared("pool", Searched, || potluck::pool(&keys[0], &stores[0], sid), |_| secrets(0)).unwrap();
    let round1 = |i: usize| {
        assert_cleared("round 1", Searched, || potluck::round1(&keys[i], &stores[i], &order), |_| secrets(i))
    };
    let shares = Vec::from_iter((0..parties).map(|party| round1(party).unwrap()));
    let tickets = batch[0].tickets(keys[0].public_key(), message, &shares).unwrap();
    for (ticket, accepted) in [(&tickets[0], true), (&tickets[1], false)] {
        let round2 = || potluck::round2(&keys[0], &stores[0], sid, message, ticket);
        let kept = |share: &tf_net::Result<potluck::Share>| {
            stored(&keys[0], &stores[0], sid, 1000, &share.as_ref().map_or(vec![], potluck::Share::to_bytes))
        };
        assert_eq!(assert_cleared("round 2", Searched, round2, kept).is_ok(), accepted);
    }
    let order = Order { sid: batch[1].sid(), ..order };
    memory::run(parties, |mut net| {
        let (key, store) = (&keys[net.me()], &stores[net.me()]);
        let sign = || potluck::sign(&mut net, all, key, store, &batch[1], &order);
        assert_cleared("both rounds", Searched, sign, |_| stored(key, store, order.sid, 2, &[])).unwrap()
    });

    let terms =
        reshare::Terms { public_key: *keys[0].public_key(), access: threshold.into(), holders: parties };
    let handovers = memory::run(parties, |mut net| {
        let old = &keys[net.me()];
        let hand_over = || reshare::hand_over(&mut net, &terms, Some(old));
        Mutex::new(assert_cleared("hand over", Searched, hand_over, |_| held(old)).unwrap())
    });
    memory::run(parties, |net| {
        let handover = handovers[net.me()].lock().unwrap().take().unwrap();
        let abb = &mut *start(backend, net);
        let new = assert_cleared("finish", Exempt, || handover.finish(abb), new_share).unwrap();
        let confirm = || reshare::confirm(abb.net(), &terms.public_key, parties, Some(&new));
        assert_cleared("confirm resharing", Searched, confirm, |_| vec![]).unwrap();
    });

    let secret = SecretKey::generate(Scheme { params: FAEST_128F, variant: Variant::V3 });
    let everything = |keys: &tf_net::Result<Vec<KeyShare>>| {
        keys.as_ref().unwrap().iter().flat_map(held).chain([secret.secret().into()]).collect()
    };
    assert_cleared("split", Searched, || keygen::split(&secret, threshold, parties), everything).unwrap();
    memory::run(parties, |net| {
        let own = (net.me() == 0).then_some(&secret);
        let import = |abb| keygen::import(abb, threshold, secret.public_key(), 0, own);
        let with_key = |key: &_| [new_share(key), vec![secret.secret().into()]].concat();
        let abb = &mut *start(backend, net);
        let key = assert_cleared("import", Exempt, || import(&mut *abb), with_key).unwrap();
        let sign = || v3::sign(abb, &key, all, RoundPrice::HIGH, message);
        assert_cleared("sign under v3", Exempt, sign, |_| held(&key)).unwrap();
    });
}

/// A party's inputs are wiped, which shows when the box makes no copies.
fn inputs() {
    let secret = SecretKey::generate(Scheme { params: EM_128F, variant: Variant::Prime });
    let (keys, all) = (keygen::split(&secret, 2, 2).unwrap(), PartySet::all(2));
    let terms = reshare::Terms { public_key: *secret.public_key(), access: 2.into(), holders: 2 };
    memory::run(2, |mut net| {
        let (key, own) = (&keys[net.me()], (net.me() == 0).then_some(&secret));
        let handover = reshare::hand_over(&mut net, &terms, Some(key)).unwrap().unwrap();
        let (seen, store) = (Mutex::default(), MemoryStore::new(key));
        let (abb, seen) = (&mut Refusing(net, &seen), || std::mem::take(&mut *seen.lock().unwrap()));
        let presign = || potluck::presign(abb, key, &store, &Request::new(all, all, 2));
        assert!(assert_cleared("inputs of presign", Searched, presign, |_| seen()).is_err());
        assert!(assert_cleared("inputs of finish", Searched, || handover.finish(abb), |_| seen()).is_err());
        let import = || keygen::import(abb, 2, secret.public_key(), 0, own);
        assert!(assert_cleared("inputs of import", Searched, import, |_| seen()).is_err());
    });

    // For two parties, the first share is the sum of the key and a coefficient.
    let coefficient = |keys: &tf_net::Result<Vec<KeyShare>>| {
        let share = held(&keys.as_ref().unwrap()[0]).remove(0);
        vec![share.iter().zip(secret.secret()).map(|(share, key)| share ^ key).collect()]
    };
    assert_cleared("split", Searched, || keygen::split(&secret, 2, 2), coefficient).unwrap();
}

#[test]
#[cfg_attr(debug_assertions, ignore = "builds with checks have other frames")]
fn residue_of_calls_on_secrets() {
    both_ways(
        &[("sign_with", 2), ("from_bytes", 0), ("from_bytes", 1), ("round 2", 2), ("round 2", 3)],
        || {
            single_signer();
            inputs();
            group("rep3", 2, 3, NodeCode::Table, &EM_128S);
            group("shamir:seeded", 3, 5, NodeCode::Sketch, &EM_128F);
            group("shamir:dealt", 2, 4, NodeCode::Sketch, &EM_128F);
        },
    );
}
