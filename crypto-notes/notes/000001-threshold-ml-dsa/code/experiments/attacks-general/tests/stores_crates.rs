//! Blind writes with loads on the stored forms of further crates.
#[path = "stores/blind.rs"]
mod blind;
mod stores;

use attacks_general::report;
use blind::{blind, play, two};
use harness::seed::fixed;
use seed_engine::keys::{Keys, Long, Origin, Terms, deal};
use seed_engine::setup;
use stores::{HostKey, Store, stopping};

fn set_up(n: usize, f: usize, slots: usize) -> Vec<Keys> {
    deal(&Terms { n, f, holders: [7; 64], long: Long::Aes, slots }, &[5; 64], &fixed("stores/set-up", 0))
        .unwrap()
}

/// The public key of the dealer of set-ups.
const DEALER: &[u8] = &[5; 32];

/// A dealt set-up with the ML-KEM keys of its holders.
fn recorded(n: usize, f: usize, slots: usize) -> (Vec<Keys>, Vec<Vec<u8>>) {
    let kems: Vec<_> = (0..n as u64).map(|j| setup::kem_key(&fixed("stores/kem", j))).collect();
    let Origin::Dealt(dealer) = Origin::of(DEALER) else { unreachable!() };
    let terms = Terms { n, f, holders: setup::holders(&kems).unwrap(), long: Long::Aes, slots };
    (deal(&terms, &dealer, &fixed("stores/set-up", 0)).unwrap(), kems)
}

fn stock_key() -> (Vec<u8>, Vec<u8>) {
    let (mut pk, mut sk) = (vec![0; 1_952], vec![0; 4_032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &fixed("stores/key", 0), &mut pk, &mut sk));
    (pk, sk)
}

#[test]
fn under_a_digest_with_no_key() {
    blind("the engine on seeds, keys", &two(&set_up(7, 2, 1), Keys::encode), |b| Keys::decode(b).is_ok());
    let keys =
        large_engine::keys::deal(&large_engine::points::Terms::new(7, 2, 2), &fixed("stores/large", 0));
    let load = |b: &[u8]| large_engine::keys::Keys::decode(b).is_ok();
    blind("the engine for large groups, keys", &two(&keys, |k| k.encode()), load);
    let p = outside_tables::profile::Profile::row(4, 1, 5, 3).unwrap();
    let pairs = outside_tables::pairs::Pairs::deal(&p, &fixed("stores/outside", 0));
    let load = |b: &[u8]| outside_tables::pairs::Pairs::decode(b).is_ok();
    blind("tables from outside, pair keys", &two(&pairs, |k| k.encode()), load);
    let p = quorum_lock::Params::new(4, 3_309).unwrap();
    let shares = quorum_lock::deal(&p, &[1; 32], &fixed("stores/lock", 0)).unwrap();
    blind("the quorum lock, a share", &two(&shares, Clone::clone), |b| {
        quorum_lock::load(&p, &[1; 32], 0, b).is_ok()
    });
}

/// The digest of these shares also reads the keys of the set-up, which the writer does not touch.
#[test]
fn under_a_digest_that_reads_other_secrets() {
    let p = frazil::profile::Profile::row(frazil::profile::Form::Three, 3, 4, 1).unwrap();
    let keys = set_up(p.n, p.f, p.slots);
    let shares = two(&frazil::lab::deal(&p, &keys, &fixed("stores/frazil", 0)).0, |s| s.encode());
    blind("Frazil, a share", &shares, |b| frazil::key::Share::decode(b).is_ok_and(|s| s.fits(&keys[0])));

    let p = frazil_large::profile::Profile::row(5, 7, 2).unwrap();
    let kems: Vec<_> = (0..7).map(|j| vec![j; 1568]).collect();
    let named = |k: &large_engine::keys::Keys| {
        let mut b = k.encode();
        let end = b.len() - 64;
        b[68..132].copy_from_slice(&large_engine::setup::holders(&kems).unwrap());
        let sum = large_engine::hash::digest("large-engine/keys", &[&b[..end]]);
        b[end..].copy_from_slice(&sum);
        large_engine::keys::Keys::decode(&b).unwrap()
    };
    let keys: Vec<_> =
        large_engine::keys::deal(&p.terms, &fixed("stores/large", 1)).iter().map(named).collect();
    let deal =
        |run| frazil_large::dealer::deal(&p, &p.terms, &keys[0].name(), &fixed("stores/large/key", run)).ok();
    let dealt = (0..).find_map(deal).unwrap();
    let take = |j: usize| {
        frazil_large::dealer::take((&p, &kems, &keys[j], &[3; 64]), &[], &dealt[j], &[j as u8; 32])
    };
    let load = |b: &[u8]| frazil_large::key::Share::decode(b).is_ok_and(|s| s.fits(&keys[0]));
    blind("Frazil for large groups, a share", &two(&[0, 1], |&j| take(j).unwrap().encode()), load);

    let ((pk, sk), owner, fresh) = (stock_key(), [9; 64], fixed("stores/split", 0));
    let p = yedoma::profile::Profile::least(1);
    let kems: Vec<_> = (0..3).map(|j| seed_engine::setup::kem_key(&fixed("stores/kem", j))).collect();
    let terms = Terms { holders: seed_engine::setup::holders(&kems).unwrap(), ..set_up(3, 1, 1)[0].terms };
    let dealer = Origin::of(&[5; 32]).encode()[1..].try_into().unwrap();
    let keys = seed_engine::keys::deal(&terms, &dealer, &fixed("stores/set-up", 0)).unwrap();
    let kept = yedoma::import::keep(&sk);
    let dealt = yedoma::import::split(&p, &terms, (&kems, &[9; 32], &keys[0].name), &kept, &fresh).unwrap();
    let take =
        |k: &Keys| yedoma::import::take(&p, (&[9; 32], &[]), (k, Some(&[5; 32]), &kems), &pk, &dealt[k.me]);
    let load = |b: &[u8]| yedoma::key::Share::decode(b).is_ok_and(|s| s.fits(&keys[0]));
    blind("Yedoma, a share", &two(&keys, |k| take(k).unwrap().encode()), load);

    let p = nunatak_cores::profile::Profile::row(nunatak_cores::profile::Form::Exact, 1, 3, 3).unwrap();
    let (keys, kems) = recorded(3, 1, 1);
    let (names, kept) = ((&kems[..], &owner, &keys[0].name), nunatak_cores::import::keep(&sk));
    let dealt = nunatak_cores::import::split(&p, &keys[0].terms, names, &kept, &fresh).unwrap();
    let take = |k: &Keys| {
        nunatak_cores::import::take(
            &p,
            (&owner, &[]),
            (k, Some(DEALER), &kems),
            &pk,
            &dealt[k.me],
            &[k.me as u8; 32],
        )
    };
    let load = |b: &[u8]| nunatak_cores::key::Share::decode(b).is_ok_and(|s| s.fits(&keys[0]));
    blind("Nunatak on cores, a share", &two(&keys, |k| take(k).unwrap().encode()), load);

    let p = serac::profile::Profile::row(3, 4, 1, 2).unwrap();
    let (keys, kems) = recorded(4, 1, 2);
    let dealt = serac::dealer::deal(&p, &keys[0].terms, &kems, (&keys[0].name, &owner), &fresh).unwrap();
    let known = serac::dealer::Known { profile: p, kems, setup: Some(DEALER.to_vec()), dealer: owner };
    let take = |k: &Keys| serac::dealer::take(&known, &[], k, &dealt[k.me], &[k.me as u8; 32]);
    let load = |b: &[u8]| serac::key::Share::decode(b).is_ok_and(|s| s.fits(&keys[0]));
    blind("Serac, a share", &two(&keys, |k| take(k).unwrap().encode()), load);
}

/// Tests of lengths and ranges alone show little, and a tag of the host shows each byte. No party of Frazil starts on
/// such tests alone.
#[test]
fn a_tag_makes_a_load_a_test() {
    let p = frazil::profile::Profile::row(frazil::profile::Form::Three, 3, 4, 1).unwrap();
    let shares =
        two(&frazil::lab::deal(&p, &set_up(p.n, p.f, p.slots), &fixed("stores/frazil", 0)).0, |s| s.encode());
    let (host, decodes) =
        (HostKey(fixed("stores/host", 0)), |b: &[u8]| frazil::key::Share::decode(b).is_ok());
    play("Frazil's share under tests of form alone", false, &shares, decodes);
    let load = |b: &[u8]| host.untagged(b).is_some_and(decodes);
    play("the same under a tag of the host", true, &shares.map(|s| host.tagged(&s)), load);
}

#[test]
fn a_host_that_stops() {
    let stored = set_up(7, 2, 1)[0].encode();
    let load = stopping(|b| Keys::decode(b).is_ok());
    let read = Store::new(&stored, load).read_blind(stored.len() - 160..stored.len() - 32).0;
    let play = "blind writes, the keys of the engine on seeds at a host that stops at a refused load";
    report(play, read.len() == 128, false, &format!("{} of 128 bytes", read.len()));
}
