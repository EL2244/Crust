//! Keys from a dealer, and the stored form of a share.
mod common;

use common::World;
use common::clear::check;
use common::hand;
use common::keys::{Record, dealt, known, set_up};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::firm::claims;
use seed_engine::keys::{self, Keys, Long, Origin, Terms};
use seed_engine::setup::{self, Setup};
use serac::dealer::{self, Known};
use serac::key::{GROUP_BYTES, Share};
use serac::keygen::Keygen;
use serac::order::Task;
use serac::profile::Profile;
use serac::{Abort, Approval, Party};

const SEEDS: Seeds = Seeds::Fixed("keys");

fn row(t: usize, n: usize) -> Profile {
    Profile::row(t, n, 1, 2).unwrap()
}

#[test]
fn a_dealt_key_has_all_forms() {
    for (t, n, f) in [(2, 3, 1), (3, 4, 1), (3, 5, 2), (5, 5, 2), (5, 9, 4), (9, 13, 4)] {
        let p = Profile::row(t, n, f, 2).unwrap();
        check(&dealt(&p, &set_up(&p, Long::Aes, SEEDS), SEEDS));
    }
    let bent = Profile { scale: 320, ..row(2, 3) };
    // The dealer deals only under a row, on the sizes and holders that were reported.
    let kems = Record::dealt(3).kems;
    let on = |p: &Profile, t: Terms| dealer::deal(p, &t, &kems, (&[1; 64], &[9; 64]), &[2; 64]).err();
    let (p, t) = (row(2, 3), set_up(&row(2, 3), Long::Aes, SEEDS)[0].terms);
    assert_eq!([on(&p, t), on(&bent, t)], [None, Some(Abort::Order)]);
    let others =
        [Terms { n: 4, ..t }, Terms { f: 2, ..t }, Terms { slots: 2, ..t }, Terms { holders: [8; 64], ..t }];
    assert_eq!(others.map(|t| on(&p, t)), [Some(Abort::Order); 4]);
    assert_eq!(dealer::deal(&p, &t, &kems, (&[1; 64], &[9; 64]), &[0; 64]).err(), Some(Abort::Malformed));
    // A list in another order, and the same bytes in four parts or cut at other places.
    let (turned, flat) = ([&kems[1], &kems[0], &kems[2]].map(Vec::clone), kems.concat());
    let cut = |sizes: &[usize]| -> Vec<Vec<u8>> {
        sizes.iter().scan(0, |at, n| Some(flat[std::mem::replace(at, *at + n)..][..*n].to_vec())).collect()
    };
    for list in [turned.to_vec(), cut(&[1568, 1568, 1568, 0]), cut(&[1567, 1569, 1568]), kems[..2].to_vec()] {
        assert_eq!(dealer::deal(&p, &t, &list, (&[1; 64], &[9; 64]), &[2; 64]).err(), Some(Abort::Order));
    }
}

#[test]
fn a_holder_takes_only_what_its_caller_names_and_forms_the_name_itself() {
    let p = row(3, 4);
    let keys = set_up(&p, Long::Aes, SEEDS);
    let strings =
        dealer::deal(&p, &keys[0].terms, &known(&p).kems, (&keys[0].name, &[9; 64]), &[1; 64]).unwrap();
    let take = |k: Known, stored: &[[u8; 64]], b: &[u8]| {
        dealer::take(&k, stored, &keys[0], b, &[2; 32]).map(|s| s.group().kid)
    };
    let kid = take(known(&p), &[], &strings[0]).unwrap();
    let last = dealer::take(&known(&p), &[[0; 64]], &keys[3], &strings[3], &[2; 32]).unwrap();
    assert!(last.group().kid == kid && dealer::kid(&[9; 64], &strings[1][..GROUP_BYTES]) == kid);
    for other in [
        Known { profile: Profile::row(3, 4, 1, 3).unwrap(), ..known(&p) },
        Known { setup: None, ..known(&p) },
        Known { setup: Some(vec![6; 32]), ..known(&p) },
        Known { kems: Record::run(4, SEEDS).kems, ..known(&p) },
    ] {
        // These tests come before the list of stored names.
        assert_eq!(take(other, &[kid], &strings[0]), Err(Abort::Order));
    }
    assert_eq!(take(known(&p), &[], &strings[1]), Err(Abort::Order));
    // A second deal under a stored name is refused, and another dealer cannot reach this name with the same bytes.
    assert_eq!(take(known(&p), &[[0; 64], kid], &strings[0]), Err(Abort::Used));
    assert!(take(Known { dealer: [8; 64], ..known(&p) }, &[kid], &strings[0]).unwrap() != kid);
    for at in [10, 70, 140, 200, 232] {
        let mut bent = strings[0].to_vec();
        bent[at] ^= 1;
        assert_eq!(take(known(&p), &[kid], &bent), Err(Abort::Malformed));
        let body = bent.len() - 64;
        bent.truncate(body);
        seed_engine::hash::end("serac/string", &mut bent);
        let end = take(known(&p), &[kid], &bent);
        assert!(if at < 133 { end == Err(Abort::Order) } else { end.unwrap() != kid });
    }
    for len in [0, GROUP_BYTES, GROUP_BYTES + 1, strings[0].len() - 1] {
        assert_eq!(take(known(&p), &[], &strings[0][..len]), Err(Abort::Malformed));
    }
    let own = |fresh| dealer::take(&known(&p), &[], &keys[0], &strings[0], &[fresh; 32]).unwrap().encode();
    let (a, b) = (own(2), own(3));
    assert!(
        a[GROUP_BYTES + 1..][..32] != b[GROUP_BYTES + 1..][..32]
            && a[GROUP_BYTES + 33..a.len() - 64] == b[GROUP_BYTES + 33..a.len() - 64]
    );
}

#[test]
fn a_share_admits_the_keys_of_its_set_up_alone() {
    let p = row(3, 4);
    let keys = || set_up(&p, Long::Aes, SEEDS).remove(1);
    let record = Record::dealt(4);
    let strings = dealer::deal(&p, &keys().terms, &record.kems, (&keys().name, &[9; 64]), &[1; 64]).unwrap();
    let take = |k: &Keys| dealer::take(&known(&p), &[], k, &strings[1], &[2; 32]);
    // The same name, number and terms over another seed.
    let forged = || {
        let mut b = keys().encode();
        b[228] ^= 1;
        Keys::forged(&b)
    };
    let s = take(&keys()).unwrap();
    assert!(s.fits(&keys()) && !s.fits(&forged()) && s.report(&forged()).is_none());
    let (report, g) = (s.report(&keys()).unwrap(), s.group());
    assert!((report.kid, report.tr, report.setup) == (g.kid, *g.tr(), keys().name));
    assert!(report.holders == record.holders() && report.keys == Origin::of(&[5; 32]));
    assert!(report.profile == p.encode());
    assert_eq!(report.shares, Origin::Dealt([9; 64]));
    let stored = s.encode();
    // A torn group, own key, vector or origin.
    for at in [140, GROUP_BYTES + 1, GROUP_BYTES + 33, stored.len() - 130, stored.len() - 65] {
        let mut torn = stored.to_vec();
        torn[at] ^= 1;
        assert!(!Share::decode(&torn).is_ok_and(|s| s.fits(&keys())));
    }
    assert!(Party::new(Share::decode(&stored).unwrap(), forged()).is_err());
    assert!(Party::new(Share::decode(&stored).unwrap(), keys()).is_ok());
    let named = |t: Terms, me: usize| {
        let mut k = keys::deal(&t, &record.digest(), &[5; 64]).unwrap().remove(me);
        k.name = keys().name;
        take(&k).is_ok()
    };
    let t = keys().terms;
    assert!(named(t, 1) && !named(t, 2) && !named(Terms { holders: [8; 64], ..t }, 1));
    assert!(!named(Terms { slots: 1, ..t }, 1) && !named(Terms { n: 5, ..t }, 1));
    assert!(take(&set_up(&p, Long::Aes, Seeds::Fixed("other")).remove(1)).is_err());
}

#[test]
fn a_share_comes_back_from_its_bytes() {
    for (t, n, ring) in [(2, 3, 5440), (3, 4, 2 * 10880)] {
        let p = row(t, n);
        let keys = set_up(&p, Long::Aes, SEEDS);
        let shares = dealt(&p, &keys, SEEDS);
        let b = shares[1].encode();
        assert!(b.len() == shares[1].stored_bytes() && Share::decode(&b).unwrap().encode() == b);
        let bent = |at: usize, bytes: &[u8]| {
            let mut c = b.to_vec();
            c[at..at + bytes.len()].copy_from_slice(bytes);
            Share::decode(&c).err()
        };
        let (bad, vectors, end) = (Some(Abort::Malformed), GROUP_BYTES + 33, b.len() - 129);
        assert_eq!(
            [bent(0, &[9]), bent(1, &[6]), bent(2, &[2]), bent(3, &[4]), bent(4, &[2])],
            [Some(Abort::Order); 5]
        );
        assert_eq!(
            [bent(3, &[3]), bent(GROUP_BYTES, &[0]), bent(GROUP_BYTES, &[n as u8])],
            [None, None, bad]
        );
        assert_eq!([bent(end, &[0]), bent(end, &[2]), bent(end, &[0; 65])], [bad, bad, None]);
        let mut residues = vec![229, vectors, vectors + 3680, vectors + 7360];
        let gamma = vectors + 8096 + ring;
        if t == 2 {
            let tags = gamma + 784;
            residues.extend([tags, tags + 8960, tags + 8960 + 24576 + 2304, end - 32]);
            assert_eq!(
                [bent(end - 1, &[0x1f & b[end - 1]]), bent(end - 1, &[0x20 | b[end - 1]])],
                [None, bad]
            );
        }
        for at in residues {
            let high = b[at + 2] & 0x80 | 0x7f;
            assert_eq!([bent(at, &[0, 0xe0, high]), bent(at, &[1, 0xe0, high])], [None, bad], "{at}");
        }
        let near = |x: u64| bent(gamma, &(x | (b[gamma + 6] as u64 & 0xfe) << 48).to_le_bytes()[..7]);
        assert_eq!([near(seed_engine::prime::P - 1), near(seed_engine::prime::P)], [None, bad]);
        assert_eq!(bent(vectors + 8096, &[0xff; 17]), None);
        for len in [0, GROUP_BYTES + 97, GROUP_BYTES + 161, b.len() - 1] {
            assert_eq!(Share::decode(&b[..len]).err(), bad);
        }
        let back = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        World::of(back, keys, SEEDS).sign(&mut Meter::new(n), b"", b"m", [4, 4, 8]).unwrap();
    }
}

#[test]
fn items_and_approvals_of_another_key_are_refused() {
    for cell in [(3, 4, 1), (5, 7, 2), (2, 3, 1), (3, 5, 2)] {
        let (mut w, other) = (hand::world(cell, "this key", 0), hand::world(cell, "that key", 0));
        let (kit, signers) = (other.coordinator.free(0).1[0], w.signers.clone());
        let mut entries = hand::until(&mut w, b"m", 2).unwrap();
        let (at, a) = (entries[0].len() - 10, hand::approval(&w, b"m"));
        entries[0][at..].copy_from_slice(&[&kit.batch[..8], &(kit.index as u16).to_le_bytes()].concat());
        assert_eq!(w.parties[signers[0]].sign(&a, &entries[0]), Err(Abort::Used));
        assert!(w.parties[signers[1]].sign(&a, &entries[1]).is_ok());
        let names = other.coordinator.ready().pop().unwrap().1;
        let joined = hand::join(&mut w, &signers, hand::one([Some(names[0]), None, None]));
        assert!(signers.iter().all(|&j| joined[j] == Err(Abort::Used)));
        if cell.0 == cell.2 + 1 {
            w.parties.iter_mut().for_each(Party::abandon);
            let joined = hand::join(&mut w, &signers, Task::Nonces(1, Some(kit.batch)));
            assert!(joined.iter().all(|x| *x == Err(Abort::Used)));
        }
        // mu comes from the tr that the signer tests.
        let mut group = w.parties[0].group().clone();
        group.forge()[0] ^= 1;
        let bent = Approval::new(&group, hand::set(&signers), b"", b"m").unwrap();
        assert_eq!(
            [w.parties[0].sign(&bent, &[]).err(), w.parties[0].sign(&a, &[]).err()],
            [Some(Abort::Order), None]
        );
    }
}

/// The keys of holder 0 after a run among the holders of these seeds, on a plain digest or with keys for claims.
fn run(own: &[[u8; 64]], firm: bool) -> Keys {
    let kems: Vec<_> = own.iter().map(setup::kem_key).collect();
    let plain = setup::holders(&kems).unwrap();
    let holders = if firm { claims::holders(&plain, &[6; 64]) } else { plain };
    let terms = Terms { n: 3, f: 1, holders, long: Long::Aes, slots: 1 };
    let start = |j: usize| {
        let fresh = SEEDS.get("set-up", j, 0);
        if firm {
            return Setup::firm(&terms, j, (&kems, &[6; 64]), &own[j], &fresh).unwrap();
        }
        Setup::new(&terms, j, &kems, &own[j], &fresh).unwrap()
    };
    let (mut all, mut sent): (Vec<_>, Vec<_>) = (0..3).map(start).unzip();
    for round in 1..setup::ROUNDS {
        let replies = setup::relay(&terms, round, &sent).unwrap();
        (all, sent) = all.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
    }
    all.remove(0).finish(&setup::relay(&terms, setup::ROUNDS, &sent).unwrap()[0]).unwrap()
}

/// A firm run and a run among strangers, beside a plain run on the list in the caller's record.
#[test]
fn keys_on_another_list_of_holders_are_refused() {
    let seeds = |label, j| SEEDS.get::<64>(label, j, 0);
    let list = [seeds("kem", 0), seeds("kem", 1), seeds("kem", 2)];
    let strangers = [list[0], seeds("other", 1), seeds("other", 2)];
    let (p, kems) = (row(2, 3), list.each_ref().map(setup::kem_key));
    let plain = run(&list, false);
    for (keys, want) in [
        (&plain, None),
        (&run(&list, true), Some(Abort::Order)),
        (&run(&strangers, false), Some(Abort::Order)),
    ] {
        // A dealer that lies writes the digest of these keys into its string.
        let deal = |i| dealer::deal(&p, &plain.terms, &kems, (&keys.name, &[9; 64]), &[i; 64]).ok();
        let mut string = (1..).find_map(deal).unwrap().remove(0).to_vec();
        string.truncate(string.len() - 64);
        string[5..69].copy_from_slice(&keys.terms.holders);
        seed_engine::hash::end("serac/string", &mut string);
        let known = Known { kems: kems.to_vec(), setup: None, ..known(&p) };
        let ends = [
            dealer::deal(&p, &keys.terms, &kems, (&keys.name, &[9; 64]), &[0; 64])
                .err()
                .filter(|e| *e == Abort::Order),
            dealer::take(&known, &[], keys, &string, &[2; 32]).err(),
            Keygen::new(&p, (keys, None, &kems), &[3; 64], &[4; 32]).err(),
        ];
        assert_eq!(ends, [want; 3]);
    }
}

#[test]
fn keys_on_a_family_are_refused() {
    let pairs = seed_engine::family::Family::covering(5, 1, 2, &[3, 12, 17]).unwrap();
    let (p, record) = (Profile::row(3, 5, 2, 2).unwrap(), Record::dealt(5));
    let (terms, from) = (record.terms(&p, Long::Aes), record.digest());
    let both = [keys::deal(&terms, &from, &[1; 64]), keys::deal_on(&terms, &pairs, &from, &[1; 64])];
    for (on, keys) in both.into_iter().map(Option::unwrap).enumerate() {
        let want = (on == 1).then_some(Abort::Order);
        let strings = (0..)
            .find_map(|i| dealer::deal(&p, &terms, &record.kems, (&keys[0].name, &[9; 64]), &[i; 64]).ok())
            .unwrap();
        let end = dealer::take(&known(&p), &[], &keys[0], &strings[0], &[2; 32]);
        assert_eq!(end.err(), want);
        let made = Keygen::new(&p, record.with(&keys[0]), &[3; 64], &[4; 32]);
        assert_eq!(made.err(), want);
    }
}

#[test]
fn a_string_that_comes_again_is_held_against_the_stored_share() {
    for p in [row(2, 3), row(3, 4)] {
        let keys = set_up(&p, Long::Aes, SEEDS);
        let deal =
            |i| dealer::deal(&p, &keys[0].terms, &known(&p).kems, (&keys[0].name, &[9; 64]), &[i; 64]).ok();
        let strings = (1..).find_map(deal).unwrap();
        let share = dealer::take(&known(&p), &[], &keys[1], &strings[1], &[2; 32]).unwrap();
        let again = dealer::take(&known(&p), &[share.group().kid], &keys[1], &strings[1], &[3; 32]);
        assert_eq!(again.err(), Some(Abort::Used));
        let (stored, sent) = (share.encode(), &strings[1][..]);
        let holds = |dealer, stored: &[u8], j: usize, b: &[u8]| {
            dealer::holds(&[dealer; 64], &Share::decode(stored).unwrap(), &keys[j], b)
        };
        assert!(holds(9, &stored, 1, sent));
        // Another dealer, the keys or the string of another holder, and a share with a torn own key.
        let mut torn = stored.to_vec();
        torn[GROUP_BYTES + 1] ^= 1;
        assert!(!holds(8, &stored, 1, sent) && !holds(9, &stored, 2, sent) && !holds(9, &torn, 1, sent));
        assert!(!holds(9, &stored, 1, &strings[2]) && !holds(9, &stored, 2, &strings[2]));
        let ended = |change: &dyn Fn(&mut Vec<u8>)| {
            let mut b = sent[..sent.len() - 64].to_vec();
            change(&mut b);
            seed_engine::hash::end("serac/string", &mut b);
            holds(9, &stored, 1, &b)
        };
        assert!(ended(&|_| {}) && !ended(&|b| b.push(0)));
        let edges = [GROUP_BYTES - 1, GROUP_BYTES, GROUP_BYTES + 1, sent.len() - 65];
        for at in (0..sent.len() - 64).step_by(97).chain(edges) {
            assert!(!ended(&|b| b[at] ^= 1) && !ended(&|b| b.truncate(at)), "{at}");
        }
        for at in [sent.len() - 64, sent.len() - 1] {
            let mut b = sent.to_vec();
            b[at] ^= 1;
            assert!(!holds(9, &stored, 1, &b) && !holds(9, &stored, 1, &sent[..at]));
        }
        assert!(!holds(9, &stored, 1, &[]));
    }
}
