//! Pair keys, key generation, records and stored forms. Each refusal stands beside a twin that passes.
mod common;

use common::{generate, run, set_up, terms};
use frazil::key::GROUP_BYTES;
use harness::{Meter, seed::Seeds};
use outside_tables::Abort::{self, Malformed, Order, Test};
use outside_tables::key::{Host, Keygen, Record, Share};
use outside_tables::pairs::{self, Pairing, Pairs};
use outside_tables::profile::Profile;
use outside_tables::{Helper, Signer};
use seed_engine::firm::claims;
use seed_engine::keys::{Keys, Long, Terms, deal};
use seed_engine::setup::{self, Setup, holders, kem_key};

fn seeds(count: usize) -> Vec<[u8; 64]> {
    (0..count).map(|j| [j as u8 + 1; 64]).collect()
}

/// ML-KEM keys for the set-up of these helpers.
fn engine(count: usize) -> Vec<Vec<u8>> {
    (0..count).map(|j| kem_key(&[j as u8 + 100; 64])).collect()
}

/// A run for pair keys, in which lie changes the replies of a round.
fn pairing(p: &Profile, lie: impl Fn(usize, &mut Vec<Vec<u8>>)) -> Vec<Result<Pairs, Abort>> {
    pairing_on(p, &seeds(p.parties()), &engine(p.m), lie)
}

fn pairing_on(
    p: &Profile,
    own: &[[u8; 64]],
    setup: &[Vec<u8>],
    lie: impl Fn(usize, &mut Vec<Vec<u8>>),
) -> Vec<Result<Pairs, Abort>> {
    let count = p.parties();
    let kems: Vec<_> = own.iter().map(kem_key).collect();
    let mut states: Vec<_> =
        (0..count).map(|j| Pairing::new(p, j, (&kems, setup), &own[j], &[9; 64])).collect();
    for round in 1..=pairs::ROUNDS {
        let sent: Vec<_> = states.iter().map(|s| s.as_ref().map(|x| x.1.clone())).collect();
        let Ok(sent) = sent.into_iter().collect::<Result<Vec<_>, _>>() else {
            return states.into_iter().map(|s| s.and(Err(Order))).collect();
        };
        let mut replies = pairs::relay(p, round, &sent).unwrap();
        lie(round, &mut replies);
        let each = states.into_iter().zip(&replies);
        if round == pairs::ROUNDS {
            return each.map(|(s, b)| s?.0.finish(b)).collect();
        }
        states = each.map(|(s, b)| s?.0.step(b)).collect();
    }
    unreachable!()
}

#[test]
fn profiles_keep_to_their_table() {
    assert!(Profile::row(3, 1, 64, 2).is_some_and(|p| p.valid() && Profile::decode(&p.encode()) == Some(p)));
    for (m, h, n, t) in
        [(3, 1, 65, 2), (3, 1, 3, 1), (3, 1, 3, 4), (6, 2, 3, 2), (9, 4, 3, 2), (25, 12, 3, 2)]
    {
        assert!(Profile::row(m, h, n, t).is_none());
    }
    let p = Profile::row(4, 1, 5, 3).unwrap();
    assert!(Profile::decode(&[4, 1, 5, 3, 2]).is_none() && !Profile { digits: 12, ..p }.valid());
    assert!(p.admits(0b10101) && !p.admits(0b101) && !p.admits(0b1111) && !p.admits(0b100101));
    for (m, h) in [(3, 1), (4, 1), (5, 2), (7, 2), (10, 3), (13, 4), (13, 6), (17, 8), (19, 6), (25, 8)] {
        let p = Profile::row(m, h, 3, 2).unwrap();
        assert!(h < p.makers[0] && p.makers[0] <= p.makers[1] && p.makers[1] <= m && 2 * h + p.slots() == m);
    }
}

#[test]
fn a_run_for_pair_keys_needs_distinct_keys_its_salt_and_all_echoes() {
    let p = Profile::row(3, 1, 2, 2).unwrap();
    let (own, honest) = (seeds(5), pairing(&p, |_, _| {}));
    let stored: Vec<_> = honest.iter().map(|x| x.as_ref().unwrap().encode()).collect();
    let key = |j: usize, l: usize| stored[j][stored[j].len() - 64 - 32 * (5 - l)..][..32].to_vec();
    assert!((0..5).all(|j| (0..j).all(|l| key(j, l) == key(l, j))) && key(0, 1) != key(0, 2));
    let (kems, setup): (Vec<_>, _) = (own.iter().map(kem_key).collect(), engine(3));
    let new =
        |me: usize, kems: &[Vec<u8>]| Pairing::new(&p, me, (kems, &setup), &own[me % 5], &[0; 64]).err();
    let (mut shared, mut short) = (kems.clone(), kems.clone());
    shared[4] = kems[0].clone();
    short[1].pop();
    assert_eq!(new(0, &kems), None);
    let wrong = [
        new(0, &shared),
        new(1, &shared),
        new(4, &shared),
        new(0, &short),
        new(0, &kems[..4]),
        new(5, &kems),
    ];
    assert_eq!(wrong, [Some(Order); 6]);
    let (mut foreign, mut unfit) = (kems.clone(), kems.clone());
    (foreign[0], unfit[2]) = (kem_key(&[77; 64]), vec![255; 1568]);
    assert_eq!([new(0, &foreign), new(1, &foreign)], [Some(Order), None]);
    for (kems, end) in [(&kems, None), (&unfit, Some(Order))] {
        let (state, salt) = Pairing::new(&p, 0, (kems, &setup), &own[0], &[0; 64]).unwrap();
        assert_eq!(state.step(&salt.repeat(5)).err(), end);
    }
    let ends = |round, at: usize, cut: bool| {
        let lie = |r, replies: &mut Vec<Vec<u8>>| {
            if r == round && cut {
                replies[1].pop();
            } else if r == round {
                replies[1][at] ^= 1;
            }
        };
        pairing(&p, lie).iter().map(|x| x.as_ref().err().copied()).collect::<Vec<_>>()
    };
    assert_eq!(ends(1, 64, false)[1], Some(Order));
    assert_eq!(ends(1, 0, false), [Some(Test); 5]);
    assert_eq!(ends(2, 0, false), [Some(Test), Some(Test), None, None, None]);
    assert_eq!(ends(3, 0, false), [None, Some(Test), None, None, None]);
    assert!((1..4).all(|round| ends(round, 0, true)[1] == Some(Malformed)));
    let (state, salt) = Pairing::new(&p, 0, (&kems, &setup), &own[0], &[0; 64]).unwrap();
    assert_eq!(state.finish(&[0; 128]).err(), Some(Order));
    assert!(pairs::relay(&p, 1, &vec![salt.clone(); 5]).is_ok());
    let refused =
        [(0, 5), (4, 5), (1, 4), (2, 5)].map(|(r, n)| pairs::relay(&p, r, &vec![salt.clone(); n]).err());
    assert_eq!(refused, [Some(Order), Some(Order), Some(Order), Some(Malformed)]);
    assert_eq!(pairs::relay(&Profile { t: 1, ..p }, 1, &vec![salt.clone(); 5]).err(), Some(Order));
    let with = |at: usize, x: u8| {
        let mut b = stored[0].to_vec();
        b[at] = x;
        Pairs::decode(&sealed(&b)).err()
    };
    assert_eq!(
        [with(5, 4), with(5, 5), with(4, 2), with(2, 3)],
        [None, Some(Malformed), Some(Order), Some(Malformed)]
    );
    assert_eq!(
        [Pairs::decode(&stored[0][1..]).err(), Pairs::decode(&[]).err()],
        [Some(Order), Some(Malformed)]
    );
}

#[test]
fn the_keys_of_the_set_up_stand_apart() {
    let p = Profile::row(3, 1, 2, 2).unwrap();
    let (own, setup) = (seeds(5), engine(3));
    let kems: Vec<_> = own.iter().map(kem_key).collect();
    let new = |setup: &[Vec<u8>]| Pairing::new(&p, 0, (&kems, setup), &own[0], &[0; 64]).err();
    let with = |at: usize, key: &[u8]| {
        let mut out = setup.clone();
        out[at] = key.to_vec();
        new(&out)
    };
    assert_eq!([new(&setup), with(0, &kem_key(&[77; 64]))], [None; 2]);
    // One list for both runs, and one key of a helper or a holder at each place.
    assert_eq!(new(&kems[..3]), Some(Order));
    assert!((0..15).all(|i| with(i / 5, &kems[i % 5]) == Some(Order)));
    // Two equal keys, other counts and other lengths.
    assert_eq!([with(1, &setup[0]), with(2, &setup[0]), with(2, &setup[1])], [Some(Order); 3]);
    assert_eq!([new(&setup[..2]), new(&engine(4)), new(&[])], [Some(Order); 3]);
    assert_eq!([with(0, &setup[0][1..]), with(2, &[&setup[2][..], &[0]].concat())], [Some(Order); 2]);
    let honest = pairing(&p, |_, _| {});
    assert!(honest.iter().all(|x| Some(*x.as_ref().unwrap().helpers()) == holders(&setup)));
}

/// Stored pair keys under a new digest.
fn sealed(b: &[u8]) -> Vec<u8> {
    let head = &b[..b.len() - 64];
    [head, &seed_engine::hash::digest("frazil-outside/pairs-stored", &[head])].concat()
}

struct Made {
    p: Profile,
    pairs: Vec<Pairs>,
    keys: Vec<Keys>,
    shares: Vec<Share>,
    records: Vec<Record>,
}

fn made(run: u64) -> Made {
    let p = Profile::row(4, 1, 3, 2).unwrap();
    let mut m = Meter::new(7);
    let (pairs, keys) = set_up(&mut m, &p, Long::Aes, Seeds::Run(run)).unwrap();
    let (shares, told) =
        (0..8).find_map(|i| generate(&mut m, (&pairs, &keys), (Seeds::Run(run), i)).ok()).unwrap();
    let records = (0..3).map(|i| Record::admit(&pairs[4 + i], &told[i]).unwrap()).collect();
    Made { p, pairs, keys, shares, records }
}

/// The stored form with one byte changed.
fn changed(b: &[u8], at: usize) -> Vec<u8> {
    let mut out = b.to_vec();
    out[at] ^= 1;
    out
}

#[test]
fn a_holder_admits_a_record_on_the_macs_of_all_helpers() {
    let (x, other) = (made(1), made(2));
    assert!(
        x.records.iter().all(|r| r.name() == x.shares[0].record().name())
            && x.records[0].name() != other.records[0].name()
    );
    let macs: Vec<_> = (0..4).map(|a| x.shares[a].macs(&x.keys[a], &x.pairs[a]).unwrap()).collect();
    let foreign = [&x.pairs[1], &x.pairs[5], &other.pairs[0]].map(|k| x.shares[0].macs(&x.keys[0], k).err());
    assert_eq!(foreign, [Some(Order); 3]);
    let told = x.records[0].tell(&macs).unwrap();
    let admit = |j: usize, b: &[u8]| Record::admit(&x.pairs[j], b).err();
    assert_eq!([admit(4, &told[0]), admit(5, &told[1]), admit(5, &told[0])], [None, None, Some(Test)]);
    assert_eq!([admit(4, &told[0][1..]), admit(0, &told[0])], [Some(Malformed), Some(Order)]);
    // The profile, the digest of the holders, the set-up, kid, rho, t and the MAC.
    let ends = [2, 5, 69, 133, 197, 229, GROUP_BYTES].map(|at| admit(4, &changed(&told[0], at)));
    assert_eq!(ends, [Some(Order), Some(Order), Some(Test), Some(Test), Some(Test), Some(Test), Some(Test)]);
    let (mut one, mut short) = (macs.clone(), macs.clone());
    one[3] = vec![0; 96];
    short[3].pop();
    assert_eq!(admit(4, &x.records[0].tell(&one).unwrap()[0]), Some(Test));
    assert_eq!(
        [x.records[0].tell(&short).err(), x.records[0].tell(&macs[..3]).err()],
        [Some(Malformed), Some(Order)]
    );
    assert_eq!(Record::admit(&other.pairs[4], &told[0]).err(), Some(Order));
    let signer = |k: &Pairs, b: &[u8]| Signer::new(k, b).err();
    assert_eq!([signer(&x.pairs[6], &told[2]), signer(&x.pairs[3], &told[2])], [None, Some(Order)]);
    assert_eq!(signer(&x.pairs[4], &changed(&told[0], 197)), Some(Test));
    // A torn store, and the same under a new digest.
    let mut torn = x.pairs[4].encode().to_vec();
    let len = torn.len();
    torn[len - 192..].fill(0);
    assert_eq!(Pairs::decode(&torn).err(), Some(Malformed));
    assert_eq!(signer(&Pairs::decode(&sealed(&torn)).unwrap(), &told[0]), Some(Test));
    let claim =
        |m, h| Record::claim(&Profile::row(m, h, 3, 2).unwrap(), &[0; 64], &told[0][..GROUP_BYTES]).err();
    assert_eq!([claim(4, 1), claim(3, 1)], [None, Some(Order)]);
}

#[test]
fn helpers_on_other_lists_do_not_join() {
    let x = made(5);
    let second = Profile::row(4, 1, 2, 2).unwrap();
    let other = set_up(&mut Meter::new(6), &second, Long::Aes, Seeds::Run(5)).unwrap().0;
    assert_eq!(other[0].helpers(), x.pairs[0].helpers());
    let pairs = [&x.pairs[0], &other[1], &x.pairs[2], &x.pairs[3]];
    let start = |a: usize| Keygen::new(&x.keys[a], pairs[a], &[a as u8 + 1; 64]).unwrap();
    let (mut states, mut salts): (Vec<_>, Vec<_>) = (0..4).map(start).unzip();
    let kems: Vec<_> = (0..4).map(|j| kem_key(&Seeds::Run(5).get("kem", j, 1))).collect();
    let (mut base, salt) = frazil::keygen::Keygen::new(&x.p.inner, &x.keys[3], &kems, &[3; 64]).unwrap();
    salts[3] = salt;
    let request =
        Host::new(&x.p, &x.keys[0].terms, &x.keys[0].name, &x.pairs[0].tie()).unwrap().round(&salts);
    let request = &request.unwrap()[0];
    let ends: Vec<_> = (0..3).map(|a| states[a].step(&x.keys[a], request).err()).collect();
    assert_eq!((ends, base.step(&x.keys[3], request).err()), (vec![None, Some(Order), None], Some(Order)));
    // The same profile and hd: another run on the same keys, and a run with other holders.
    let own: Vec<[u8; 64]> = (0..7).map(|j| Seeds::Run(5).get("kem", j, 0)).collect();
    let setup: Vec<_> = (0..4).map(|j| kem_key(&Seeds::Run(5).get("kem", j, 1))).collect();
    let strangers = [&own[..4], &seeds(3)].concat();
    let macs: Vec<_> = (0..4).map(|a| x.shares[a].macs(&x.keys[a], &x.pairs[a]).unwrap()).collect();
    let told = x.records[0].tell(&macs).unwrap();
    for own in [&own, &strangers] {
        let again = pairing_on(&x.p, own, &setup, |_, _| {});
        let (mut state, salt) = Keygen::new(&x.keys[1], again[1].as_ref().unwrap(), &[1; 64]).unwrap();
        salts[1] = salt;
        let host = Host::new(&x.p, &x.keys[0].terms, &x.keys[0].name, &x.pairs[0].tie());
        assert_eq!(state.step(&x.keys[1], &host.unwrap().round(&salts).unwrap()[1]).err(), Some(Order));
        assert_eq!(Signer::new(again[4].as_ref().unwrap(), &told[0]).err(), Some(Test));
    }
    let kid = |tie| *Record::claim(&x.p, tie, &told[0][..GROUP_BYTES]).unwrap().kid();
    assert!(kid(&[0; 64]) != kid(&[1; 64]));
    // An unlisted profile.
    let (odd, kems): (_, Vec<_>) = (Profile { digits: 12, ..x.p }, own.iter().map(kem_key).collect());
    let ends = [&x.p, &odd].map(|p| {
        [
            Pairing::new(p, 0, (&kems, &setup), &own[0], &[0; 64]).err(),
            Record::claim(p, &[0; 64], &told[0][..GROUP_BYTES]).err(),
            Share::decode(p, &x.shares[0].encode()).err(),
            Host::new(p, &x.keys[0].terms, &x.keys[0].name, &x.pairs[0].tie()).err(),
        ]
    });
    assert_eq!(ends, [[None; 4], [Some(Order); 4]]);
    // A publisher forms tie from its own lists and the name of the run.
    let kems: Vec<_> = (0..7).flat_map(|j| kem_key(&Seeds::Run(5).get("kem", j, 0))).collect();
    let tie = pairs::tie(&pairs::lists(&x.p, &holders(&setup).unwrap(), &kems), x.pairs[0].run());
    assert!(tie == x.pairs[0].tie() && tie != other[0].tie());
}

/// A changed stored form of keys with a digest that fits.
fn resealed(mut b: Vec<u8>) -> Vec<u8> {
    let last = b.len() - 64;
    let end = seed_engine::hash::digest("seed-engine/stored", &[&b[..last]]);
    b[last..].copy_from_slice(&end);
    b
}

#[test]
fn a_share_keeps_its_keys_and_its_ranges() {
    let x = made(3);
    let stored = x.shares[1].encode();
    assert_eq!(stored.len(), Share::stored_bytes(&x.p));
    assert!(*Share::decode(&x.p, &stored).unwrap().encode() == *stored);
    let mut empty = x.p;
    (empty.inner.n, empty.inner.slots) = (0, 0);
    assert_eq!(Share::decode(&empty, &stored).err(), Some(Order));
    let (keys, pairs) = (x.keys[1].encode(), x.pairs[1].encode());
    let helper = |share: &[u8], keys: &[u8], pairs: &[u8]| {
        let share = Share::decode(&x.p, share)?;
        Helper::new(share, Keys::decode(keys)?, &Pairs::decode(pairs)?).map(drop)
    };
    assert_eq!(helper(&stored, &keys, &pairs), Ok(()));
    let others = [
        helper(&stored, &resealed(changed(&keys, keys.len() - 194)), &pairs),
        helper(&stored, &keys, &sealed(&changed(&pairs, pairs.len() - 65))),
        helper(&stored, &x.keys[2].encode(), &x.pairs[2].encode()),
        helper(&changed(&stored, 133), &keys, &pairs),
        helper(&changed(&stored, GROUP_BYTES), &keys, &pairs),
    ];
    assert_eq!(others, [Err(Order); 5]);
    // The own key, a tail of zeros from the first point, from Gamma and from the last lock keys on, and one bit.
    for at in [GROUP_BYTES + 161, GROUP_BYTES + 161 + 3680, stored.len() - 57] {
        let mut torn = stored.to_vec();
        torn[at..].fill(0);
        assert_eq!(helper(&torn, &keys, &pairs), Err(Order));
    }
    let ends = [GROUP_BYTES + 65, stored.len() - 1].map(|at| helper(&changed(&stored, at), &keys, &pairs));
    assert_eq!(ends, [Err(Order); 2]);
    let filled = |at: usize, len: usize| {
        let mut b = stored.to_vec();
        b[at..at + len].fill(255);
        Share::decode(&x.p, &b).err()
    };
    let (first, lock) = (GROUP_BYTES + 161, stored.len() - 57);
    let ranges = [filled(GROUP_BYTES, 1), filled(first, 3), filled(first + 3680, 7), filled(lock, 7)];
    assert_eq!(ranges, [Some(Malformed); 4]);
    assert_eq!([filled(lock + 25, 32), Share::decode(&x.p, &stored[1..]).err()], [None, Some(Malformed)]);
    // The last byte of lambda in each slot ends with four fill bits.
    let each = (stored.len() - first - 3680 - 784) / x.p.slots();
    for (slot, bit) in (0..x.p.slots()).flat_map(|s| (3..8).map(move |bit| (s, bit))) {
        let mut b = stored.to_vec();
        b[lock + 24 - each * slot] = 1 << bit;
        assert_eq!(Share::decode(&x.p, &b).err(), (bit > 3).then_some(Malformed));
    }
}

#[test]
fn a_set_up_for_firm_batches_does_not_serve() {
    let (p, mut m, seeds) = (Profile::row(4, 1, 3, 2).unwrap(), Meter::new(7), Seeds::Run(6));
    let (pairs, plain) = set_up(&mut m, &p, Long::Aes, seeds).unwrap();
    let own: Vec<[u8; 64]> = (0..4).map(|j| seeds.get("kem", j, 1)).collect();
    let kems: Vec<_> = own.iter().map(kem_key).collect();
    let terms = Terms { holders: claims::holders(pairs[0].helpers(), &[3; 64]), ..plain[0].terms };
    let first = |j: usize| Setup::firm(&terms, j, (&kems, &[3; 64]), &own[j], &[j as u8 + 1; 64]);
    let relay = |round, sent: &[Vec<u8>]| setup::relay(&terms, round, sent);
    let firm = run(&mut m, (4, setup::ROUNDS), first, relay, Setup::step, Setup::finish).unwrap();
    let ends = |keys: &[Keys]| [0, 1, 2, 3].map(|a| Keygen::new(&keys[a], &pairs[a], &[1; 64]).err());
    assert_eq!([ends(&plain), ends(&firm)], [[None; 4], [Some(Order); 4]]);
}

#[test]
fn key_generation_keeps_to_its_keys() {
    let x = made(4);
    let new = |keys: &Keys, pairs: &Pairs| Keygen::new(keys, pairs, &[1; 64]).err();
    let mut foreign = terms(&x.pairs[0], Long::Aes);
    foreign.holders[0] ^= 1;
    let mut foreign = deal(&foreign, &[5; 64], &[2; 64]).unwrap()[0].encode().to_vec();
    let last = foreign.len() - 64;
    foreign[last - 129..last].fill(0);
    let foreign = [Keys::decode(&resealed(foreign)).unwrap()];
    assert_eq!(new(&x.keys[0], &x.pairs[0]), None);
    // Dealt keys on the true terms are refused for their origin, and pass as keys of a run.
    let dealt = deal(&terms(&x.pairs[0], Long::Aes), &[5; 64], &[2; 64]).unwrap().remove(0);
    let mut run = dealt.encode().to_vec();
    run[last - 129..last].fill(0);
    let run = Keys::decode(&resealed(run)).unwrap();
    assert_eq!([new(&dealt, &x.pairs[0]), new(&run, &x.pairs[0])], [Some(Order), None]);
    assert_eq!([new(&foreign[0], &x.pairs[0]), new(&x.keys[0], &x.pairs[1])], [Some(Order); 2]);
    // Other pair keys at the end: all steps but the last read the set-up alone.
    let stored = x.pairs[0].encode();
    let planted = Pairs::decode(&sealed(&changed(&stored, stored.len() - 65))).unwrap();
    let mut host = Host::new(&x.p, &x.keys[0].terms, &x.keys[0].name, &x.pairs[0].tie()).unwrap();
    assert_eq!(host.record().err(), Some(Test));
    let start = |a: usize| Keygen::new(&x.keys[a], &x.pairs[a], &[a as u8 + 1; 64]).unwrap();
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..4).map(start).unzip();
    let last = loop {
        let replies = host.round(&sent).unwrap();
        if states[0].waits_for_verdict() {
            break replies;
        }
        sent = (0..4).map(|a| states[a].step(&x.keys[a], &replies[a]).unwrap()).collect();
    };
    let pairs = [&planted, &x.pairs[1], &x.pairs[2], &x.pairs[3]];
    let end = |(a, s): (usize, Keygen)| s.finish(&x.keys[a], pairs[a], &last[a], &[3; 32]);
    let ends: Vec<_> = states.into_iter().enumerate().map(end).collect();
    assert_eq!(ends[0].as_ref().err(), Some(&Order));
    // The own key hashes the fresh bytes, kid, the number and the vectors.
    let stored = ends[1].as_ref().unwrap().encode();
    let (kid, mut own) = (host.record().unwrap().kid().to_vec(), [0; 32]);
    let input: [&[u8]; 4] = [&[3; 32], &kid, &[1], &stored[GROUP_BYTES + 161..]];
    seed_engine::hash::oracle("frazil-outside/own", &input).squeeze(&mut own);
    assert_eq!(stored[GROUP_BYTES + 65..GROUP_BYTES + 97], own);
}
