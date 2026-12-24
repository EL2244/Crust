//! The set-up end to end, and each refusal beside a run that passes.
mod common;

use common::covered::{first, folded, pairs, second};
use harness::meter::{Hop, Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use seed_engine::keys::{Keys, Long, Origin, Terms, VERSION, deal, deal_on, sets, take, take_on};
use seed_engine::lab::as_version;
use seed_engine::setup::{ROUNDS, Setup, holders, kem_key, makers, relay};
use seed_engine::{Abort, hash, rule};

#[global_allocator]
static WATCH: harness::hostile::Watch = harness::hostile::Watch;

fn terms(n: usize, f: usize) -> Terms {
    Terms { n, f, holders: holders(&kems(n, Seeds::Fixed("setup"))).unwrap(), long: Long::Aes, slots: 1 }
}

fn kems(n: usize, seeds: Seeds) -> Vec<Vec<u8>> {
    (0..n).map(|j| kem_key(&seeds.get("kem", j, 0))).collect()
}

fn start(t: &Terms, j: usize, seeds: Seeds, run: u64) -> Result<(Setup, Vec<u8>), Abort> {
    let list = kems(t.n, seeds);
    let t = Terms { holders: holders(&list).unwrap(), ..*t };
    Setup::new(&t, j, &list, &seeds.get("kem", j, 0), &seeds.get("fresh", j, run))
}

fn why(s: Silence<Abort>) -> Abort {
    if let Silence::Aborted(e) = s { e } else { Abort::Order }
}

/// The end of each holder, or the first refusal before the last delivery.
fn run(m: &mut Meter, t: &Terms, seeds: Seeds, without: u64) -> Result<Vec<Result<Keys, Abort>>, Abort> {
    let ids: Vec<usize> = (0..t.n).collect();
    m.begin(Phase::Keygen);
    let first = |j, (), _: &[u8]| start(t, j, seeds, 0).map(|(s, out)| (s.without(without), out));
    let mut moves = m.round_by_value(&ids, vec![(); t.n], To::All(&[]), first);
    for round in 1..=ROUNDS {
        let (states, sent): (Vec<Setup>, Vec<Vec<u8>>) =
            all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| relay(t, round, &sent))?;
        if round == ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            return Ok(ends.into_iter().map(|e| e.map_err(why)).collect());
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// Whether all holders of each key for covers have the same copy. These keys stand before the last 193 bytes.
fn covers_agree(keys: &[&Keys]) -> bool {
    let mut seen = std::collections::HashMap::new();
    keys.iter().all(|k| {
        let (sets, stored) = (k.terms.covers_of(k.me), k.encode());
        let own = stored[stored.len() - 193 - 32 * sets.len()..].chunks(32);
        sets.iter().zip(own).all(|(set, key)| seen.entry(*set).or_insert(key.to_vec()) == key)
    })
}

/// Whether all holders of each pair key and seed have the same copy.
fn agree(keys: &[&Keys]) -> bool {
    let both = |a: &Keys, b: &Keys| {
        let lack = sets(a.terms.n, a.terms.f, 1 << a.me | 1 << b.me);
        a.name == b.name
            && a.pair_key(b.me) == b.pair_key(a.me)
            && lack.iter().all(|&u| a.seed(u) == b.seed(u))
    };
    keys.iter().all(|a| keys.iter().all(|b| a.me == b.me || both(a, b)))
}

/// A run in which one message changes on its way.
fn changed(
    t: &Terms,
    at: (usize, usize, bool),
    without: u64,
    change: fn(&mut Vec<u8>),
) -> Vec<Result<Keys, Abort>> {
    let mut m = Meter::new(t.n);
    m.tamper(move |hop: Hop, mut message| {
        if (hop.step, hop.party, hop.from_party) == at {
            change(&mut message);
        }
        Some(message)
    });
    run(&mut m, t, Seeds::Fixed("setup"), without).unwrap_or_else(|e| vec![Err(e)])
}

fn ends(all: &[Result<Keys, Abort>]) -> Vec<Option<Abort>> {
    all.iter().map(|e| e.as_ref().err().copied()).collect()
}

#[test]
fn all_holders_agree_on_distinct_keys() {
    for (n, f, sent) in [(3, 1, 0), (5, 2, 64), (7, 2, 288), (9, 4, 1344)] {
        let mut m = Meter::new(n);
        let keys: Vec<Keys> = run(&mut m, &terms(n, f), Seeds::Fixed("setup"), 0)
            .unwrap()
            .into_iter()
            .map(Result::unwrap)
            .collect();
        assert!(agree(&keys.iter().collect::<Vec<_>>()));
        let mut seeds: Vec<_> =
            sets(n, f, 0).iter().map(|&u| keys[makers(n, u).0].seed(u).unwrap()).collect();
        seeds.extend((1..n).flat_map(|j| (0..j).map(move |l| (j, l))).map(|(j, l)| keys[j].pair_key(l)));
        let count = seeds.len();
        seeds.sort();
        seeds.dedup();
        assert_eq!(seeds.len(), count);
        let tally = m.of(Phase::Keygen);
        assert!(tally.rounds == 4 && tally.sent.iter().all(|&b| b as usize == 64 + 1600 * (n - 1) + sent));
    }
}

#[test]
fn a_false_seed_fails_the_echo_and_splits_the_holders_without_it() {
    let (t, flip) = (terms(5, 2), (|m| m[0] ^= 1) as fn(&mut Vec<u8>));
    assert_eq!(ends(&changed(&t, (9, 0, true), 0, flip)), [None; 5]);
    let refused = ends(&changed(&t, (2, 0, true), 0, flip));
    assert_eq!(refused.iter().filter(|e| **e == Some(Abort::Test)).count(), 3);
    let stored = changed(&t, (2, 0, true), rule::SETUP_ECHO, flip);
    assert!(!agree(&stored.iter().map(|k| k.as_ref().unwrap()).collect::<Vec<_>>()));
}

#[test]
fn a_false_key_for_covers_fails_the_echo() {
    // The last key in a reply is one for covers.
    let (t, flip) =
        (Terms { slots: 3, ..terms(7, 2) }, (|m| *m.last_mut().unwrap() ^= 1) as fn(&mut Vec<u8>));
    assert_eq!(ends(&changed(&t, (9, 0, false), 0, flip)), [None; 7]);
    let refused = ends(&changed(&t, (3, 0, false), 0, flip));
    assert!(refused[0] == Some(Abort::Test) && refused.iter().flatten().count() == 4);
    let stored = changed(&t, (3, 0, false), rule::SETUP_ECHO, flip);
    let stored: Vec<_> = stored.iter().map(|k| k.as_ref().unwrap()).collect();
    assert!(agree(&stored) && !covers_agree(&stored));
}

#[test]
fn those_that_store_agree_after_each_change() {
    let t = terms(5, 2);
    for step in 1..5 {
        for party in 0..5 {
            for from_party in [false, true].into_iter().filter(|from| !from || step < 4) {
                let all = changed(&t, (step, party, from_party), 0, |m| *m.last_mut().unwrap() ^= 4);
                assert!(all.iter().any(Result::is_err));
                assert!(agree(&all.iter().flatten().collect::<Vec<_>>()));
            }
        }
    }
}

#[test]
fn the_own_salt_must_stand() {
    let t = terms(3, 1);
    assert_eq!(ends(&changed(&t, (1, 1, false), 0, |m| m[64] ^= 1)), [Some(Abort::Order)]);
    assert_eq!(ends(&changed(&t, (1, 1, false), 0, |m| m[0] ^= 1)), [Some(Abort::Test); 3]);
    // A list of an earlier run gives the old name again, unless the salt is tested.
    let seeds = Seeds::Fixed("setup");
    let old: Vec<u8> = (0..3).flat_map(|j| start(&t, j, seeds, 0).unwrap().1).collect();
    assert!(start(&t, 0, seeds, 0).unwrap().0.step(&old).is_ok());
    assert_eq!(start(&t, 0, seeds, 1).unwrap().0.step(&old).err(), Some(Abort::Order));
    assert!(start(&t, 0, seeds, 1).unwrap().0.without(rule::OWN_SALT).step(&old).is_ok());
}

#[test]
fn macs_name_both_ends_in_order() {
    let (t, mut m, kept) =
        (terms(3, 1), Meter::new(3), std::rc::Rc::new(std::cell::RefCell::new(Vec::new())));
    let own = kept.clone();
    m.tamper(move |hop: Hop, message| match (hop.step, hop.party, hop.from_party) {
        (3, 0, true) => Some(own.replace(message.clone())).map(|_| message),
        (4, 0, false) => Some(own.borrow().clone()),
        _ => Some(message),
    });
    assert_eq!(ends(&run(&mut m, &t, Seeds::Fixed("setup"), 0).unwrap()), [Some(Abort::Test), None, None]);
}

#[test]
fn other_terms_or_keys_give_no_common_seed() {
    let (t, seeds) = (terms(3, 1), Seeds::Fixed("setup"));
    let play = |terms: [Terms; 3], last: Vec<u8>| {
        let mut lists = [kems(3, seeds), kems(3, seeds), kems(3, seeds)];
        lists[0][2] = last;
        let new = |j: usize| {
            Setup::new(&terms[j], j, &lists[j], &seeds.get("kem", j, 0), &[j as u8 + 1; 64]).unwrap()
        };
        let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..3).map(new).unzip();
        for round in 1..ROUNDS {
            let replies = relay(&t, round, &sent).unwrap();
            (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
        }
        let replies = relay(&t, ROUNDS, &sent).unwrap();
        states.into_iter().zip(&replies).map(|(s, r)| s.finish(r).err()).collect::<Vec<_>>()
    };
    let (key, test) = (kems(3, seeds).remove(2), Some(Abort::Test));
    assert_eq!(play([t; 3], key.clone()), [None; 3]);
    assert_eq!(play([Terms { long: Long::Keccak, ..t }, t, t], key), [test; 3]);
    let (mut list, stranger) = (kems(3, seeds), kem_key(&[1; 64]));
    list[2] = stranger.clone();
    assert_eq!(play([Terms { holders: holders(&list).unwrap(), ..t }, t, t], stranger), [test; 3]);
}

#[test]
fn terms_keys_and_turns_are_tested() {
    let (t, seeds) = (terms(3, 1), Seeds::Fixed("setup"));
    let (list, own) = (kems(3, seeds), seeds.get("kem", 0, 0));
    let new = |t: &Terms, me, list: &[Vec<u8>]| Setup::new(t, me, list, &own, &[1; 64]).err();
    assert_eq!(new(&t, 0, &list), None);
    // Strangers' keys pass under their own digest, and not under the copied one.
    let under = |list: &[Vec<u8>]| Terms { holders: holders(list).unwrap_or([0; 64]), ..t };
    let strangers = [list[0].clone(), kem_key(&[1; 64]), kem_key(&[2; 64])];
    assert_eq!([new(&under(&strangers), 0, &strangers), new(&t, 0, &strangers)], [None, Some(Abort::Order)]);
    let twice = [list[0].clone(), list[1].clone(), list[1].clone()];
    let apart = [list[0].clone(), list[1].clone(), list[0].clone()];
    let short = [list[0].clone(), list[1].clone(), list[2][1..].to_vec()];
    // A double key beside an empty one has no digest.
    let double = [list[0].clone(), [&list[1][..], &list[2]].concat(), Vec::new()];
    let long = [list[0].clone(), [&list[1][..], &[0]].concat(), list[2].clone()];
    assert!(holders(&list).is_some() && [double, short.clone(), long].iter().all(|l| holders(l).is_none()));
    let fit = |list: &[Vec<u8>]| new(&under(list), 0, list);
    for wrong in
        [new(&t, 1, &list), new(&t, 3, &list), fit(&twice), fit(&apart), fit(&short), fit(&list[..2])]
    {
        assert_eq!(wrong, Some(Abort::Order));
    }
    for (n, f) in [(3, 0), (4, 2), (32, 1), (31, 15)] {
        assert!(!terms(n, f).valid() && deal(&terms(n, f), &[5; 64], &[1; 64]).is_none());
    }
    for at in [None, Some(0), Some(63)] {
        let seed = core::array::from_fn(|i| (at == Some(i)) as u8);
        assert_eq!(deal(&t, &[5; 64], &seed).is_some(), at.is_some());
    }
    assert!(terms(25, 12).valid() && terms(31, 1).valid());
    assert_eq!(start(&t, 0, seeds, 0).unwrap().0.finish(&[0; 64]).err(), Some(Abort::Order));
    let bad = [list[0].clone(), list[1].clone(), vec![255; 1568]];
    let (setup, salt) = Setup::new(&under(&bad), 0, &bad, &own, &[1; 64]).unwrap();
    assert_eq!(setup.step(&salt.repeat(3)).err(), Some(Abort::Order));
}

/// Ciphertexts and padded seeds, from the text of Algorithm 6.
#[test]
fn coins_and_pads_name_both_ends_in_order() {
    let (t, seeds, mut log) = (terms(5, 2), Seeds::Fixed("setup"), Vec::new());
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..5).map(|j| start(&t, j, seeds, 0).unwrap()).unzip();
    for round in 1..ROUNDS {
        let replies = relay(&t, round, &sent).unwrap();
        (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
        log.push(sent.clone());
    }
    let replies = relay(&t, ROUNDS, &sent).unwrap();
    let keys: Vec<_> = states.into_iter().zip(&replies).map(|(s, r)| s.finish(r).unwrap()).collect();
    for j in 0..5 {
        let (mut ciphertexts, mut parts) = (Vec::new(), Vec::new());
        for v in (0..5).filter(|&v| v != j) {
            let (own, fresh): ([u8; 64], [u8; 64]) = (seeds.get("kem", j, 0), seeds.get("fresh", j, 0));
            let (mut coins, ends) = ([0; 32], [j as u8, v as u8]);
            hash::oracle("seed-engine/setup-coins", &[&own, &fresh, &keys[j].name, &ends])
                .squeeze(&mut coins);
            ciphertexts.extend(kem::encapsulate(kem::Set::MlKem1024, &kems(5, seeds)[v], &coins).unwrap().0);
            let pair = [j.min(v) as u8, j.max(v) as u8];
            let mut pads =
                hash::prf(&keys[j].pair_key(v), "seed-engine/setup-send", &[&keys[j].name, &pair, &ends]);
            for u in sets(5, 2, 1 << j | 1 << v)
                .into_iter()
                .filter(|&u| makers(5, u).0 == j && makers(5, u).1 != v)
            {
                let mut pad = [0; 32];
                pads.squeeze(&mut pad);
                parts.extend(pad.iter().zip(keys[j].seed(u).unwrap()).map(|(a, b)| a ^ b));
            }
        }
        assert!(log[0][j] == ciphertexts && log[1][j] == parts && parts.len() == 64);
    }
}

#[test]
fn a_fourth_step_is_refused() {
    let (t, seeds) = (terms(3, 1), Seeds::Fixed("setup"));
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..3).map(|j| start(&t, j, seeds, 0).unwrap()).unzip();
    for round in 1..ROUNDS {
        let replies = relay(&t, round, &sent).unwrap();
        (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
    }
    let replies = relay(&t, ROUNDS, &sent).unwrap();
    assert!(states.remove(0).finish(&replies[0]).is_ok());
    // With three holders no seed is sent, so the empty reply fits the third step.
    assert_eq!(states.remove(0).step(&[]).err(), Some(Abort::Order));
}

/// A buffer that was never filled starts no set-up.
#[test]
fn fresh_bytes_of_zeros_are_refused() {
    let (seeds, [covering, signers]) = (Seeds::Fixed("setup"), pairs());
    let (list, own) = (kems(6, seeds), seeds.get("kem", 2, 0));
    let t = Terms { holders: holders(&list).unwrap(), ..folded(6, 2, 2).0 };
    let keys = deal_on(&t, &covering, &[5; 64], &[1; 64]).unwrap();
    for (at, want) in [(0, None), (63, None), (64, Some(Abort::Order))] {
        let fresh = core::array::from_fn(|i| (i == at) as u8);
        let ends = [
            Setup::new(&t, 2, &list, &own, &fresh),
            Setup::on((&t, &covering), 2, &list, &own, &fresh),
            Setup::beside(&keys[2], &signers, &fresh),
        ];
        assert_eq!(ends.map(|x| x.err()), [want; 3]);
    }
}

/// What a holder of dealt keys sends beside its report, and how it knows a repeat.
#[test]
fn a_holder_answers_its_dealer() {
    let (t, key) = (terms(4, 1), b"the key of a dealer");
    let Origin::Dealt(dealer) = Origin::of(key) else { panic!("a dealer") };
    assert_eq!(dealer, hash::digest("seed-engine/origin", &[key]));
    let keys = deal(&t, &dealer, &[8; 64]).unwrap();
    let sent = keys[2].sent().unwrap();
    let held = Keys::decode(&take(&t, 2, &dealer, &[], &sent).unwrap().encode()).unwrap();
    assert_eq!(*held.receipt().unwrap(), hash::digest("seed-engine/dealt-report", &[&sent]));
    assert!(held.receipt() == keys[2].receipt() && held.receipt() != keys[1].receipt());
    assert!(held.repeats(&sent) && !held.repeats(&keys[1].sent().unwrap()));
    for at in [0, sent.len() / 2, sent.len() - 1] {
        let mut other = sent.to_vec();
        other[at] ^= 1;
        assert!(!held.repeats(&other) && !held.repeats(&sent[..at]));
    }
    let made = run(&mut Meter::new(4), &t, Seeds::Fixed("setup"), 0).unwrap().remove(0).unwrap();
    assert!(made.receipt().is_none() && !made.repeats(&[]) && !made.repeats(&made.encode()));
}

#[test]
fn the_stored_form_comes_back() {
    let keys = deal(&terms(7, 3), &[5; 64], &[8; 64]).unwrap();
    assert!(agree(&keys.iter().collect::<Vec<_>>()));
    let stored = keys[4].encode();
    assert_eq!(stored.len(), keys[4].stored_bytes());
    assert_eq!(Keys::decode(&stored).unwrap().encode(), stored);
    for (at, value) in [(0, 8), (0, 255), (1, 4), (1, 0), (2, 2), (67, 7)] {
        let mut wrong = stored.to_vec();
        wrong[at] = value;
        assert!(Keys::decode(&wrong).is_err());
    }
    assert!(Keys::decode(&stored[1..]).is_err() && Keys::decode(&[]).is_err());
    // A torn form, and a new digest over another name, dealer or salt, or over a mixed origin.
    let last = stored.len() - 64;
    let read = |at: usize, seal: bool| {
        let mut wrong = stored.to_vec();
        wrong[at] ^= 1;
        let end = seed_engine::hash::digest("seed-engine/stored", &[&wrong[..last]]);
        wrong[last..].iter_mut().zip(end).for_each(|(b, x)| *b = if seal { x } else { *b });
        Keys::decode(&wrong).is_ok()
    };
    assert!(!read(140, false) && !read(last - 130, false) && !read(last, false) && read(last - 130, true));
    assert!([70, last - 129, last - 128, last - 1].iter().all(|&at| !read(at, true)));
    assert!(keys[4].digest()[..] == stored[last..] && keys[4].origin() == Origin::Dealt([5; 64]));
    // Keys of a run have no salt, and nothing to send.
    let run = |salt: u8, origin: u8, dealer: u8| {
        let mut b = stored.to_vec();
        b[last - 129..last].fill(0);
        (b[last - 1], b[last - 129], b[last - 128]) = (salt, origin, dealer);
        let end = seed_engine::hash::digest("seed-engine/stored", &[&b[..last]]);
        b[last..].copy_from_slice(&end);
        Keys::decode(&b)
    };
    assert!(run(0, 0, 0).unwrap().sent().is_none() && run(1, 0, 0).is_err());
    assert!(run(0, 0, 5).is_err() && run(0, 2, 0).is_err());
}

#[test]
fn a_holder_forms_a_dealt_name_itself() {
    let t = terms(4, 1);
    let (keys, strange) = (deal(&t, &[5; 64], &[8; 64]).unwrap(), deal(&t, &[6; 64], &[9; 64]).unwrap());
    let sent = keys[2].sent().unwrap();
    assert_eq!(take(&t, 2, &[5; 64], &[strange[2].name], &sent).unwrap().encode(), keys[2].encode());
    // A stranger copies the salt, or the name in its place.
    for copied in [&sent[68..132], &keys[2].name[..]] {
        let mut false_one = strange[2].sent().unwrap();
        false_one[68..132].copy_from_slice(copied);
        let len = false_one.len() - 64;
        false_one.truncate(len);
        seed_engine::hash::end("seed-engine/dealt-string", &mut false_one);
        assert!(take(&t, 2, &[6; 64], &[], &false_one).unwrap().name != keys[2].name);
    }
    let report = seed_engine::keys::Report::of(&keys[2], &[1; 64], &[2; 64], &[3; 5], Origin::Run).encode();
    let parts: [&[u8]; 8] =
        [&[1; 64], &[2; 64], &t.holders, &keys[2].name, &[1], &[5; 64], &[0; 65], &[3; 5]];
    assert_eq!(report, parts.concat());
    // A torn string of the right length.
    let mut torn = sent.to_vec();
    torn[200..].fill(0);
    assert_eq!(take(&t, 2, &[5; 64], &[], &torn).err(), Some(Abort::Malformed));
    let other = Terms { holders: [9; 64], ..t };
    let refused = [
        take(&t, 1, &[5; 64], &[], &sent),
        take(&other, 2, &[5; 64], &[], &sent),
        take(&t, 2, &[5; 64], &[keys[2].name, [0; 64]], &sent),
        take(&t, 2, &[5; 64], &[], &keys[2].encode()),
        Keys::decode(&sent),
    ];
    let why = [Abort::Order, Abort::Order, Abort::Used, Abort::Malformed, Abort::Malformed];
    assert_eq!(refused.map(|r| r.err()), why.map(Some));
}

/// A build reads no store and no dealt string of another version, and two builds finish no set-up together.
#[test]
fn versions_stay_apart() {
    let (t, seeds, [covering, _]) = (terms(3, 1), Seeds::Fixed("setup"), pairs());
    let on = folded(6, 2, 2).0;
    assert_eq!([VERSION, 2, 16].map(|v| as_version(v, || t.encode())[1]), [t.encode()[1], 17, 241]);
    let play = |builds: [u8; 3]| {
        let (mut states, mut sent): (Vec<_>, Vec<_>) =
            (0..3).map(|j| as_version(builds[j], || start(&t, j, seeds, 0).unwrap())).unzip();
        for round in 1..ROUNDS {
            let (replies, all) = (relay(&t, round, &sent).unwrap(), states.into_iter().enumerate());
            (states, sent) = all.map(|(j, s)| as_version(builds[j], || s.step(&replies[j]).unwrap())).unzip();
        }
        let replies = relay(&t, ROUNDS, &sent).unwrap();
        states.into_iter().zip(&replies).map(|(s, r)| s.finish(r)).collect::<Vec<_>>()
    };
    let ends = |builds| play(builds).into_iter().map(|k| k.err()).collect::<Vec<_>>();
    assert_eq!([ends([2; 3]), ends([1, 2, 1])], [[None; 3], [Some(Abort::Test); 3]]);
    for (made, read) in [1, 2, 3, 16].into_iter().flat_map(|a| [1, 2, 3, 16].map(|b| (a, b))) {
        let run = play([made; 3]).remove(0).unwrap();
        let (stored, dealt, covered) = as_version(made, || {
            let dealt = deal(&t, &[5; 64], &[8; 64]).unwrap().remove(2);
            let covered = deal_on(&on, &covering, &[5; 64], &[8; 64]).unwrap().remove(2);
            let forms = |k: Keys| (k.encode(), k.sent().unwrap());
            (run.encode(), forms(dealt), forms(covered))
        });
        let ends = as_version(read, || {
            [
                Keys::decode(&stored),
                Keys::decode(&dealt.0),
                take(&t, 2, &[5; 64], &[], &dealt.1),
                Keys::decode_on(&covering, &covered.0),
                take_on((&on, &covering), 2, &[5; 64], &[], &covered.1),
            ]
        });
        assert_eq!(ends.map(|k| k.err()), [(made != read).then_some(Abort::Malformed); 5], "{made} {read}");
        #[cfg(feature = "sealed")]
        {
            let process = || seed_engine::sealed::Process::new(&[1; 64]);
            let stored = as_version(made, || {
                let keys = Keys::decode(&dealt.0).unwrap();
                seed_engine::sealed::attach(keys, &[3; 32], &mut process()).unwrap().encode()
            });
            let end = as_version(read, || seed_engine::sealed::load(&stored, &mut process())).err();
            assert_eq!(end, (made != read).then_some(Abort::Malformed));
        }
    }
}

#[test]
fn changed_messages_on_families_cause_no_fault() {
    let (t, [covering, signers]) = (folded(6, 2, 2).0, pairs());
    let dealt = seed_engine::keys::deal_on(&t, &covering, &[5; 64], &[1; 64]).unwrap();
    for beside in [false, true] {
        let play = |m: &mut Meter, seeds| {
            let keys =
                if beside { second(m, &dealt, &signers, seeds) } else { first(m, &t, &covering, seeds) }?;
            let (stored, sets): (Vec<_>, _) =
                (keys.iter().flatten().collect(), if beside { signers.sets() } else { covering.sets() });
            let held = |u: &u32| stored.iter().filter_map(|k| k.seed(*u)).collect::<Vec<_>>();
            assert!(agree(&stored) && sets.iter().all(|u| held(u).windows(2).all(|x| x[0] == x[1])));
            keys.into_iter().collect::<Result<Vec<_>, _>>()
        };
        let report = harness::hostile::campaign(|| Meter::new(6), play);
        report.assert_clean();
        assert!(report.borne.iter().all(|x| x.contains("step: 0,") && x.contains("from_party: false")));
    }
}

#[test]
fn changed_messages_cause_no_fault() {
    for t in [terms(5, 2), Terms { slots: 2, ..terms(4, 1) }] {
        let play = |m: &mut Meter, seeds| {
            let keys = run(m, &t, seeds, 0)?;
            let stored: Vec<_> = keys.iter().flatten().collect();
            assert!(agree(&stored) && covers_agree(&stored));
            keys.into_iter().collect::<Result<Vec<_>, _>>()
        };
        let report = harness::hostile::campaign(|| Meter::new(t.n), play);
        report.assert_clean();
        // The first message only names the task, and nobody reads it.
        let first = |line: &String| line.contains("step: 0,") && line.contains("from_party: false");
        assert!(report.borne.iter().all(first));
    }
}
