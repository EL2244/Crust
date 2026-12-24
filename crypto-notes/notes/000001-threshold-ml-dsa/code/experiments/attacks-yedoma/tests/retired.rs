//! What is read later, beside the recorded messages: old stores of a set-up, seeds of ML-KEM keys and lasting keys.
//! Shares are read only where a play says so. The reader rebuilds the seeds of a set-up. Unless a label says otherwise,
//! a pair such as (0, true) gives the count of seeds that it lacks and whether its key signs. A control shows that this
//! route fails, and no more.
mod kit;
mod reader;
use harness::seed::Seeds;
use kit::common::World;
use kit::common::keys::BUILD;
use kit::common::replay::{minus, plus, preimage, put, seal, started};
use kit::*;
use mldsa::{Q, Set::MlDsa65, ring};
use reader::*;
use seed_engine::hash::{self, Key};
use seed_engine::keys::{Keys, Long, Terms, deal, sets, take};
use seed_engine::name::Request;
use seed_engine::program::members;
use seed_engine::rule::{OWN_SALT, SETUP_ECHO};
use seed_engine::sealed::{Process, attach};
use seed_engine::setup::{self, Setup, makers};
use seed_engine::{Abort, Set, wire};
use std::sync::LazyLock;
use yedoma::Party;
use yedoma::ideal::open;
use yedoma::items::New;
use yedoma::keygen::Host;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

fn named(p: &Profile) -> String {
    let form = ["", ", sealed", "", ", lean seals"][p.seals as usize];
    format!("N = {}, f = {}{}{form}", p.n, p.f, if p.slots > 1 { " on slots" } else { "" })
}

fn last(keys: &[Keys], count: usize) -> Vec<&Keys> {
    keys[keys.len() - count..].iter().collect()
}

/// An imported key on these stores.
fn imported(p: &Profile, keys: &[Keys], seeds: Seeds) -> World {
    let known = kit::record(&keys[0].terms, keys[0].origin());
    let shares =
        kit::common::deal(p, (keys, &known), &seeds.get("key", 0, 0), &seeds.get("split", 0, 0)).unwrap();
    World::of(shares, keys.iter().map(started).collect(), seeds)
}

#[test]
fn old_stores_rebuild_a_generated_key() {
    let (least, packed) = (Profile::least, Profile::packed);
    let sealed = [least(1).under(Seals::All), least(2).under(Seals::All), packed(1).under(Seals::Lean)];
    for p in [least(1), least(2), least(4), packed(1), packed(2)].into_iter().chain(sealed) {
        let m = Made::new(&p, 1).1;
        let play = |count| {
            let known = Known::only(&last(&m.keys, count));
            (known.lacks(&m.keys), known.generated(&m))
        };
        report(&format!("generated key, {}: f + 1 stores", named(&p)), play(p.f + 1), (0, true));
        report(&format!("control, generated key, {}: f stores", named(&p)), play(p.f), (1, false));
    }
}

/// The reader runs all holders on the stores that it forms, and needs no recorded reply.
#[test]
fn old_stores_and_the_request_alone() {
    let sealed = Profile::least(1).under(Seals::All);
    for p in [Profile::least(1), Profile::least(2), Profile::least(4), Profile::packed(1), sealed] {
        let m = Made::new(&p, 16).1;
        let play = |count| {
            let (known, request) =
                (Known::only(&last(&m.keys, count)), Request::decode(&m.rec.request).unwrap());
            let mut keys: Vec<_> = (0..p.n).map(|j| known.store(j)).collect();
            let mut host = Host::new(&p, &known.terms, &known.name).unwrap();
            let mut to = host.round(&request.salts.iter().map(|x| x.to_vec()).collect::<Vec<_>>()).unwrap();
            let mut all: Vec<_> = keys.iter_mut().map(|k| begun(&p, k, &[1; 64]).unwrap().0).collect();
            all.iter_mut().for_each(|x| x.leave_out(OWN_SALT));
            while !all[0].waits_for_verdict() {
                let sent: Vec<_> = (0..p.n).map(|j| all[j].step(&keys[j], &to[j]).unwrap()).collect();
                to = host.round(&sent).unwrap();
            }
            let shares: Vec<_> = all.into_iter().zip(&to).map(|(x, r)| x.finish(r).unwrap()).collect();
            let s = open((1 << p.n) - 1, 0, &shares.iter().map(|x| x.opened().0).collect::<Vec<_>>());
            let same = shares.iter().zip(&m.shares).filter(|x| x.0.opened() == x.1.opened()).count();
            (same, signs(&m.group, &s[..1280]))
        };
        report(
            &format!("{}: f + 1 stores and the request: true shares, key", named(&p)),
            play(p.f + 1),
            (p.n, true),
        );
        report(&format!("control, {}: f stores and the request", named(&p)), play(p.f), (0, false));
    }
}

#[test]
fn old_stores_and_one_signature_give_an_imported_key() {
    for p in [Profile::least(1), Profile::least(2), Profile::least(4), Profile::packed(1)] {
        let up = SetUp::new(&p, Seeds::Run(2));
        let mut w = imported(&p, &up.keys, Seeds::Run(2));
        let (rec, sig) = one_signature(&mut w, 30);
        let play = |count| Known::only(&last(&up.keys, count)).signed(w.parties[0].group(), &rec, &sig);
        report(
            &format!("imported key, {}: f + 1 stores, a batch and a signature", named(&p)),
            play(p.f + 1),
            true,
        );
        report(&format!("control, imported key, {}: f stores", named(&p)), play(p.f), false);
    }
}

/// The stores of the last f holders lack one seed. Its maker derives it with the next holder, and sends it to the others.
#[test]
fn f_stores_and_two_seeds_of_ml_kem_keys() {
    let seven = Profile { n: 7, m: 7, t: 7, ..Profile::least(2) };
    let sealed = Profile::least(2).under(Seals::All);
    for p in [Profile::least(1), Profile::least(2), seven, Profile::least(4), Profile::packed(2), sealed] {
        let (up, m) = Made::new(&p, 3);
        let (shown, read): (_, Set) = (Shown::of(&up), ((1 << p.f) - 1) << (p.n - p.f));
        let (maker, next) = makers(p.n, read);
        let others = members(((1 << p.n) - 1) & !read & !(1 << maker));
        let play = |who: &[usize]| {
            let mut known = Known::stores(&shown, &last(&up.keys, p.f));
            known.decapsulate(&shown, &who.iter().map(|&j| (j, up.own[j])).collect::<Vec<_>>());
            (known.lacks(&up.keys), known.generated(&m))
        };
        let all = named(&p);
        report(
            &format!("{all}: f stores, seeds of the maker and the next holder"),
            play(&[maker, next]),
            (0, true),
        );
        if let Some(&other) = others.iter().find(|&&v| v != next) {
            report(
                &format!("{all}: f stores, seeds of the maker and another"),
                play(&[maker, other]),
                (0, true),
            );
        }
        report(&format!("control, {all}: f stores, the seed of the maker"), play(&[maker]), (1, false));
        report(&format!("control, {all}: f stores, all seeds but the maker's"), play(&others), (1, false));
    }
    let p = Profile::least(2);
    let up = SetUp::new(&p, Seeds::Run(4));
    let mut w = imported(&p, &up.keys, Seeds::Run(4));
    let ((rec, sig), shown, (maker, next)) = (one_signature(&mut w, 30), Shown::of(&up), makers(5, 0b11000));
    let play = |who: &[usize]| {
        let mut known = Known::stores(&shown, &last(&up.keys, 2));
        known.decapsulate(&shown, &who.iter().map(|&j| (j, up.own[j])).collect::<Vec<_>>());
        known.signed(w.parties[0].group(), &rec, &sig)
    };
    report("imported key, N = 5: f stores, two seeds, a batch and a signature", play(&[maker, next]), true);
    report("control, imported key: f stores and one seed", play(&[maker]), false);
}

/// What a move does with the ML-KEM keys.
#[derive(Clone, Copy, PartialEq)]
enum Kem {
    Stay,
    Replaced,
    ReplacedAndErased,
}

/// What a later read finds of the first epoch, beside ML-KEM keys.
#[derive(Clone, Copy, PartialEq)]
enum Left {
    Nothing,
    Store,
    Share,
    Items,
}

/// Six hosts hold an imported key with f = 2, and five are online. After a batch and a signature the owner splits the
/// key again on a new set-up among them, and a second batch and signature follow. Two disks are read before the move,
/// and one or two other hosts after it. What a host has erased is not handed to the reader. Items are handed over alone,
/// though a process of the crate holds them beside its share and store. The reader tries four routes: the seeds of the
/// first set-up, those of the second, the shares, and the points of old nonces at host 5, which was not online.
#[test]
fn reads_in_two_epochs() {
    let (p, seeds) = (Profile { n: 6, m: 6, ..Profile::least(2) }, Seeds::Run(15));
    let epoch = |keys: u64, number: u64| {
        let own = (0..6).map(|j| seeds.get("kem", j, keys)).collect();
        let up = SetUp::among(&p, own, (0..6).map(|j| seeds.get("set-up", j, number)).collect(), seeds);
        let known = kit::record(&up.terms, up.keys[0].origin());
        let split = || {
            kit::common::deal(&p, (&up.keys, &known), &seeds.get("key", 0, 0), &seeds.get("split", 0, number))
        };
        let mut w = World::of(split().unwrap(), up.keys.iter().map(started).collect(), Seeds::Run(number));
        let (rec, sig) = one_signature(&mut w, 24);
        (split().unwrap(), up, w, rec, sig)
    };
    let (mut old, new) = (epoch(0, 0), [epoch(0, 1), epoch(1, 1)]);
    let (early, late) = ([0, 1], [5, 3]);
    assert!(late.contains(&makers(6, 0b11).0) && early.contains(&makers(6, 0b101000).0));
    let (g, shown) = (old.2.parties[0].group().clone(), Shown::of(&old.1));
    let first = Known::stores(&shown, &early.map(|j| &old.1.keys[j]));
    let [(digest, one), (_, two)] = early.map(|j| first.nonces(j, &g, &old.3));
    let kept = held(&old.2.parties[5], &digest, &old.3);
    old.2.discard();
    let dropped = held(&old.2.parties[5], &digest, &old.3);
    let play = |late: &[usize], left: Left, kem: Kem| {
        let (new, erased) = (&new[(kem != Kem::Stay) as usize], kem == Kem::ReplacedAndErased);
        let seeds = |up: &SetUp, who: &[usize]| who.iter().map(|&j| (j, up.own[j])).collect::<Vec<_>>();
        let mut back = Known::stores(&shown, &early.map(|j| &old.1.keys[j]));
        late.iter().filter(|_| left == Left::Store).for_each(|&j| back.read(&old.1.keys[j]));
        let found = seeds(if erased { &new.1 } else { &old.1 }, late);
        back.decapsulate(&shown, &[seeds(&old.1, &early), found].concat());
        let later = Shown::of(&new.1);
        let mut ahead = Known::stores(&later, &late.iter().map(|&j| &new.1.keys[j]).collect::<Vec<_>>());
        ahead.decapsulate(&later, &[seeds(&old.1, &early), seeds(&new.1, late)].concat());
        let third = &(if left == Left::Share { &old.0 } else { &new.0 })[late[0]];
        let shares = open(0b11 | 1 << late[0], 0, &[&old.0[0], &old.0[1], third].map(|x| x.opened().0));
        let items = if left == Left::Items && late.contains(&5) { &kept } else { &dropped };
        [
            back.signed(&g, &old.3, &old.4),
            ahead.signed(new.2.parties[0].group(), &new.3, &new.4),
            signs(&g, &shares[..1280]),
            unmasks(&g, 0b100011, &[one.clone(), two.clone(), items.clone()], &old.4),
        ]
    };
    let (all, no, yes) = (Kem::ReplacedAndErased, false, true);
    let rows = [
        ("the old store stays, one read", &late[..1], Left::Store, all, [yes, no, no, no]),
        ("the old share stays, one read", &late[..1], Left::Share, all, [no, no, yes, no]),
        ("old items stay, one read", &late[..1], Left::Items, all, [no, no, no, yes]),
        ("the ML-KEM keys stay, two reads", &late, Left::Nothing, Kem::Stay, [yes, yes, no, no]),
        (
            "they are replaced and not erased, two reads",
            &late,
            Left::Nothing,
            Kem::Replaced,
            [yes, no, no, no],
        ),
        ("control, they stay, one read of the maker", &late[1..], Left::Nothing, Kem::Stay, [no; 4]),
        ("control, all rules, two reads", &late, Left::Nothing, all, [no; 4]),
    ];
    for (what, late, left, kem, end) in rows {
        report(&format!("{what}: by old seeds, new seeds, shares, items"), play(late, left, kem), end);
    }
}

/// The seed of holder 0 was read before a set-up among five. The reader plays this line by the steps of Algorithm 6,
/// beside the cheaters 3 and 4.
#[test]
fn a_read_seed_plays_its_line_in_a_later_set_up() {
    let (p, seeds, set) = (Profile::least(2), Seeds::Run(17), kem::Set::MlKem1024);
    let read = seeds.get("kem", 0, 0);
    let play = |replaced: bool| {
        let own: Vec<[u8; 64]> = (0..5).map(|j| seeds.get("kem", j, (replaced && j == 0) as u64)).collect();
        let kems: Vec<_> = own.iter().map(setup::kem_key).collect();
        let terms = Terms { holders: setup::holders(&kems).unwrap(), ..kit::common::terms(&p, Long::Aes) };
        let start = |j| Setup::new(&terms, j, &kems, &own[j], &seeds.get("set-up", j, 0)).unwrap();
        let (mut others, mut sent): (Vec<_>, Vec<_>) = (1..5).map(start).unzip();
        let mut round = |r: usize, message: Vec<u8>, others: &mut Vec<Setup>| {
            let mut to = setup::relay(&terms, r, &[vec![message], sent.clone()].concat()).unwrap();
            if r < setup::ROUNDS {
                (*others, sent) = others.drain(..).zip(&to[1..]).map(|(x, b)| x.step(b).unwrap()).unzip();
                to.truncate(1);
            }
            to
        };
        let salts = round(1, vec![1; 64], &mut others).remove(0);
        let name = hash::digest("seed-engine/setup-name", &[&terms.encode(), &kems.concat(), &salts]);
        let mine: Vec<_> = (1..5).map(|l| kem::encapsulate(set, &kems[l], &[l as u8; 32]).unwrap()).collect();
        let theirs = round(2, mine.iter().flat_map(|x| x.0.clone()).collect(), &mut others).remove(0);
        let stream = |l: usize, label: &str, part: &[u8]| {
            let (got, mut pair) =
                (kem::decapsulate(set, &read, &theirs[1568 * (l - 1)..1568 * l]).unwrap(), [0; 32]);
            let input: [&[u8]; 4] = [&name, &[0, l as u8], &mine[l - 1].1[..], &got[..]];
            hash::oracle("seed-engine/setup-pair", &input).squeeze(&mut pair);
            hash::prf(&pair, label, &[&name, &[0, l as u8], part])
        };
        let next = |s: &mut mldsa::Stream, x: &[u8]| -> Key {
            let mut key = [0; 32];
            s.squeeze(&mut key);
            core::array::from_fn(|i| key[i] ^ x[i])
        };
        let mut known = Known { terms, name, sealed: false, pairs: [].into(), seeds: [].into() };
        let by = |m: usize, v: usize| {
            sets(5, 2, 1 << m | 1 << v)
                .into_iter()
                .filter(move |&u| makers(5, u).0 == m && makers(5, u).1 != v)
        };
        for (u, (m, x)) in sets(5, 2, 1).into_iter().map(|u| (u, makers(5, u))).filter(|x| x.1.0 * x.1.1 == 0)
        {
            known
                .seeds
                .insert(u, next(&mut stream(m + x, "seed-engine/setup-key", &u.to_le_bytes()), &[0; 32]));
        }
        let mut padded = Vec::new();
        for v in 1..5 {
            let mut pads = stream(v, "seed-engine/setup-send", &[0, v as u8]);
            padded.extend(by(0, v).flat_map(|u| next(&mut pads, &known.seeds[&u])));
        }
        let (got, mut at) = (round(3, padded, &mut others).remove(0), 0);
        for m in 1..5 {
            let mut pads = stream(m, "seed-engine/setup-send", &[m as u8, 0]);
            for u in by(m, 0) {
                known.seeds.insert(u, next(&mut pads, &got[at..]));
                at += 32;
            }
        }
        let mac = |l: usize| {
            let one =
                |u: Set| hash::digest("seed-engine/setup-seed", &[&known.seeds[&u], &name, &u.to_le_bytes()]);
            let all: Vec<_> = sets(5, 2, 1 | 1 << l).into_iter().flat_map(one).collect();
            let both = hash::digest("seed-engine/setup-both", &[&all]);
            next(&mut stream(l, "seed-engine/setup-echo", &[&[0, l as u8], &both[..]].concat()), &[0; 32])
        };
        let to = round(4, (1..5).flat_map(mac).collect(), &mut others);
        let ends: Vec<_> = others.into_iter().zip(&to[1..]).filter_map(|(x, b)| x.finish(b).ok()).collect();
        ends.iter().skip(2).for_each(|k| known.read(k));
        (ends.len(), (ends.len() == 4).then(|| known.lacks(&ends)))
    };
    report("a read seed: others that store, seeds that the reader lacks", play(false), (4, Some(0)));
    report("control: the key of this line was replaced", play(true), (0, None));
}

/// With no store, the seeds that the missing holder has made stay unknown, and among three also the one that it derives.
#[test]
fn seeds_of_ml_kem_keys_alone() {
    let from = |up: &SetUp, without: usize| {
        let (shown, n) = (Shown::of(up), up.terms.n);
        let mut known = Known::stores(&shown, &[]);
        known.decapsulate(
            &shown,
            &(0..n).filter(|&j| j != without).map(|j| (j, up.own[j])).collect::<Vec<_>>(),
        );
        known
    };
    for (p, least) in
        [(Profile::least(1), 2), (Profile::least(2), 2), (Profile::packed(2), 3), (Profile::least(3), 5)]
    {
        let (up, m) = Made::new(&p, 5);
        let play = |known: Known| (known.lacks(&up.keys), known.generated(&m));
        report(&format!("{}: all N seeds", named(&p)), play(from(&up, p.n)), (0, true));
        let fewer: Vec<_> = (0..p.n).map(|j| play(from(&up, j))).collect();
        let best = (fewer.iter().map(|x| x.0).min().unwrap(), fewer.iter().any(|x| x.1));
        report(&format!("control, {}: the best choice of N - 1 seeds", named(&p)), best, (least, false));
    }
    let sizes =
        (3..=10).flat_map(|n| (1..=(n - 1) / 2).map(move |f| Profile { n, m: n, t: n, ..Profile::least(f) }));
    let mut ends = [0; 3];
    for p in sizes {
        let up = SetUp::new(&p, Seeds::Run(5));
        let whole = |without| from(&up, without).lacks(&up.keys) == 0;
        ends = [ends[0] + 1, ends[1] + whole(p.n) as usize, ends[2] + (0..p.n).any(whole) as usize];
    }
    report("sizes with 3 to 10 holders; all seeds from N; from some N - 1", ends, [20, 20, 0]);
}

/// The secret of the encapsulation from j to l on these coins, if it gives the recorded ciphertext.
fn again(shown: &Shown, (j, l): (usize, usize), secrets: &[&[u8]]) -> Option<Key> {
    let (mut coins, ends) = ([0; 32], [j as u8, l as u8]);
    hash::oracle("seed-engine/setup-coins", &[secrets, &[&shown.name, &ends]].concat()).squeeze(&mut coins);
    let (ciphertext, secret) = kem::encapsulate(kem::Set::MlKem1024, &shown.kems[l], &coins)?;
    (ciphertext == shown.ciphertext(j, l)).then_some(*secret)
}

/// The 64 bytes of the set-up came from a known source.
#[test]
fn seeds_of_ml_kem_keys_and_known_bytes() {
    for p in [Profile::least(1), Profile::least(2), Profile::least(4)] {
        let (up, m) = Made::new(&p, 6);
        let shown = Shown::of(&up);
        let play = |count: usize, bytes: bool| {
            let secret = |j: usize, l: usize| match (j < count, l < count) {
                (_, true) => {
                    Some(*kem::decapsulate(kem::Set::MlKem1024, &up.own[l], shown.ciphertext(j, l))?)
                }
                (true, _) => {
                    again(&shown, (j, l), &[&up.own[j], if bytes { &up.fresh[j] } else { &[0; 64] }])
                }
                _ => None,
            };
            let mut known = Known::stores(&shown, &[]);
            known.open(&shown, &secret);
            (known.lacks(&up.keys) == 0, known.generated(&m))
        };
        report(
            &format!("{}: f + 1 seeds and the bytes give all seeds, key", named(&p)),
            play(p.f + 1, true),
            (true, true),
        );
        report(&format!("control, {}: f seeds and the bytes", named(&p)), play(p.f, true), (false, false));
        report(&format!("control, {}: f + 1 seeds", named(&p)), play(p.f + 1, false), (false, false));
    }
}

/// The reader runs a set-up of holder j on the recorded replies, with no test of salt and echo.
fn replayed(shown: &Shown, j: usize, start: Result<(Setup, Vec<u8>), Abort>) -> Option<Keys> {
    let mut own = start.ok()?.0.without(OWN_SALT | SETUP_ECHO);
    let reply = |r: usize| setup::relay(&shown.terms, r, &shown.sent[r - 1]).unwrap().remove(j);
    for r in 1..setup::ROUNDS {
        own = own.step(&reply(r)).ok()?.0;
    }
    own.finish(&reply(setup::ROUNDS)).ok()
}

fn true_pairs(a: &Keys, b: &Keys) -> usize {
    (0..a.terms.n).filter(|&l| l != a.me && a.pair_key(l) == b.pair_key(l)).count()
}

/// In the sealed form the 64 bytes may be known. The build is public, and the set-up was the first act of its process.
#[test]
fn a_seed_and_the_lasting_key_rebuild_a_sealed_store() {
    let p = Profile::least(2).under(Seals::All);
    let (up, m) = Made::new(&p, 7);
    let shown = Shown::of(&up);
    let rebuilt = |j: usize, lasting: &Key, fresh: &[u8; 64]| {
        let process = &mut Process::new(&BUILD);
        let start = Setup::sealed(&shown.terms, j, &shown.kems, &up.own[j], (lasting, process), fresh);
        replayed(&shown, j, start).unwrap()
    };
    let play = |lasting, fresh| {
        let keys = rebuilt(0, lasting, fresh);
        (true_pairs(&keys, &up.keys[0]), keys.encode() == up.keys[0].encode())
    };
    report(
        "sealed, N = 5: seed, lasting key and bytes: pair keys, store",
        play(&up.lasting[0], &up.fresh[0]),
        (4, true),
    );
    report("control, sealed store: seed and bytes", play(&[1; 32], &up.fresh[0]), (0, false));
    report("control, sealed store: seed and lasting key", play(&up.lasting[0], &[1; 64]), (0, false));
    let (mut drawn, terms) = ([0; 64], shown.terms.encode());
    let input: [&[u8]; 5] = [&[0], &terms, &BUILD, &[0; 4], &up.fresh[0]];
    hash::prf(&up.lasting[0], "seed-engine/sealed-setup", &input).squeeze(&mut drawn);
    let formed = [&up.own[0], &[0; 64]].map(|d| again(&shown, (0, 1), &[d, &drawn]).is_some());
    report(
        "control: lasting key and bytes form a ciphertext with the seed, without it",
        formed,
        [true, false],
    );
    let stores: Vec<_> = (0..3).map(|j| rebuilt(j, &up.lasting[j], &up.fresh[j])).collect();
    let key = |count| Known::only(&last(&stores, count)).generated(&m);
    report("sealed, N = 5: the same at f + 1 holders, and at f: key", [key(3), key(2)], [true, false]);
}

/// The calls of the engine for own keys and for private values of key generation, which Yedoma does not use. Holder 0
/// makes two keys on a first set-up and one on a second. Its lasting key, or the key that its first store keeps, is
/// read once. The play counts the values and the own keys that the reader forms by section 12, among three names. An
/// own key also hashes the share, and a kept key serves one set-up.
#[test]
fn the_lasting_key_gives_private_values() {
    let (p, seeds) = (Profile::least(1).under(Seals::All), Seeds::Run(8));
    let own = || (0..3).map(|j| seeds.get("kem", j, 0)).collect();
    let up =
        [0, 1].map(|k| SetUp::among(&p, own(), (0..3).map(|j| seeds.get("set-up", j, k)).collect(), seeds));
    let made = [0, 0, 1].into_iter().zip(0..).map(|(u, k)| Made::on(&p, &up[u].keys, Seeds::Run(k)));
    let made: Vec<_> = made.collect();
    let play = |kept: &dyn Fn(&[u8; 64]) -> Key, shares: bool| {
        let one = |m: &Made| {
            let (keys, rid, mut value) =
                (&m.keys[0], Request::decode(&m.rec.request).unwrap().name(&[]), [0; 32]);
            let (key, share) = (kept(&keys.name), hash::digest("share", &[&m.shares[0].encode()]));
            keys.private(&rid, b"place", &mut value).unwrap();
            let read = if shares { share } else { hash::digest("share", &[&m.group.encode()]) };
            [
                hash::short(&key, "seed-engine/private", &[&[0], &keys.name, &rid, b"place"]) == value,
                hash::short(&key, "seed-engine/own", &[&[0], &keys.name, &read])
                    == *keys.own(&share).unwrap(),
            ]
        };
        let all: Vec<_> = made.iter().map(one).collect();
        [0, 1].map(|i| all.iter().filter(|x| x[i]).count())
    };
    let under =
        |lasting: Key| move |name: &[u8; 64]| hash::short(&lasting, "seed-engine/kept", &[&[0], name]);
    let stored = up[0].keys[0].encode();
    let kept: Key = stored[stored.len() - 32 - 64 * 3..][..32].try_into().unwrap();
    report("the lasting key: private values, own keys", play(&under(up[0].lasting[0]), false), [3, 0]);
    report("the lasting key and the shares", play(&under(up[0].lasting[0]), true), [3, 3]);
    report("the kept key of the first store and the shares", play(&|_| kept, true), [2, 2]);
    report("control: the lasting key of another holder", play(&under(up[0].lasting[1]), true), [0, 0]);
}

/// A further service on each host decapsulates any ciphertext under a key of the host, and shows the secret.
#[test]
fn a_second_use_of_the_ml_kem_keys() {
    let p = Profile::least(2);
    let (up, m) = Made::new(&p, 9);
    let shown = Shown::of(&up);
    let play = |shared: bool, hosts: Set, stores: usize| {
        let key = |j: usize| if shared { up.own[j] } else { Seeds::Run(9).get("service", j, 0) };
        let service =
            |j: usize, ciphertext: &[u8]| kem::decapsulate(kem::Set::MlKem1024, &key(j), ciphertext);
        let secret = |j, l| Some(*service(l, shown.ciphertext(j, l)).filter(|_| hosts >> l & 1 == 1)?);
        let mut known = Known::stores(&shown, &last(&up.keys, stores));
        known.open(&shown, &secret);
        let pairs = known.pairs.iter().filter(|(x, key)| up.keys[x.0].pair_key(x.1) == **key).count();
        (pairs, known.lacks(&up.keys), known.generated(&m))
    };
    let (maker, next) = makers(5, 0b11000);
    let two = 1 << maker | 1 << next;
    report("service at all five hosts: pair keys, missing seeds, key", play(true, 31, 0), (10, 0, true));
    report("control, five hosts: the service has keys of its own", play(false, 31, 0), (0, 10, false));
    report("service at two hosts, beside f cheaters", play(true, two, 2), (8, 0, true));
    report("control, two hosts: the service has keys of its own", play(false, two, 2), (7, 1, false));
}

static DEALER: LazyLock<[u8; 64]> = LazyLock::new(|| kit::dealer(0));

/// The holders take the strings of a dealer, and seal them under a sealed profile.
fn dealt(p: &Profile, bytes: &[u8; 64], seeds: Seeds) -> Vec<Keys> {
    let kems: Vec<_> = (0..p.n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect();
    let terms = kit::terms_for(p, &kems);
    let taken = |k: &Keys| {
        let keys = take(&terms, k.me, &DEALER, &[], &k.sent().unwrap()).unwrap();
        let lasting = seeds.get("lasting", k.me, 0);
        if p.sealed() { attach(keys, &lasting, &mut Process::new(&BUILD)).unwrap() } else { keys }
    };
    deal(&terms, &DEALER, bytes).unwrap().iter().map(taken).collect()
}

/// Whoever knows the 64 bytes of a dealer: the dealer itself, or a reader or supplier of its source. Nobody else is
/// corrupt.
#[test]
fn the_bytes_of_a_dealer_give_each_key() {
    let (bytes, seeds) = (Seeds::Run(10).get("deal", 0, 0), Seeds::Run(10));
    let known = |keys: &[Keys], bytes: &[u8; 64]| {
        let all = deal(&keys[0].terms, &DEALER, bytes).unwrap();
        let (name, sealed) = (keys[0].name, keys[0].sealed());
        Known { name, sealed, ..Known::only(&all.iter().collect::<Vec<_>>()) }
    };
    for p in [Profile::least(1), Profile::least(2), Profile::least(2).under(Seals::All)] {
        let m = Made::on(&p, &dealt(&p, &bytes, seeds), seeds);
        let play = |bytes| (known(&m.keys, bytes).lacks(&m.keys) == 0, known(&m.keys, bytes).generated(&m));
        report(
            &format!("{}: all seeds, and a generated key from its record", named(&p)),
            play(&bytes),
            (true, true),
        );
        report(
            &format!("control, generated key, {}: other bytes", named(&p)),
            play(&[1; 64]),
            (false, false),
        );
    }
    for p in [Profile::least(1), Profile::least(2)] {
        let keys = dealt(&p, &bytes, seeds);
        let mut w = imported(&p, &keys, seeds);
        let (rec, sig) = one_signature(&mut w, 30);
        let play = |bytes| known(&keys, bytes).signed(w.parties[0].group(), &rec, &sig);
        report(&format!("{}: an imported key from a batch and a signature", named(&p)), play(&bytes), true);
        report(&format!("control, imported key, {}: other bytes", named(&p)), play(&[1; 64]), false);
    }
}

/// The adversary supplies the 64 bytes of a set-up at some holders, and tries coins that hash these bytes alone.
#[test]
fn supplied_bytes_at_two_holders() {
    for p in [Profile::least(2), Profile::least(2).under(Seals::All)] {
        let (up, m) = Made::new(&p, 11);
        let (shown, (maker, next)) = (Shown::of(&up), makers(5, 0b11000));
        let play = |supplied: Set, stores: usize| {
            let secret = |j, l| again(&shown, (j, l), &[&up.fresh[j]]).filter(|_| supplied >> j & 1 == 1);
            let mut known = Known::stores(&shown, &last(&up.keys, stores));
            known.open(&shown, &secret);
            (known.lacks(&up.keys), known.generated(&m))
        };
        let (all, two) = (named(&p), 1 << maker | 1 << next);
        report(
            &format!("{all}: f cheaters, bytes at the maker and the next holder"),
            play(two, 2),
            (1, false),
        );
        report(&format!("{all}: f cheaters, bytes at the maker"), play(1 << maker, 2), (1, false));
        report(&format!("{all}: no cheater, bytes at these two"), play(two, 0), (10, false));
        report(&format!("{all}: no cheater, bytes at all five"), play(31, 0), (10, false));
    }
}

/// The source of a holder gave the seed of its ML-KEM key and then the bytes of the set-up. It restarts on its first
/// state, and the coordinator asks twice for a salt, which needs no approval.
#[test]
fn a_source_that_restarts_on_its_old_state() {
    for p in [Profile::least(1), Profile::least(2), Profile::least(4)] {
        let (up, m) = Made::new(&p, 12);
        let shown = Shown::of(&up);
        let store = |j: usize| {
            let mut process = m.party(j);
            let mut salt = |x| <[u8; 64]>::try_from(process.salt(x, &[]).unwrap()).unwrap();
            let (first, second) = (salt(&up.own[j]), salt(&up.fresh[j]));
            replayed(&shown, j, Setup::new(&shown.terms, j, &shown.kems, &first, &second))
        };
        let play = |hit: usize, cheaters: usize| {
            let stores: Vec<_> = (0..hit).filter_map(store).collect();
            let whole = stores.iter().filter(|k| k.encode() == up.keys[k.me].encode()).count();
            let mut known = Known::stores(&shown, &last(&up.keys, cheaters));
            stores.iter().for_each(|k| known.read(k));
            (whole, known.generated(&m))
        };
        let all = named(&p);
        report(&format!("{all}: one restart beside f cheaters: stores shown, key"), play(1, p.f), (0, false));
        report(&format!("{all}: f + 1 restarts, no cheater"), play(p.f + 1, 0), (0, false));
        report(&format!("{all}: f restarts, no cheater"), play(p.f, 0), (0, false));
    }
}

/// A process starts on a disk from before a deal or a batch.
#[test]
fn a_start_on_a_restored_disk() {
    let p = Profile::least(1);
    let all = deal(&kit::common::terms(&p, Long::Aes), &DEALER, &[4; 64]).unwrap();
    let (string, mut names) = (all[0].sent().unwrap(), Vec::new());
    let old = names.clone();
    let taken = |names: &[[u8; 64]]| take(&all[0].terms, 0, &DEALER, names, &string);
    names.push(taken(&names).unwrap().name);
    let late = |names: &[[u8; 64]]| taken(names).map(|k| k.encode() == all[0].encode());
    report(
        "the string of a deal comes again: on the old list of names it gives the keys",
        late(&old),
        Ok(true),
    );
    report("control: on the list as it stands", late(&names), Err(Abort::Used));
    let m = Made::new(&p, 13).1;
    let mut w = m.world(0);
    let d = Done::new(&mut w, &order(8, 2, New { turn: 0, slot: 0 }, 0), 0);
    let state = |x: &Party| (x.joined(), x.held().iter().sum::<usize>() > 0);
    let both = [state(&w.parties[0]), state(&m.party(0))];
    report("batches and attempts joined, items held: before, after", both, [([1, 8], true), ([0, 0], false)]);
    let joins = |bytes: &[u8; 64]| {
        let mut process = m.party(0);
        process.salt(bytes, &[]).unwrap();
        process.join(&d.rec.request).map(drop)
    };
    let ends = [joins(&[1; 64]), joins(&d.rec.fresh[0])];
    report("the recorded request on new bytes, on repeated bytes", ends, [Err(Abort::Order), Ok(())]);
}

/// Key generation with nobody corrupt. The salts of the copied holders repeat once, and their processes take a false
/// rho and send the next round. The stores of other holders are read later. The rest are good and never read, and only
/// their recorded tags are at hand. It gives the true entries of A' s_1 + s_2, the entries of the pieces whose senders
/// are all copied or read, and whether the key signs, which takes all 1,536.
fn later_fall(m: &Made, copied: Set, read: Set) -> (usize, usize, bool) {
    let ((plan, l), rho) = (m.host.layout(), [7; 32]);
    let place = plan.place_of_public(l.rho);
    let last = plan.round(place) + 1;
    let mut replies = m.rec.replies[..last].to_vec();
    put(plan, &mut replies[last - 1], place, &rho);
    let (mut sent, mut view) = (m.rec.sent[last].clone(), [0; 64]);
    for j in members(copied).into_iter().chain(members(read)) {
        let mut keys = started(&m.keys[j]);
        let old = copied >> j & 1 == 1;
        let mut own = begun(&m.p, &mut keys, if old { &m.rec.fresh[j] } else { &[1; 64] }).unwrap().0;
        own.leave_out(if old { 0 } else { OWN_SALT });
        own.step(&keys, &m.rec.request).unwrap();
        replies.iter().for_each(|r| (sent[j], view) = stepped(&mut own, &keys, &r[j]).unwrap());
    }
    let (mut t, mut tried) = (Vec::new(), 0);
    for &(w, public) in &l.t {
        let (place, mut sum) = (plan.place_of_public(public), vec![0; plan.count(w)]);
        let senders = plan.places(last).iter().find(|x| x.0 == place).unwrap().1;
        tried += if senders & !(copied | read) == 0 { sum.len() } else { 0 };
        for j in members(senders).into_iter().filter(|_| senders & !(copied | read) == 0) {
            let mut message = sent[j].clone();
            seal(plan, last, &view, j, &sent, &mut message);
            // A seal that stays shut leaves noise, also in the bits after the last value.
            let part = &mut message[plan.sent_at(place, j)];
            part[part.len() - 1] &= 255 >> (8 * part.len() - 23 * sum.len());
            let terms = wire::take_values(part, sum.len(), 23).unwrap();
            sum = plus(&sum, &terms.iter().map(|x| x % Q).collect::<Vec<_>>());
        }
        t.extend(sum);
    }
    let (mut gap, other) = (m.group.a.clone(), mldsa::sample::expand_a(MlDsa65, &rho));
    (0..30).for_each(|i| ring::sub_assign(&mut gap.rows[i / 5][i % 5], &other.rows[i / 5][i % 5]));
    let got = preimage(&gap, &minus(m.group.t.as_flattened(), &t)).is_some_and(|s| signs(&m.group, &s));
    let (key, mut truth) = (m.secret(), [[0; 256]; 6]);
    other.times(&key.s1[..5], &mut truth);
    let truth = plus(truth.as_flattened(), key.s2[..6].as_flattened());
    (t.iter().zip(truth).filter(|x| *x.0 == x.1).count(), tried, got)
}

/// On the plain form the pieces of the controls open, so it is the seal that shuts them.
#[test]
fn a_later_read_of_the_good_guards() {
    let (least, packed) = (Profile::least, Profile::packed);
    let all = [
        (least(1), 1, [512, 512]),
        (least(2), 1, [614, 614]),
        (least(2), 2, [614, 307]),
        (packed(1), 1, [768; 2]),
    ];
    for (p, c, tried) in all {
        let (m, plain) = (Made::new(&p.under(Seals::All), 14).1, Made::new(&p, 14).1);
        let (copied, name): (Set, _) = ((1 << (p.n - c)) - 1, format!("{}, c = {c}", named(&m.p)));
        let read = ((1 << p.n) - 1) & !copied;
        report(
            &format!("{name}: N - c copies and c later reads"),
            later_fall(&m, copied, read),
            (1536, 1536, true),
        );
        for (what, sets, tried) in
            [("one copy fewer", (copied & !1, read), tried[0]), ("no read", (copied, 0), tried[1])]
        {
            let open = [&m, &plain].map(|x| later_fall(x, sets.0, sets.1)).map(|x| (x.0, x.1));
            report(&format!("control, {name}, {what}: sealed, plain"), open, [(0, tried), (tried, tried)]);
        }
    }
}
