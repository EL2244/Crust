//! The dealer's seed and noise, and slips in its hand-out (sections 5 and 11 of specs/glaze.md). Keys, shares and the
//! key check are those of the crates. The hand-out is a model, with ML-KEM and a stream under each seal and handing.
use attacks_glaze::honest::spec;
use attacks_glaze::sources_uses::yes;
use attacks_glaze::{forges, report};
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::key::{Rest, design};
use glaze::params::{Format, derive, row};
use harness::seed::fixed;
use kem::Set::MlKem768;
use mldsa::keccak::Xof;
use rime_wider::big;

type Vector = Vec<[i64; 256]>;

/// A public key, and number, set and scaled share of each entry, with the scale.
struct Deal {
    pk: Vec<u8>,
    entries: Vec<(usize, u64, Vector)>,
    scale: i64,
}

const FIRST: u64 = 0b001_1111;
const SECOND: u64 = 0b011_1110;

fn asked(sets: &[u64]) -> Vec<(u16, u64)> {
    sets.iter().flat_map(|&s| (0..20).filter(move |i| s >> i & 1 == 1).map(move |i| (i + 1, s))).collect()
}

/// The deal for large keys, on eight threads.
fn large(t: usize, n: usize, seed: u64, sets: &[u64]) -> big::Dealt {
    let (spec, seed, asked) =
        (spec(&row(t, n).unwrap()).unwrap(), fixed("attacks-glaze/deal", seed), asked(sets));
    let parts = std::thread::scope(|s| {
        let one = |from| big::partial(&spec, &seed, &asked, from, 8).unwrap();
        Vec::from_iter((0..8).map(|from| s.spawn(move || one(from))))
            .into_iter()
            .map(|x| x.join().unwrap())
            .collect()
    });
    big::finish(&spec, &seed, &asked, parts).unwrap()
}

fn key_of(dealt: &big::Dealt) -> Vec<u8> {
    Public::from_parts(Format::MlDsa65, dealt.rho, &dealt.t1, &dealt.t0).pk
}

fn five_of_seven(seed: u64, sets: &[u64]) -> Deal {
    let dealt = large(5, 7, seed, sets);
    let entries = dealt.rests.iter().map(|r| (r.0 as usize - 1, r.1, r.2.clone())).collect();
    Deal { pk: key_of(&dealt), entries, scale: dealt.rests[0].4 }
}

fn eight_of_eight(seed: u64) -> Deal {
    let params = glaze_proof::Params::level192();
    let (g, keys) =
        glaze::dealer::deal_for(row(8, 8).unwrap(), params, &fixed("attacks-glaze/deal", seed)).unwrap();
    Deal {
        pk: g.public().pk.clone(),
        entries: keys.iter().map(|k| (k.id, 255, k.share.clone())).collect(),
        scale: 1,
    }
}

/// Whether the sum of these shares over the scale signs under the key.
fn signs<'a>(pk: &[u8], scale: i64, shares: impl Iterator<Item = &'a Vector>) -> bool {
    let mut sum = [[0; 256]; 5];
    shares.for_each(|x| sum.as_flattened_mut().iter_mut().zip(x.as_flattened()).for_each(|(s, x)| *s += x));
    forges(pk, &sum.map(|p| p.map(|x| x / scale)))
}

#[test]
fn a_seed_that_repeats_or_shows() {
    type Dealer = fn(u64) -> Deal;
    let deals: [(&str, Dealer); 2] = [("8 of 8", eight_of_eight), ("5 of 7", |s| five_of_seven(s, &[FIRST]))];
    for (name, deal) in deals {
        let first = deal(0);
        for (seed, kind, due) in [(0, "the same seed", "yes"), (1, "a new seed", "no")] {
            // The adversary corrupts three parties of the first group, and those at the other numbers in the second.
            let second = deal(seed);
            let shares = || first.entries[..3].iter().chain(&second.entries[3..]).map(|e| &e.2);
            let forged = [&first, &second].iter().any(|d| signs(&d.pk, d.scale, shares()));
            let outcome = format!("one key {}, forgery {}", yes(first.pk == second.pk), yes(forged));
            report(
                &format!("{name}, a second group on {kind}"),
                &outcome,
                &format!("one key {due}, forgery {due}"),
            );
            let forged = signs(&first.pk, first.scale, second.entries.iter().map(|e| &e.2));
            report(&format!("{name}, a reader deals again on {kind}, forgery"), yes(forged), due);
        }
    }
}

/// The noise that the dealer draws for u_0, from its stream under the spec and the seed (specs/rime-wider.md).
fn noise(spec: &big::Spec, seed: u64) -> Vector {
    let mut x = Xof::labelled(b"rime-wider/big-spec").with(&[spec.set]);
    x = x.with(&spec.t.to_le_bytes()).with(&spec.n.to_le_bytes());
    let r = spec.recentre.unwrap();
    for v in [&spec.rho2[..], &[spec.alpha], &spec.noise, &[r]].concat() {
        x = x.with(&v.0.to_le_bytes()).with(&v.1.to_le_bytes());
    }
    let seed: [u8; 64] = fixed("attacks-glaze/deal", seed);
    let key = Xof::labelled(b"rime-wider/big-streams").with(&seed).with(&x.digest64()).digest64();
    let m = u64::from(spec.n - spec.t + 1);
    let [one, two] =
        spec.rho2.map(|v| (m * ((r.0 * v.0 * 65_536 + m * r.1 * v.1 / 2) / (m * r.1 * v.1)), 65_536));
    let shape = gauss::Shape::new(one, two, 5, 6);
    let (mut blocks, mut out) = (vec![[0; 136]; shape.blocks()], [[0; 256]; 11]);
    Xof::labelled(b"rime-wider/big")
        .with(&key)
        .with(b"recentre")
        .with(&[0; 8])
        .finish()
        .squeeze(blocks.as_flattened_mut());
    let (first, second) = out.split_at_mut(5);
    assert!(shape.sample(&blocks, first, second));
    out.iter().map(|p| p.map(i64::from)).collect()
}

#[test]
fn the_noise_of_a_recentred_key() {
    let (spec, pk) = (spec(&row(13, 19).unwrap()).unwrap(), key_of(&large(13, 19, 0, &[])));
    for (seed, name, due) in [(0, "this deal", "yes"), (1, "another deal", "no")] {
        report(
            &format!("13 of 19, minus the noise of {name} signs"),
            yes(signs(&pk, -1, [noise(&spec, seed)].iter())),
            due,
        );
    }
}

/// A key with no list of rows serves one set, and its seed serves again for a deal with all 21 sets. A dealer drops
/// this deal if a rest fails, and the judge counts these verdicts. A list of rows hashes its sets into the seed.
#[test]
fn a_repeat_with_more_sets_shows_a_verdict() {
    let (row, all) = (row(5, 7).unwrap(), Vec::from_iter((0u64..128).filter(|s| s.count_ones() == 5)));
    let passes = |r: &big::Rest| design(&row, &derive(&row), &Rest { x: r.3.clone(), scale: r.4 }).is_ok();
    let verdict = |seed| {
        let (live, again) = (large(5, 7, seed, &all[..1]), large(5, 7, seed, &all));
        assert!(key_of(&live) == key_of(&again) && live.rests[..] == again.rests[..5]);
        live.rests.iter().all(passes).then(|| again.rests.iter().all(passes))
    };
    let verdicts: Vec<bool> = std::thread::scope(|s| {
        let runs = Vec::from_iter(
            (0..8).map(|t| s.spawn(move || Vec::from_iter((0..25).filter_map(|i| verdict(25 * t + i))))),
        );
        runs.into_iter().flat_map(|x| x.join().unwrap()).collect()
    });
    let outcome =
        format!("{} of {} keys in use fail", verdicts.iter().filter(|x| !**x).count(), verdicts.len());
    report("5 of 7 with no list, the second deal on one seed", &outcome, "1 of 200 keys in use fail");
    let listed = |sets: &[u32]| {
        let (mut seed, class) = ([0; 64], glaze::list::row(1).unwrap());
        glaze::list::List::new(&class, &[1], sets).unwrap().seed(&[1; 32], &mut seed);
        key_of(&big::deal(&spec(&class).unwrap(), &seed, &[]).unwrap())
    };
    report("5 of 7 with a list, the second deal gives the same key", yes(listed(&[31]) == listed(&[])), "no");
}

/// An entry under an encapsulation key.
fn seal(ek: &[u8], coins: &[u8; 32], entry: &(usize, u64, Vector)) -> Vec<u8> {
    let (ct, secret) = kem::encapsulate(MlKem768, ek, coins).unwrap();
    let words = [entry.0 as i64, entry.1 as i64].into_iter().chain(entry.2.as_flattened().iter().copied());
    let mut d = Draw::new("seal", &[&secret[..]]);
    let hidden = Vec::from_iter(words.flat_map(|x| (x as u64 ^ d.u64()).to_le_bytes()));
    let tag = Draw::new("tag", &[&secret[..], &hidden]).key();
    [&ct[..], &hidden, &tag].concat()
}

fn open(seed: &[u8; 64], sealed: &[u8]) -> Option<(usize, u64, Vector)> {
    let (ct, rest) = sealed.split_at(1088);
    let (secret, (hidden, tag)) = (kem::decapsulate(MlKem768, seed, ct)?, rest.split_at(rest.len() - 32));
    (Draw::new("tag", &[&secret[..], hidden]).key() == tag).then_some(())?;
    let mut d = Draw::new("seal", &[&secret[..]]);
    let words =
        Vec::from_iter(hidden.as_chunks().0.iter().map(|&x| (u64::from_le_bytes(x) ^ d.u64()) as i64));
    Some((words[0] as usize, words[1] as u64, words[2..].as_chunks().0.to_vec()))
}

/// One slip of the dealer's machine.
#[derive(Clone, Copy, PartialEq)]
enum Slip {
    /// The entry of party 0 goes to the key or the link of party 1.
    Key,
    /// The last message for party 1 carries the entry of party 0.
    Entry,
}

/// The hand-out at 5 of 7. Each message goes once, under a key of its receiver. Parties 1 to 4 are corrupt and try
/// their keys on all messages. With twice the dealer forms each message again from its record, as the text asks for
/// seals. With marked it sends once to each holder, as the text asks where entries go with no seal.
fn hand_out(sets: &[u64], slip: Slip, twice: bool, marked: bool) -> String {
    let (deal, seeds) =
        (five_of_seven(0, sets), Vec::from_iter((0..7).map(|i| fixed("attacks-glaze/holder", i))));
    let keys = Vec::from_iter(seeds.iter().map(|s| kem::public_key(MlKem768, s)));
    let (last, mut used, mut sent) = (deal.entries.iter().rposition(|e| e.0 == 1), [false; 7], Vec::new());
    for (x, entry) in deal.entries.iter().enumerate() {
        let coins = fixed("attacks-glaze/coins", x as u64);
        let to = if slip == Slip::Key && x == 0 { 1 } else { entry.0 };
        let message = seal(
            &keys[to],
            &coins,
            if slip == Slip::Entry && Some(x) == last { &deal.entries[0] } else { entry },
        );
        if twice && message != seal(&keys[entry.0], &coins, entry) {
            return "the deal is dropped".into();
        }
        if !(marked && std::mem::replace(&mut used[to], true)) {
            sent.push(message);
        }
    }
    let held = Vec::from_iter(sent.iter().filter_map(|m| seeds[1..5].iter().find_map(|s| open(s, m))));
    let first = Vec::from_iter(held.iter().filter(|e| e.1 == FIRST).map(|e| &e.2));
    format!(
        "shares of one set {}, forgery {}",
        first.len(),
        yes(signs(&deal.pk, deal.scale, first.into_iter()))
    )
}

#[test]
fn slips_in_the_hand_out() {
    let (key, none) = ("shares of one set 5, forgery yes", "shares of one set 4, forgery no");
    let (one, two) = (&[FIRST][..], &[FIRST, SECOND][..]);
    report("a seal under the key of a cheater, formed once", &hand_out(one, Slip::Key, false, false), key);
    report("the same, formed twice", &hand_out(one, Slip::Key, true, false), "the deal is dropped");
    report("a handing with another entry, two sets", &hand_out(two, Slip::Entry, false, false), key);
    report("the same, one entry for each holder", &hand_out(one, Slip::Entry, false, false), none);
    report(
        "under all rules, a handing on the link of a cheater, one entry for each holder",
        &hand_out(one, Slip::Key, false, false),
        key,
    );
    report("the same, with a mark for one send to each holder", &hand_out(one, Slip::Key, false, true), none);
}
