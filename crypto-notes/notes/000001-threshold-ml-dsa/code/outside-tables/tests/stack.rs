//! What the calls of helpers and holders leave on the stack.
#![cfg(target_os = "linux")]
mod common;
#[path = "../../large-engine/tests/common/stack.rs"]
#[allow(dead_code)]
mod stack;

use common::{TWO, set_up};
use harness::{Meter, seed::Seeds};
use mldsa::{ring::lifted, round::power2rounds};
use outside_tables::coordinator::{Schedule, Turn};
use outside_tables::key::{Host, Keygen, Record, Share};
use outside_tables::order::Order;
use outside_tables::pairs::{self, Pairing, Pairs};
use outside_tables::profile::Profile;
use outside_tables::{Approval, Coordinator, Helper, Signer};
use seed_engine::keys::{Keys, Long};
use seed_engine::setup::kem_key;
use stack::{FEW, deep, dump};
use std::cell::RefCell;
use std::collections::HashSet;

const SEEDS: Seeds = Seeds::Run(3);
const S: u64 = 0b011;

thread_local! {
    /// What each call has left.
    static LEFT: RefCell<Vec<(&'static str, Vec<u8>)>> = RefCell::default();
}

fn wiped<T>(name: &'static str, call: impl FnOnce() -> T) -> T {
    let (mut call, mut out) = (Some(call), None);
    let all = dump(&mut || out = call.take().map(|f| f()));
    let pages = all.chunks(64).filter(|x| x.iter().any(|&b| b != 0 && b != 0xa5));
    LEFT.with_borrow_mut(|x| x.push((name, pages.flatten().copied().collect())));
    out.unwrap()
}

/// No call has left more than a few bytes beside addresses, those in four bytes of these public strings and those in 32
/// bytes of small, whose single words a short secret could share.
fn check(public: &[&[u8]], small: &[u8]) {
    let known: HashSet<_> = public.iter().flat_map(|x| x.windows(4)).chain(small.windows(32)).collect();
    let (maps, hex) =
        (std::fs::read_to_string("/proc/self/maps").unwrap(), |x| u64::from_str_radix(x, 16).unwrap());
    let range =
        |line| str::split_once(line, ' ').and_then(|x| x.0.split_once('-')).map(|x| hex(x.0)..hex(x.1));
    let mapped: Vec<_> = maps.lines().filter_map(range).collect();
    let address = |x: &[u8]| mapped.iter().any(|r| r.contains(&u64::from_le_bytes(x.try_into().unwrap())));
    for (name, mut left) in LEFT.take() {
        let mut hits: Vec<_> =
            left.windows(4).enumerate().filter(|x| known.contains(x.1)).map(|x| (x.0, 4)).collect();
        hits.extend(left.windows(8).enumerate().filter(|x| address(x.1)).map(|x| (x.0, 8)));
        hits.extend(left.windows(32).enumerate().filter(|x| known.contains(x.1)).map(|x| (x.0, 32)));
        hits.into_iter().for_each(|(i, len)| left[i..i + len].fill(0));
        let most = left.iter().filter(|&&b| b != 0 && b != 0xa5).count();
        // Calls that take or give a state leave its counts and names.
        let limit = match name {
            "Keygen::finish" if cfg!(debug_assertions) => 10 * FEW,
            "Keygen::finish" => 16 * FEW,
            "Keygen::new" => 4 * FEW,
            "Share::decode" | "admit" => 2 * FEW,
            _ if name.ends_with("::new") || name.starts_with("Pairing") => 2 * FEW,
            "Pairs::decode" => FEW / 2,
            _ => FEW / 8,
        };
        assert!(most <= limit, "{name} leaves {most} bytes");
    }
}

#[test]
fn a_run_for_pair_keys_wipes_its_stack() {
    deep(|| {
        let (p, key) = (Profile::row(3, 1, 2, 2).unwrap(), |j: usize| kem_key(&[j as u8 + 1; 64]));
        let (kems, engine): (Vec<_>, Vec<_>) = ((0..5).map(key).collect(), (5..8).map(key).collect());
        let first = |j: usize| Pairing::new(&p, j, (&kems, &engine), &[j as u8 + 1; 64], &[9; 64]).unwrap();
        let (mut states, mut sent): (Vec<_>, Vec<_>) =
            (0..5).map(|j| wiped("Pairing::new", || first(j))).unzip();
        for round in 1..pairs::ROUNDS {
            let replies = pairs::relay(&p, round, &sent).unwrap();
            let each = states.into_iter().zip(&replies);
            (states, sent) = each.map(|(x, b)| wiped("Pairing::step", || x.step(b).unwrap())).unzip();
        }
        let replies = pairs::relay(&p, pairs::ROUNDS, &sent).unwrap();
        let pairs = wiped("Pairing::finish", || states.remove(0).finish(&replies[0]).unwrap());
        let stored = wiped("Pairs::encode", || pairs.encode());
        wiped("Pairs::decode", || Pairs::decode(&stored).unwrap());
        check(&[&stored[..198], &kems.concat()], &[]);
    });
}

/// One key generation, with the message for each holder.
fn generate(p: &Profile, pairs: &[Pairs], keys: &[Keys], run: u64) -> Option<(Vec<Share>, Vec<Vec<u8>>)> {
    let first = |a: usize| Keygen::new(&keys[a], &pairs[a], &SEEDS.get("keygen", a, run)).unwrap();
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..3).map(|a| wiped("Keygen::new", || first(a))).unzip();
    let mut host = Host::new(p, &keys[0].terms, &keys[0].name, &pairs[0].tie()).unwrap();
    let mut replies = host.round(&sent).ok()?;
    while !states[0].waits_for_verdict() {
        for a in 0..3 {
            sent[a] = wiped("Keygen::step", || states[a].step(&keys[a], &replies[a])).ok()?;
        }
        replies = host.round(&sent).ok()?;
    }
    let end = |(a, x): (usize, Keygen)| {
        wiped("Keygen::finish", || x.finish(&keys[a], &pairs[a], &replies[a], &SEEDS.get("own", a, run))).ok()
    };
    let shares: Vec<_> = states.into_iter().enumerate().map(end).collect::<Option<_>>()?;
    let macs: Vec<_> =
        (0..3).map(|a| wiped("macs", || shares[a].macs(&keys[a], &pairs[a]).unwrap())).collect();
    let told = shares[0].record().tell(&macs).unwrap();
    Some((shares, told))
}

#[test]
fn keys_batches_and_lists_wipe_their_stack() {
    deep(|| {
        let p = Profile::row(3, 1, 3, 2).unwrap();
        let (pairs, keys) = set_up(&mut Meter::new(6), &p, Long::Aes, SEEDS).unwrap();
        let (shares, told) = (0..8).find_map(|run| generate(&p, &pairs, &keys, run)).unwrap();
        let stored = wiped("Share::encode", || shares[0].encode());
        let share = wiped("Share::decode", || Share::decode(&p, &stored).unwrap());
        assert!(wiped("fits", || share.fits(&keys[0], &pairs[0])));
        let record = wiped("admit", || Record::admit(&pairs[3], &told[0]).unwrap());
        let mut c = Coordinator::new(&record, &keys[0].terms, TWO).unwrap();
        let each = shares.into_iter().zip(keys).zip(&pairs);
        let mut helpers: Vec<_> =
            each.map(|((s, k), x)| wiped("Helper::new", || Helper::new(s, k, x).unwrap())).collect();
        let signer = |j: usize| wiped("Signer::new", || Signer::new(&pairs[3 + j], &told[j]).unwrap());
        let mut signers = [signer(0), signer(1)];
        let rows: Vec<_> = helpers.iter().map(|x| wiped("enrol", || x.enrol(S).unwrap())).collect();
        c.enrolled(S, &rows).unwrap();
        let mut salts: Vec<_> =
            helpers.iter_mut().map(|x| wiped("Helper::salt", || x.salt(&[1; 64]).unwrap())).collect();
        salts.extend(signers.iter_mut().map(|x| wiped("Signer::salt", || x.salt(&[1; 64]).unwrap())));
        let order = Order { counts: [2, 2, 1], short: true, turn: 0, signers: S };
        let request = c.request(&order, &salts).unwrap();
        signers.iter_mut().for_each(|x| x.join(&request).unwrap());
        let mut sent: Vec<_> =
            helpers.iter_mut().map(|x| wiped("join", || x.join(&request).unwrap())).collect();
        let mut last = false;
        while !last {
            let replies;
            (replies, last) = c.batch(&sent).unwrap();
            let next = |(x, b): (&mut Helper, &Vec<u8>)| match last {
                true => wiped("verdict", || x.verdict(&[2; 48], b).unwrap()),
                false => wiped("Helper::step", || x.step(b).unwrap()),
            };
            sent = helpers.iter_mut().zip(&replies).map(next).collect();
        }
        let takes = c.handed(&sent).unwrap();
        signers.iter_mut().zip(&takes).for_each(|(x, b)| wiped("take", || x.take(b).unwrap()));
        c.reschedule(Schedule { width: 1, early: true, length: 2, least: 1 }).unwrap();
        let mut turn = c.begin(S, b"", b"m").unwrap();
        while let Turn::List(b) | Turn::Step(b) = &turn {
            let answer = |x: &mut Signer| {
                let approval = Approval::new(&record, S, b"", b"m");
                wiped("sign", || x.sign(approval, b).unwrap())
            };
            turn = c.round(&signers.each_mut().map(answer)).unwrap();
        }
        let (g, mu) = (record.group(), mldsa::hash::mu(record.group().tr(), b"", b"m").unwrap());
        let words = g.t().iter().chain(g.matrix().rows.iter().flatten()).flatten();
        let words: Vec<_> = words.flat_map(|x| x.to_le_bytes()).collect();
        let names = [record.kid(), record.name(), &pairs[0].tie(), g.tr(), &mu].map(|x| *x);
        // On AArch64 the high and low parts of t stay below the wipe of Keygen::finish.
        let (high, low): (Vec<_>, Vec<_>) =
            g.t().iter().map(power2rounds).map(|x| (x.0, lifted(&x.1))).unzip();
        let small: Vec<_> = high.iter().chain(&low).flatten().flat_map(|x| x.to_le_bytes()).collect();
        check(&[&words, &g.encode(), g.pk(), names.as_flattened(), &pairs[0].encode()[..198]], &small);
    });
}
