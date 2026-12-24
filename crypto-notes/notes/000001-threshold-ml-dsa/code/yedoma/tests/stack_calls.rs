//! What the calls of key generation, import, batches and signing leave on the stack.
#![cfg(target_os = "linux")]
mod common;
#[allow(dead_code)]
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

use common::keys::Record;
use common::{OWNER, World};
use harness::{Meter, seed::Seeds};
use seed_engine::hash;
use seed_engine::keys::{Keys, Long};
use std::collections::BTreeMap;
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use yedoma::coordinator::Turn;
use yedoma::import::{keep, split, take, test_copy};
use yedoma::key::Share;
use yedoma::keygen::{Host, Keygen};
use yedoma::profile::Profile;
#[cfg(feature = "sealed")]
use yedoma::sealed::Seals;
use yedoma::{Approval, Party};

const SEEDS: Seeds = Seeds::Run(3);
/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 1 << 20;
/// The test and the allocator leave a few words of their own, such as lengths.
const FEW: usize = 8;

/// Calls f below some room, which the read of the stack then takes for its own frames, and gives the end of the room.
#[inline(never)]
fn below(f: &mut dyn FnMut()) -> usize {
    let room = [0u64; 512];
    black_box(&room);
    black_box(f)();
    black_box(&room).as_ptr() as usize
}

#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 8192]);
}

/// The upper halves of the addresses that the process maps.
fn mapped() -> Vec<u64> {
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let ends = maps.lines().flat_map(|l| l.split(' ').next().unwrap().split('-'));
    let mut out: Vec<_> =
        ends.map(|x| u64::from_str_radix(x, 16).unwrap() >> 32).filter(|&x| x > 0).collect();
    out.dedup();
    out
}

/// The value of a call, and the words of its frames, with zeros for addresses and for words that it did not write.
#[inline(never)]
fn dump<T>(call: impl FnOnce() -> T) -> (T, Vec<u64>) {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    let (mut call, mut out) = (Box::new(Some(call)), Box::new(None));
    fill();
    let top = below(&mut || *out = call.take().map(|f| f()));
    memory.read_exact_at(&mut stack, (top - DEPTH) as u64).unwrap();
    let words = stack.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w));
    let mapped = mapped();
    let other = |w: u64| w == u64::from_le_bytes([0xa5; 8]) || mapped.contains(&(w >> 32));
    (out.unwrap(), words.map(|w| if other(w) { 0 } else { w }).collect())
}

/// The most words that calls of each name have left.
type Seen = BTreeMap<&'static str, usize>;

/// One round of calls. It notes the words that each one leaves.
fn round<S, T>(
    what: &'static str,
    seen: &mut Seen,
    states: &mut [S],
    call: &dyn Fn(usize, &mut S) -> T,
) -> Vec<T> {
    let most = seen.entry(what).or_default();
    let one = |(j, state)| {
        let (out, stack) = dump(|| call(j, state));
        *most = stack.iter().filter(|&&w| w != 0).count().max(*most);
        out
    };
    states.iter_mut().enumerate().map(one).collect()
}

/// The same for calls that leave public values. It notes the words that the first two calls both leave and that differ,
/// apart from the holders' numbers and from pieces of their salts. So it misses a secret that both holders share.
fn pair<S, T>(
    what: &'static str,
    seen: &mut Seen,
    states: Vec<S>,
    call: &dyn Fn(usize, S) -> T,
    salts: &dyn Fn(&[T]) -> Vec<u8>,
) -> Vec<T> {
    let (out, stacks): (Vec<_>, Vec<_>) =
        states.into_iter().enumerate().map(|(j, s)| dump(|| call(j, s))).unzip();
    let salts = salts(&out);
    let known = |w: u64| w == 0 || salts.windows(8).any(|s| s == w.to_le_bytes());
    let words =
        stacks[0].iter().zip(&stacks[1]).filter(|x| x.0 >> 8 != x.1 >> 8 && !known(*x.0) && !known(*x.1));
    let most = seen.entry(what).or_default();
    *most = words.count().max(*most);
    out
}

fn set_up(p: &Profile) -> Vec<Keys> {
    let (t, mut m) = (common::terms(p, Long::Aes), Meter::new(p.n));
    #[cfg(feature = "sealed")]
    if p.sealed() {
        return common::keys::set_up_sealed(&mut m, &t, SEEDS).unwrap();
    }
    common::keys::set_up(&mut m, &t, SEEDS).unwrap()
}

fn begin(p: &Profile, keys: &mut Keys, kems: &[Vec<u8>], fresh: &[u8; 64]) -> (Keygen, Vec<u8>) {
    #[cfg(feature = "sealed")]
    if p.sealed() {
        return Keygen::sealed(p, (keys, None, kems), fresh).unwrap();
    }
    Keygen::new(p, (keys, None, kems), fresh).unwrap()
}

fn generate(p: &Profile, keys: &mut [Keys], seen: &mut Seen) -> Vec<Share> {
    let mut host = Host::new(p, &keys[0].terms, &keys[0].name).unwrap();
    let fresh: Vec<[u8; 64]> = (0..p.n).map(|j| SEEDS.get("keygen", j, 0)).collect();
    let salts = |all: &[(Keygen, Vec<u8>)]| [&all[0].1[..], &all[1].1].concat();
    let kems = Record::run(p.n, SEEDS).kems;
    let start = |j: usize, k| begin(p, k, &kems, &fresh[j]);
    let all = pair("start of a key", seen, keys.iter_mut().collect(), &start, &salts);
    let salts = salts(&all);
    let (mut states, mut sent): (Vec<_>, Vec<_>) = all.into_iter().unzip();
    loop {
        let replies = host.round(&sent).unwrap();
        if states[0].waits_for_verdict() {
            return pair("finish", seen, states, &|j, s| s.finish(&replies[j]).unwrap(), &|_| salts.clone());
        }
        sent = round("step of a key", seen, &mut states, &|j, s| s.step(&keys[j], &replies[j]).unwrap());
    }
}

fn batch(w: &mut World, seen: &mut Seen) {
    let (asks, number, who) = (w.coordinator.ask(), w.batches, &mut w.parties[..]);
    w.batches += 1;
    let fresh: Vec<[u8; 64]> = (0..who.len()).map(|j| SEEDS.get("salt", j, number)).collect();
    // A sealed party also forms the plain salt, a hash of bytes that need not be secret there, and sends the other.
    let plain = [0, 1]
        .map(|j| hash::digest("seed-engine/salt", &[&fresh[j], &who[j].group().kid, &w.setup, &[j as u8]]));
    let salt = |j: usize, x: &mut Party| x.salt(&fresh[j], &asks[j]).unwrap();
    let salts =
        pair("salt", seen, who.iter_mut().collect(), &salt, &|all| [all.concat(), plain.concat()].concat());
    let request = w.coordinator.request(4, &salts).unwrap();
    let mut sent = round("join", seen, who, &|_, x| x.join(&request).unwrap());
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        if last {
            round("verdict", seen, who, &|j, x| x.verdict(&replies[j]).unwrap());
            return;
        }
        sent = round("step", seen, who, &|j, x| x.step(&replies[j]).unwrap());
    }
}

fn sign(w: &mut World, seen: &mut Seen) {
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let mut turn = w.coordinator.begin(b"", b"m").unwrap();
    while let Turn::Send(to) | Turn::Empty(to) = &turn {
        let mut answers = Vec::new();
        if !to.is_empty() {
            answers = round("sign", seen, &mut w.parties, &|j, x| x.sign(Some(&approval), &to[j]).unwrap());
        }
        turn = if let Turn::Send(_) = turn {
            w.coordinator.round(&answers).unwrap()
        } else {
            batch(w, seen);
            w.coordinator.resume().unwrap()
        };
    }
}

/// All calls of a holder on this profile.
fn calls(p: &Profile) -> Seen {
    let (mut seen, mut keys) = (Seen::new(), set_up(p));
    let mut shares = generate(p, &mut keys, &mut seen);
    let stored = round("encode", &mut seen, &mut shares, &|_, s| s.encode());
    round("fits", &mut seen, &mut shares, &|j, s| assert!(s.fits(&keys[j])));
    let shares = pair("decode", &mut seen, stored, &|_, b| Share::decode(&b).unwrap(), &|_| Vec::new());
    let ((pk, sk), record) = (common::stock_key(&[3; 32]), Record::run(p.n, SEEDS));
    let kept = round("keep", &mut seen, &mut [()], &|_, _| keep(&sk)).remove(0);
    let names = (&record.kems[..], OWNER, &keys[0].name);
    let deal = |_, _: &mut ()| split(p, &keys[0].terms, names, &kept, &[2; 64]).unwrap();
    let dealt = round("split", &mut seen, &mut [()], &deal);
    let own: Vec<_> = keys.iter().map(|k| record.with(k)).zip(&dealt[0]).collect();
    pair("take", &mut seen, own, &|_, x| take(p, (OWNER, &[]), x.0, &pk, x.1).unwrap(), &|_| Vec::new());
    let mut w = World::of(shares, keys, SEEDS);
    while w.batches < 2 {
        sign(&mut w, &mut seen);
    }
    seen
}

#[test]
fn a_holder_wipes_its_frames() {
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, approval: true, ..Profile::least(1) };
    #[allow(unused_mut)]
    let mut all = vec![Profile::least(1), Profile::packed(1), flat, Profile::least(4)];
    #[cfg(feature = "sealed")]
    all.extend([Profile::least(1).under(Seals::All), Profile::packed(1).under(Seals::Lean)]);
    let run = move || {
        for p in all {
            let seen = calls(&p);
            // The arguments of split hold three lengths.
            let few = |(&what, &most)| most <= FEW + 2 * (what == "split") as usize;
            assert!(seen.iter().all(few), "among {}: {seen:?}", p.n);
        }
        // The control: a call with no wipe leaves more.
        let bare = |j: usize, _: &mut ()| {
            hash::oracle("test", &[&[j as u8]]).squeeze(black_box(&mut [0u8; 8192]));
        };
        let mut seen = Seen::new();
        round("written", &mut seen, &mut [()], &bare);
        pair("differs", &mut seen, vec![(); 2], &|j, mut x| bare(j, &mut x), &|_| Vec::new());
        assert!(seen.values().all(|&most| most > 1000), "{seen:?}");
    };
    std::thread::Builder::new().stack_size(8 * DEPTH).spawn(run).unwrap().join().unwrap();
}

/// At an early refusal only the wipe of the call itself goes deep, and its frames leave a trace there.
#[test]
fn these_calls_have_a_wipe_of_their_own() {
    let p = Profile::least(1);
    let mut w = World::dealt(&p, Long::Aes, SEEDS);
    let keys = set_up(&p).remove(0);
    let depths = [
        left::left(|| assert!(Share::decode(&[]).is_err())).depth >> 16,
        left::left(|| assert!(test_copy(&p, &[], &[0; 64]).is_err())).depth >> 16,
        left::left(|| assert!(Keygen::new(&p, (&keys, None, &[]), &[1; 64]).is_err())).depth >> 16,
        left::left(|| assert!(w.parties[0].step(&[]).is_err())).depth >> 16,
        left::left(|| w.parties[0].abandon()).depth >> 16,
    ];
    assert_eq!(depths, [1, 4, 2, 2, 0]);
}
