//! What the calls of key generation, of a deal, of batches and of signing leave on the stack.
#![cfg(target_os = "linux")]
mod common;
#[allow(dead_code)]
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

use common::World;
use common::keys::{self, Record};
use harness::{Meter, seed::Seeds};
use seed_engine::hash;
use seed_engine::keys::{Keys, Long};
use serac::coordinator::{Turn, Want};
use serac::dealer;
use serac::key::Share;
use serac::keygen::{Host, Keygen};
use serac::profile::Profile;
use serac::{Approval, Party};
use std::collections::BTreeMap;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

const SEEDS: Seeds = Seeds::Run(3);
/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 1 << 20;
/// The test and the allocator leave a few words of their own, such as lengths: up to eleven on AArch64.
const FEW: usize = 12;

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

fn finish(state: Keygen, _keys: &Keys, reply: &[u8]) -> Option<Share> {
    #[cfg(feature = "sealed")]
    if _keys.sealed() {
        return state.finish_sealed(_keys, &[], reply).ok();
    }
    state.finish(reply).ok()
}

fn generate(p: &Profile, keys: &mut [Keys], record: &Record, seen: &mut Seen) -> Vec<Share> {
    let mut host = Host::new(p, &keys[0].terms, &keys[0].name).unwrap();
    let fresh: Vec<[u8; 96]> = (0..keys.len()).map(|j| SEEDS.get("keygen", j, 0)).collect();
    let salts = |all: &[(Keygen, Vec<u8>)]| [&all[0].1[..], &all[1].1].concat();
    let start = |j: usize, k| {
        keys::start(p, (k, record), fresh[j].first_chunk().unwrap(), fresh[j].last_chunk().unwrap()).unwrap()
    };
    let all = pair("start of a key", seen, keys.iter_mut().collect(), &start, &salts);
    let salts = salts(&all);
    let (states, mut sent): (Vec<_>, Vec<_>) = all.into_iter().unzip();
    let mut states: Vec<_> = states.into_iter().map(Some).collect();
    loop {
        let replies = host.round(&sent).unwrap();
        if states[0].as_ref().unwrap().waits_for_verdict() {
            let end = |j: usize, s: Option<Keygen>| finish(s.unwrap(), &keys[j], &replies[j]).unwrap();
            return pair("finish", seen, states, &end, &|_| salts.clone());
        }
        let step = |j: usize, s: Option<Keygen>| s.unwrap().step(&keys[j], &replies[j]).unwrap();
        let ends = pair("step of a key", seen, states, &step, &|_| salts.clone());
        (states, sent) = ends.into_iter().map(|(s, out)| (Some(s), out)).unzip();
    }
}

fn batch(w: &mut World, want: Want, count: usize, seen: &mut Seen) {
    let (asks, number, who) = (w.coordinator.ask(), w.batches.iter().sum(), &mut w.parties[..]);
    w.batches[want as usize] += 1;
    let fresh: Vec<[u8; 64]> = (0..who.len()).map(|j| SEEDS.get("salt", j, number)).collect();
    let noise: Vec<[u8; 48]> = (0..who.len()).map(|j| SEEDS.get("noise", j, number)).collect();
    // A sealed party also forms the plain salt, a hash of bytes that need not be secret there, and sends the other.
    let plain = [0, 1]
        .map(|j| hash::digest("seed-engine/salt", &[&fresh[j], &who[j].group().kid, &w.setup, &[j as u8]]));
    let salt = |j: usize, x: &mut Party| x.salt(&fresh[j], &asks[j]).unwrap();
    let salts =
        pair("salt", seen, who.iter_mut().collect(), &salt, &|all| [all.concat(), plain.concat()].concat());
    let request = w.coordinator.request(want, count, &salts).unwrap();
    let mut sent = round("join", seen, who, &|j, x| x.join(&noise[j], &request).unwrap());
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        if last {
            let ends = round("verdict", seen, who, &|j, x| x.verdict(&replies[j]).unwrap());
            return w.coordinator.passed(&ends).unwrap();
        }
        sent = round("step", seen, who, &|j, x| x.step(&replies[j]).unwrap());
    }
}

fn sign(w: &mut World, seen: &mut Seen) {
    let (first, sizes) = (w.signers[0], [3, 4, 12]);
    let signers = w.signers.iter().fold(0, |s, j| s | 1 << j);
    let approval = Approval::new(w.parties[0].group(), signers, b"", b"m").unwrap();
    let mut turn = w.coordinator.begin(b"", b"m").unwrap();
    loop {
        turn = match turn {
            Turn::Send(to) => {
                let sent =
                    round("sign", seen, &mut w.parties[first..], &|j, x| x.sign(&approval, &to[j]).unwrap());
                w.coordinator.round(&sent).unwrap()
            }
            Turn::Signed(_) => return,
            Turn::Empty(want) => loop {
                let next =
                    if want == Want::Attempts { w.coordinator.lacks(sizes[0], sizes[1]) } else { want };
                batch(w, next, sizes[next as usize], seen);
                if next == want {
                    break w.coordinator.resume().unwrap();
                }
            },
        }
    }
}

/// All calls of a holder and of a dealer on this profile.
fn calls(p: &Profile) -> Seen {
    let mut seen = Seen::new();
    let (mut keys, record) = keys::set_up_on_kem(&mut Meter::new(p.cores.n), p, Long::Aes, SEEDS).unwrap();
    let mut shares = generate(p, &mut keys, &record, &mut seen);
    let stored = round("encode", &mut seen, &mut shares, &|_, s| s.encode());
    round("fits", &mut seen, &mut shares, &|j, s| assert!(s.fits(&keys[j])));
    let shares = pair("decode", &mut seen, stored, &|_, b| Share::decode(&b).unwrap(), &|_| Vec::new());
    if !keys[0].sealed() {
        let (known, names) = (record.known(p), (&keys[0].name, &[9; 64]));
        let deal = |i| dealer::deal(p, &keys[0].terms, &record.kems, names, &[i; 64]).ok();
        let strings = (1..).find_map(deal).unwrap();
        let take = |j: usize, b| dealer::take(&known, &[], &keys[j], b, &[j as u8; 32]).unwrap();
        let mut taken =
            pair("take", &mut seen, strings.iter().map(|b| &b[..]).collect(), &take, &|_| Vec::new());
        let given = |all: &[Vec<u8>]| all.concat();
        let handed =
            pair("handed", &mut seen, taken.iter().collect(), &|_, s| dealer::handed(s).to_vec(), &given);
        let matched =
            |j: usize, _: &mut Share| assert!(dealer::matched(&[9; 64], &strings[j], j, &handed[j][..]));
        round("matched", &mut seen, &mut taken, &matched);
    }
    let both = shares.into_iter().zip(keys.iter().map(keys::again)).collect();
    let parties =
        pair("new", &mut seen, both, &|_, (s, k)| Box::new(Party::new(s, k).unwrap()), &|_| Vec::new());
    drop(parties);
    let mut w = World::generated(&mut Meter::new(p.cores.n), p, Long::Aes, SEEDS).unwrap();
    sign(&mut w, &mut seen);
    sign(&mut w, &mut seen);
    seen
}

#[test]
fn a_holder_wipes_its_frames() {
    let all = [common::forms(2, 3, 1, 2), common::forms(3, 4, 1, 2), common::forms(5, 5, 2, 1)].concat();
    let run = move || {
        for p in all {
            let seen = calls(&p);
            assert!(seen.values().all(|&most| most <= FEW), "{} of {}: {seen:?}", p.t, p.cores.n);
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
    let p = Profile::row(2, 3, 1, 2).unwrap();
    let mut w = World::dealt(&p, Long::Aes, SEEDS);
    let (keys, known) = (keys::set_up(&p, Long::Aes, SEEDS).remove(0), keys::known(&p));
    let a = Approval::new(w.parties[0].group(), 6, b"", b"m").unwrap();
    let depths = [
        left::left(|| assert!(Share::decode(&[]).is_err())).depth >> 16,
        left::left(|| assert!(dealer::take(&known, &[], &keys, &[], &[1; 32]).is_err())).depth >> 16,
        left::left(|| assert!(!dealer::matched(&[9; 64], &[], 0, &[]))).depth >> 16,
        left::left(|| assert!(Keygen::new(&p, (&keys, None, &[]), &[1; 64], &[1; 32]).is_err())).depth >> 16,
        left::left(|| assert!(w.parties[0].join(&[1; 48], &[]).is_err())).depth >> 16,
        left::left(|| assert!(w.parties[0].verdict(&[]).is_err())).depth >> 16,
        left::left(|| assert!(w.parties[0].sign(&a, &[9]).is_err())).depth >> 16,
        left::left(|| w.parties[0].abandon()).depth >> 16,
    ];
    assert_eq!(depths, [2, 2, 2, 2, 2, 2, 2, 0]);
}
