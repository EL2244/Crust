//! What the calls of key generation, import, batches and signing leave on the stack.
#![cfg(target_os = "linux")]
#[allow(dead_code)]
mod common;

use common::World;
use common::record::Record;
use harness::{Meter, seed::Seeds};
use mldsa::Set::MlDsa65;
use nunatak_cores::coordinator::Turn;
use nunatak_cores::import::{handed, keep, keep_link, matched, read_link, split, take, test_copy};
use nunatak_cores::key::Share;
#[cfg(feature = "sealed")]
use nunatak_cores::keygen::sealed::Maker;
use nunatak_cores::keygen::{Host, Keygen};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Approval, Party};
use seed_engine::hash;
use seed_engine::keys::{Keys, Long};
use std::collections::BTreeMap;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

const SEEDS: Seeds = Seeds::Run(3);
/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 1 << 20;
/// The test and the allocator leave a few words of their own, fewer than a key of 32 bytes takes.
const FEW: usize = 3;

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

/// One round of calls. It notes the words that each one leaves, apart from lengths.
fn round<S, T>(
    what: &'static str,
    seen: &mut Seen,
    states: &mut [S],
    call: &dyn Fn(usize, &mut S) -> T,
) -> Vec<T> {
    let most = seen.entry(what).or_default();
    let one = |(j, state)| {
        let (out, stack) = dump(|| call(j, state));
        *most = stack.iter().filter(|&&w| w >> 24 != 0).count().max(*most);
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

fn generate(p: &Profile, (keys, record): (&[Keys], &Record), seen: &mut Seen) -> Vec<Share> {
    let mut host = Host::new(p, &keys[0].terms, &keys[0].name).unwrap();
    let fresh: Vec<[u8; 96]> = (0..p.n).map(|j| SEEDS.get("keygen", j, 0)).collect();
    let salts = |all: &[(Keygen, Vec<u8>)]| [&all[0].1[..], &all[1].1].concat();
    let new = |j: usize, k| Keygen::new(p, record.with(k), &fresh[j]).unwrap();
    let all = pair("start of a key", seen, keys.iter().collect(), &new, &salts);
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

#[cfg(feature = "sealed")]
fn make(p: &Profile, (keys, record): (Vec<Keys>, &Record), seen: &mut Seen) -> (Vec<Share>, Vec<Keys>) {
    let mut host = Host::new(p, &keys[0].terms, &keys[0].name).unwrap();
    let mut all: Vec<_> = keys.into_iter().map(Maker::new).collect();
    let start = |_, x: &mut Maker| x.start(p, record.names(), &[7; 64]).unwrap();
    let mut sent = pair("start of a maker", seen, all.iter_mut().collect(), &start, &|salts| salts.concat());
    loop {
        let replies = host.round(&sent).unwrap();
        if all[0].waits_for_verdict() {
            let end = |j: usize, x: &mut Maker| x.finish(&[], &replies[j]).unwrap();
            let shares = pair("end of a maker", seen, all.iter_mut().collect(), &end, &|_| Vec::new());
            return (shares, all.into_iter().map(Maker::keys).collect());
        }
        sent = round("step of a maker", seen, &mut all, &|j, x| x.step(&replies[j]).unwrap());
    }
}

fn batch(w: &mut World, seen: &mut Seen) {
    let (asks, number, who) = (w.coordinator.ask(), w.batches, &mut w.parties[..]);
    w.batches += 1;
    let fresh: Vec<([u8; 64], [u8; 48])> =
        (0..who.len()).map(|j| (SEEDS.get("salt", j, number), SEEDS.get("masks", j, number))).collect();
    // A sealed party also forms the plain salt, a hash of bytes that need not be secret there, and sends the other.
    let plain = [0, 1]
        .map(|j| hash::digest("seed-engine/salt", &[&fresh[j].0, &who[j].group().kid, &w.setup, &[j as u8]]));
    let salt = |j: usize, x: &mut Party| x.salt(&fresh[j].0, &asks[j]).unwrap();
    let salts =
        pair("salt", seen, who.iter_mut().collect(), &salt, &|all| [all.concat(), plain.concat()].concat());
    let request = w.coordinator.request(3, &salts).unwrap();
    let mut sent = round("join", seen, who, &|j, x| x.join(&fresh[j].1, &request).unwrap());
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        if last {
            round("verdict", seen, who, &|j, x| x.verdict(&replies[j]).unwrap());
            return;
        }
        sent = round("step", seen, who, &|j, x| x.step(&replies[j]).unwrap());
    }
}

/// The last holders sign, and the one before them approves.
fn sign(w: &mut World, seen: &mut Seen, tell: bool) {
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let (mut turn, first) = (w.coordinator.begin(b"", b"m").unwrap(), w.signers[0]);
    loop {
        turn = match turn {
            Turn::Send(to) if tell => {
                let one = |j: usize, x: &mut Party| x.sign_and_tell(&approval, &to[j]).unwrap().0;
                w.coordinator.round(&round("sign and tell", seen, &mut w.parties[first..], &one))
            }
            Turn::Send(to) => {
                let one = |j: usize, x: &mut Party| x.sign(&approval, &to[j]).unwrap();
                w.coordinator.round(&round("sign", seen, &mut w.parties[first..], &one))
            }
            Turn::Ask(asked) => {
                let one = |_, x: &mut Party| x.approve(&approval, &asked).unwrap();
                w.coordinator.approved(&round("approve", seen, &mut w.parties[first - 1..first], &one))
            }
            Turn::Empty => {
                batch(w, seen);
                w.coordinator.resume()
            }
            Turn::Signed(_) => return,
        }
        .unwrap();
    }
}

fn import(p: &Profile, (keys, record): (&[Keys], &Record), seen: &mut Seen) {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let (names, tr) = ((&record.kems[..], &[9; 64], &keys[0].name), mldsa::hash::tr(&pk));
    let kept = round("keep", seen, &mut [()], &|_, _| keep(&sk)).remove(0);
    let link = round("keep", seen, &mut [()], &|_, _| keep_link(&sk[32..64])).remove(0);
    round("read", seen, &mut [()], &|_, _| assert!(read_link(&link).is_ok()));
    round("test", seen, &mut [()], &|_, _| test_copy(p, &kept, &tr).unwrap());
    let dealt =
        round("split", seen, &mut [()], &|_, _| split(p, &keys[0].terms, names, &kept, &[2; 64]).unwrap());
    let one = |j: usize, k| take(p, (&[9; 64], &[]), record.with(k), &pk, &dealt[0][j], &[2; 32]).unwrap();
    let mut shares = pair("take", seen, keys.iter().collect(), &one, &|_| Vec::new());
    // The digest comes back by value, into the frame of the caller.
    let own = |all: &[zeroize::Zeroizing<[u8; 64]>]| [&all[0][..], &all[1][..]].concat();
    let digests = pair("handed", seen, shares.iter().collect(), &|_, s| handed(s), &own);
    round("matched", seen, &mut shares, &|j, _| assert!(matched(&dealt[0][j], j, &digests[j][..])));
}

/// All calls of a holder and of an owner on this profile.
fn calls(p: &Profile, sealed: bool) -> Seen {
    let (mut seen, terms) = (Seen::new(), common::terms(p, Long::Aes));
    let (keys, record) = common::keys::set_up_as(&mut Meter::new(p.n), &terms, SEEDS, sealed).unwrap();
    import(p, (&keys, &record), &mut seen);
    #[cfg(feature = "sealed")]
    let (mut shares, keys) = if sealed {
        make(p, (keys, &record), &mut seen)
    } else {
        (generate(p, (&keys, &record), &mut seen), keys)
    };
    #[cfg(not(feature = "sealed"))]
    let mut shares = generate(p, (&keys, &record), &mut seen);
    let stored = round("encode", &mut seen, &mut shares, &|_, s| s.encode());
    round("fits", &mut seen, &mut shares, &|j, s| assert!(s.fits(&keys[j])));
    let shares = pair("decode", &mut seen, stored, &|_, b| Share::decode(&b).unwrap(), &|_| Vec::new());
    let mut w = World::of(shares, keys, SEEDS);
    w.take_turn(p.approvers);
    for tell in [false, true] {
        sign(&mut w, &mut seen, tell);
    }
    batch(&mut w, &mut seen);
    seen
}

#[test]
fn a_holder_wipes_its_frames() {
    let plain = [
        Profile::row(Form::Exact, 1, 3, 3),
        Profile::row(Form::Coarse, 4, 9, 1),
        Profile::packed(Form::Exact, 3, 3).unwrap().approved_by(1),
        Profile::packed(Form::Coarse, 2, 6),
    ];
    #[allow(unused_mut)]
    let mut all: Vec<_> = plain.into_iter().map(|p| (p.unwrap(), false)).collect();
    #[cfg(feature = "sealed")]
    all.extend([0, 3].map(|i| (all[i].0.with_seals(), true)));
    let run = move || {
        for (p, sealed) in all {
            let seen = calls(&p, sealed);
            assert!(seen.values().all(|&most| most <= FEW), "among {}: {seen:?}", p.n);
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
