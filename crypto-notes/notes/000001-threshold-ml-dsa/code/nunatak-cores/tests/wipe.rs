//! No block of memory is freed with a piece of a set-up, of a key, of an item or of an attempt in it.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;

use common::World;
use common::record::Record;
use harness::{Meter, seed::Seeds};
use mldsa::Set::MlDsa65;
use mldsa::{Q, ring};
use nunatak_cores::coordinator::Turn;
use nunatak_cores::import::{handed, holds, keep, keep_link, matched, read_link, split, take, test_copy};
use nunatak_cores::items::Name;
use nunatak_cores::key::{GROUP_BYTES, Share};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::view::{Limits, View};
use nunatak_cores::{Approval, Party};
use seed_engine::fq::{self, F};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

/// The most and the fewest bytes of a sought string.
const LONG: usize = 96;
const SHORT: usize = 16;
/// The kinds of secrets.
const KINDS: [&str; 22] = [
    "keys",
    "layer",
    "points of s",
    "tags",
    "own key",
    "digest",
    "stored",
    "string",
    "kept",
    "handed",
    "key",
    "xi",
    "bits",
    "u",
    "w",
    "zeta",
    "mask",
    "mask mod q",
    "joint",
    "elements",
    "c s",
    "opening",
];

type Needles = Vec<(Vec<u8>, usize)>;

/// The sought strings in order, with their kinds, and a table that passes over most other places at once.
static SOUGHT: OnceLock<(Needles, Vec<u64>)> = OnceLock::new();
/// One bit for each kind that a freed block held.
static FOUND: AtomicU64 = AtomicU64::new(0);

fn short_hash(b: &[u8]) -> usize {
    let word = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
    ((word(0) ^ word(8).rotate_left(29)).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 41) as usize
}

struct Scan;

#[global_allocator]
static SCAN: Scan = Scan;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator. Unset bytes are read as they lie, outside Rust's rules.
unsafe impl GlobalAlloc for Scan {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some((needles, near)) = SOUGHT.get() {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let near = |b: &[u8]| {
                b[..SHORT] != [0; SHORT] && near[short_hash(b) / 64] >> (short_hash(b) % 64) & 1 == 1
            };
            for at in (0..bytes.len().saturating_sub(SHORT - 1)).step_by(4).filter(|&at| near(&bytes[at..])) {
                let from = needles.partition_point(|x| x.0[..SHORT] < bytes[at..at + SHORT]);
                let alike =
                    (from..needles.len()).take_while(|&i| needles[i].0[..SHORT] == bytes[at..at + SHORT]);
                for i in alike.filter(|&i| bytes[at..].starts_with(&needles[i].0)) {
                    FOUND.fetch_or(1 << needles[i].1, SeqCst);
                }
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

/// The search reads every fourth place, so bytes are sought from each of their first four places on.
fn seek(to: &mut Needles, kind: &str, b: &[u8]) {
    (0..4.min(b.len())).for_each(|at| aligned(to, kind, &b[at..]));
}

/// Notes the first, a middle and the last string of these bytes, at multiples of eight, unless it is nearly all zeros.
fn aligned(to: &mut Needles, kind: &str, b: &[u8]) {
    let (kind, room) = (KINDS.iter().position(|k| *k == kind).unwrap(), b.len().saturating_sub(LONG) / 8);
    let all = [0, room / 2, room].map(|at| &b[8 * at..b.len().min(8 * at + LONG)]);
    let rich = |s: &&[u8]| {
        s.len() >= SHORT && s[..SHORT] != [0; SHORT] && s.iter().filter(|b| **b != 0).count() >= 12
    };
    to.extend(all.into_iter().filter(rich).map(|s| (s.to_vec(), kind)));
}

fn words(to: &mut Needles, kind: &str, v: &[u32]) {
    aligned(to, kind, &v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
}

fn planes(to: &mut Needles, kind: &str, v: &[u64]) {
    aligned(to, kind, &v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
}

fn over_f(to: &mut Needles, kind: &str, v: &[F]) {
    [0, v.len() / 2, v.len() - 1].iter().for_each(|&i| words(to, kind, &v[i].0));
}

fn over_k(to: &mut Needles, kind: &str, v: &[K]) {
    [0, v.len() / 2, v.len() - 1].iter().for_each(|&i| planes(to, kind, &v[i].0));
}

fn share(to: &mut Needles, s: &Share) {
    let ((s1, s2, f, k), b) = (s.opened(), s.encode());
    s1.iter().chain(s2).for_each(|p| words(to, "points of s", p));
    f.iter().for_each(|v| over_f(to, "tags", v));
    k.iter().for_each(|v| over_k(to, "tags", v));
    seek(to, "own key", &b[GROUP_BYTES + 1..GROUP_BYTES + 33]);
    seek(to, "digest", &b[b.len() - 64..]);
    b[GROUP_BYTES + 33..b.len() - 129].chunks(736).for_each(|p| seek(to, "stored", p));
}

fn set_up(to: &mut Needles, k: &Keys, group: &[u8]) {
    seek(to, "keys", &k.digest()[..]);
    (0..1 << k.terms.n).filter_map(|set| k.seed(set)).for_each(|seed| seek(to, "keys", &seed));
    for l in (0..k.terms.n).filter(|&l| l != k.me) {
        let mut layer = [0; 32];
        k.pair(l, "nunatak-cores/layer", &[group], &mut layer);
        seek(to, "keys", &k.pair_key(l));
        seek(to, "layer", &layer);
    }
}

/// All that the parties hold of the batches that the attempt in flight names.
fn items(to: &mut Needles, w: &World) {
    let Some((batch, _, names)) = w.coordinator.current() else { return };
    let batches: Vec<_> = names.iter().map(|x| x.batch).chain([batch]).collect();
    for (x, batch) in w.parties.iter().flat_map(|x| batches.iter().map(move |b| (x, *b))) {
        for item in (0..32).filter_map(|index| x.item(&Name { batch, index })) {
            item.points.chunks(256).for_each(|p| words(to, "xi", p));
            item.bits.iter().for_each(|v| planes(to, "bits", v));
            seek(to, "u", &item.own);
            words(to, "u", &item.own.iter().map(|&u| u as u32).collect::<Vec<_>>());
            let mut hat: mldsa::Poly = item.points[..256].try_into().unwrap();
            ring::ntt(&mut hat);
            words(to, "elements", &hat);
        }
        for a in (0..8).filter_map(|k| x.attempt(&batch, k)) {
            a.w.iter().for_each(|v| planes(to, "w", v));
            over_f(to, "zeta", &a.zeta);
            over_k(to, "zeta", &a.bit_zeta);
            words(to, "mask", &a.mask.iter().map(|&m| m as u32).collect::<Vec<_>>());
            words(to, "mask mod q", &a.mask.iter().map(|&m| ring::from_signed(m)).collect::<Vec<_>>());
            words(to, "joint", &a.joint);
        }
    }
}

/// The points of c s_1 and c s_2, and the terms of the openings before their pads, from the answers to the top.
fn openings(to: &mut Needles, w: &World, tops: &[Vec<u8>]) {
    let (Some((batch, k, names)), set) = (w.coordinator.current(), common::hand::set(&w.signers)) else {
        return;
    };
    let (limits, first) = (Limits::new(w.parties[0].group()), &w.parties[w.signers[0]]);
    let mut view =
        View::new(&limits, &first.attempt(&batch, k).unwrap().difference, &common::hand::mu(w, b"m"));
    view.take(&limits, 0, &common::hand::xor(tops)).unwrap();
    let mut c = view.c;
    ring::ntt(&mut c);
    for (x, j) in w.signers.iter().map(|&j| (&w.parties[j], j)) {
        let ((s1, s2, ..), weight) = (x.secrets().0.opened(), fq::lagrange(set, j));
        let points: Vec<u32> = names.iter().flat_map(|n| x.item(n).unwrap().points.clone()).collect();
        for (i, (s, xi)) in s1.iter().chain(s2).zip(points.chunks(256)).enumerate() {
            let (shift, by) = (ring::multiply_out(&c, s), if i < 5 { 8 } else { Q - 16 });
            let term = |(&a, &b)| ring::mul(weight, ring::add(b, ring::mul(by, a)));
            words(to, "c s", &shift);
            words(to, "opening", &shift.iter().zip(xi).map(term).collect::<Vec<_>>());
        }
    }
}

/// All steps of a world run on its thread. On a pool, a moved state can carry what the driver left on another stack.
fn meter(n: usize) -> Meter {
    Meter::new(n).with_threaded_parties()
}

/// A meter that adds a byte to the replies of one step.
fn adding(n: usize, step: usize) -> Meter {
    let mut m = meter(n);
    m.tamper(move |hop, mut b| {
        b.resize(b.len() + (hop.step == step && !hop.from_party) as usize, 0);
        Some(b)
    });
    m
}

fn sign(w: &mut World, mut to: Option<&mut Needles>) -> Vec<u8> {
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let (n, mut turn) = (w.parties.len(), w.coordinator.begin(b"", b"m").unwrap());
    let mut started = w.coordinator.counts.started - matches!(turn, Turn::Send(_)) as u64;
    loop {
        turn = match turn {
            Turn::Send(out) => {
                let one = |(&j, b): (&usize, &Vec<u8>)| w.parties[j].sign(&approval, b).unwrap();
                let answers: Vec<_> = w.signers.clone().iter().zip(&out).map(one).collect();
                if let (Some(to), true) = (&mut to, w.coordinator.counts.started > started) {
                    items(to, w);
                    openings(to, w, &answers);
                }
                started = w.coordinator.counts.started;
                w.coordinator.round(&answers).unwrap()
            }
            Turn::Empty => {
                w.batch(&mut meter(n), 3).unwrap();
                w.coordinator.resume().unwrap()
            }
            Turn::Signed(sig) => return sig,
            Turn::Ask(_) => panic!("no holder approves"),
        };
    }
}

/// A set-up, a key generation and an import. In the second pass a key generation also ends early, on a short reply.
fn keys(p: &Profile, to: Option<&mut Needles>) -> World {
    let (n, seeds) = (p.n, Seeds::Run(2));
    let (keys, record) = common::keys::set_up(&mut meter(n), &common::terms(p, Long::Aes), seeds).unwrap();
    let (own, mut steps) = ((&keys[..], &record), 0);
    let mut count = |_: &_, round, _: &mut _| steps = round;
    let ends =
        common::keys::generate_with(&mut meter(n), &vec![*p; n], own, seeds, 0, 0, &mut count).unwrap();
    let shares: Vec<_> = ends.into_iter().map(|s| Share::decode(&s.unwrap().encode()).unwrap()).collect();
    for at in [steps - 2, steps - 1, steps].into_iter().filter(|_| to.is_none()) {
        let mut lie = |_: &_, round, replies: &mut Vec<Vec<u8>>| {
            replies[0].pop_if(|_| round == at);
        };
        let ends = common::keys::generate_with(&mut meter(n), &vec![*p; n], own, seeds, 0, 0, &mut lie);
        assert!(!ends.is_ok_and(|ends| ends[0].is_ok()));
    }
    import(p, (&keys, &record), to);
    World::of(shares, keys, seeds)
}

fn import(p: &Profile, (keys, record): (&[Keys], &Record), to: Option<&mut Needles>) {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], zeroize::Zeroizing::new(vec![0; MlDsa65.sk_len()]));
    assert!(mldsa::keygen(MlDsa65, &[3; 32], &mut pk, &mut sk));
    let (kept, link) = (keep(&sk), keep_link(&harness::seed::fixed::<32>("link", 0)));
    assert!(test_copy(p, &kept, &mldsa::hash::tr(&pk)).is_ok() && read_link(&link).is_ok());
    let dealt = split(p, &keys[0].terms, (&record.kems, &[9; 64], &keys[0].name), &kept, &[2; 64]).unwrap();
    let one =
        |j: usize, list| take(p, (&[9; 64], list), record.with(&keys[j]), &pk, &dealt[j], &[j as u8; 32]);
    let taken: Vec<_> = (0..p.n).map(|j| one(j, &[]).unwrap()).collect();
    assert!(one(0, &[taken[0].group().kid]).is_err() && holds(&taken[0], &keys[0], &dealt[0]));
    let digest = Box::new(handed(&taken[0]));
    assert!(matched(&dealt[0], 0, &digest[..]));
    if let Some(to) = to {
        taken.iter().for_each(|s| share(to, s));
        dealt.iter().for_each(|b| seek(to, "string", &b[GROUP_BYTES + 65..]));
        [&kept[32..64], &kept[128..1536], &kept[4032..], &link].iter().for_each(|b| seek(to, "kept", b));
        seek(to, "handed", &digest[..]);
        let parts = mldsa::encode::sk_decode(MlDsa65, &sk);
        for s in parts.s1[..5].iter().chain(&parts.s2[..6]) {
            let mut hat = *s;
            ring::ntt(&mut hat);
            [s, &hat].iter().for_each(|v| words(to, "key", &v[..]));
        }
    }
}

/// Batches with new and carried items, and signing. The first pass notes the secrets. In the second pass batches and a
/// signing among few holders also end early. It gives the first signature.
fn play(mut w: World, mut to: Option<&mut Needles>) -> Vec<u8> {
    let (n, second) = (w.parties.len(), to.is_none() && w.parties.len() < 7);
    if let Some(to) = &mut to {
        let group = w.parties[0].group().encode();
        w.parties.iter().map(Party::secrets).for_each(|x| share(to, x.0));
        w.parties.iter().map(Party::secrets).for_each(|x| set_up(to, x.1, &group));
    }
    w.coordinator.look_ahead = false;
    let sig = sign(&mut w, to.as_deref_mut());
    let mut m = meter(n);
    w.batch(&mut m, 3).unwrap();
    sign(&mut w, to);
    let rounds = m.of(harness::meter::Phase::Offline).rounds as usize;
    for step in [2, 3, rounds - 1, rounds].into_iter().filter(|_| second) {
        assert!(w.batch(&mut adding(n, step), 3).is_err());
    }
    for step in (1..3).filter(|_| second) {
        w.batch(&mut meter(n), 3).unwrap();
        assert!(w.sign(&mut adding(n, step), b"", b"n", 0).is_err());
        w.discard();
    }
    sig
}

/// World number i, on a thread of its own. World 3 has a joint mask.
fn world(i: usize, mut to: Option<&mut Needles>) -> Vec<u8> {
    let rows = [(Form::Exact, 1, 3, 3), (Form::Coarse, 2, 5, 1)].map(|r| Profile::row(r.0, r.1, r.2, r.3));
    let all = [rows[0], rows[1], Profile::packed(Form::Coarse, 2, 6), Profile::packed(Form::Exact, 3, 3)];
    let (p, seeds) = (all[i % 4].unwrap(), Seeds::Run(2));
    let w = match i {
        0..=2 => keys(&p, to.as_deref_mut()),
        #[cfg(feature = "sealed")]
        4 => World::generated(&mut meter(p.n), &p.with_seals(), Long::Aes, seeds).unwrap(),
        #[cfg(feature = "sealed")]
        5 => World::dealt(&p.with_seals(), Long::Keccak, seeds),
        _ => World::dealt(&p, Long::Aes, seeds),
    };
    play(w, to)
}

fn search() {
    let all = |note: bool| {
        let one = move |i| {
            let mut needles = Vec::new();
            (world(i, note.then_some(&mut needles)), needles)
        };
        let start = |i| std::thread::Builder::new().stack_size(64 << 20).spawn(move || one(i)).unwrap();
        let threads: Vec<_> = (0..if cfg!(feature = "sealed") { 6 } else { 4 }).map(start).collect();
        threads.into_iter().map(|t| t.join().unwrap()).unzip::<_, _, Vec<_>, Vec<_>>()
    };
    let (first_pass, needles) = all(true);
    let mut needles = needles.concat();
    needles.sort();
    needles.dedup();
    let mut near = vec![0; 1 << 17];
    needles.iter().for_each(|x| near[short_hash(&x.0) / 64] |= 1 << (short_hash(&x.0) % 64));
    let first = |kind| needles.iter().find(|x| x.1 == kind).map(|x| x.0.clone());
    let samples: Vec<_> = (0..KINDS.len()).map(first).collect();
    SOUGHT.set((needles, near)).unwrap();
    assert!(all(false).0 == first_pass, "both passes make the same batches");
    let found = FOUND.load(SeqCst);
    let named: Vec<_> = (0..KINDS.len()).filter(|k| found >> k & 1 == 1).map(|k| KINDS[k]).collect();
    assert!(named.is_empty(), "freed blocks hold {named:?}");
    // The control: one string of each kind is freed as it is.
    drop(samples);
    assert_eq!(FOUND.load(SeqCst), (1 << KINDS.len()) - 1);
}

#[test]
fn freed_blocks_hold_no_secret() {
    search();
}
