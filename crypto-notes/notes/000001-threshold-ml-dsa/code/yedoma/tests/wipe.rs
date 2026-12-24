//! No block of memory is freed with a piece of a set-up or of a key, or points of a part, a low part or a gate in it.
#![cfg(feature = "lab")]
mod common;

use common::keys::Record;
use common::{OWNER, World};
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::keys::{Keys, Long};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use yedoma::coordinator::Turn;
use yedoma::import::{handed, holds, keep, matched, split, take};
use yedoma::items::{Name, Near, Part};
use yedoma::key::{GROUP_BYTES, Share};
use yedoma::profile::Profile;
#[cfg(feature = "sealed")]
use yedoma::sealed::Seals;
use yedoma::{Approval, Party};

/// The most and the fewest bytes of a sought string.
const LONG: usize = 48;
const SHORT: usize = 16;
/// The kinds of secrets.
const KINDS: [&str; 21] = [
    "keys",
    "long",
    "short",
    "digest",
    "stored",
    "string",
    "key",
    "key mod p",
    "y",
    "summands",
    "own",
    "a",
    "b",
    "zeta",
    "lambda",
    "high",
    "low",
    "w1",
    "gate",
    "c s1",
    "z",
];

type Needles = Vec<(Vec<u8>, usize)>;

/// The sought strings in order, with their kinds, and a table that passes over most other places at once.
static SOUGHT: OnceLock<(Needles, Vec<bool>)> = OnceLock::new();
/// One bit for each kind that a freed block held.
static FOUND: AtomicU64 = AtomicU64::new(0);

fn short_hash(b: &[u8]) -> usize {
    (u64::from_le_bytes(b[..8].try_into().unwrap()).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 44) as usize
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
            for at in (0..bytes.len().saturating_sub(SHORT - 1)).filter(|&at| near[short_hash(&bytes[at..])])
            {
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

/// Notes the first, a middle and the last string of these bytes, at multiples of eight, unless it is nearly all zeros.
fn seek(to: &mut Needles, kind: &str, b: &[u8]) {
    let (kind, room) = (KINDS.iter().position(|k| *k == kind).unwrap(), b.len().saturating_sub(LONG) / 8);
    let all = [0, room / 2, room].map(|at| &b[8 * at..b.len().min(8 * at + LONG)]);
    let rich = |s: &&[u8]| s.len() >= SHORT && s[..8] != [0; 8] && s.iter().filter(|b| **b != 0).count() >= 6;
    to.extend(all.into_iter().filter(rich).map(|s| (s.to_vec(), kind)));
}

fn words(to: &mut Needles, kind: &str, v: &[u32]) {
    seek(to, kind, &v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
}

fn planes(to: &mut Needles, kind: &str, v: &[u64]) {
    seek(to, kind, &v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
}

fn share(to: &mut Needles, s: &Share) {
    let ((long, short), b) = (s.opened(), s.encode());
    long.chunks(256).for_each(|p| words(to, "long", p));
    short.iter().flat_map(|v| v.chunks(256)).for_each(|p| words(to, "short", p));
    seek(to, "digest", &b[b.len() - 64..]);
    b[GROUP_BYTES + 1..b.len() - 129].chunks(736).for_each(|p| seek(to, "stored", p));
}

fn set_up(to: &mut Needles, k: &Keys) {
    seek(to, "keys", &k.digest()[..]);
    (0..k.terms.n).filter(|&l| l != k.me).for_each(|l| seek(to, "keys", &k.pair_key(l)));
    (0..1 << k.terms.n).filter_map(|set| k.seed(set)).for_each(|seed| seek(to, "keys", &seed));
}

fn near(to: &mut Needles, x: &Near) {
    [("a", &x.a), ("b", &x.b), ("zeta", &x.zeta)].iter().for_each(|v| words(to, v.0, v.1));
    [("lambda", &x.lambda), ("high", &x.high), ("low", &x.low)].iter().for_each(|v| planes(to, v.0, v.1));
}

fn part(to: &mut Needles, x: &Part) {
    x.y.chunks(256).for_each(|p| words(to, "y", p));
    x.summands.iter().for_each(|v| words(to, "summands", v));
    words(to, "own", &x.own);
    near(to, &x.near);
}

/// All that the parties hold of the batches with ready attempts.
fn items(to: &mut Needles, w: &World) {
    let mut batches: Vec<_> = w.coordinator.ready().0.iter().map(|x| x.batch).collect();
    batches.dedup();
    for (x, batch) in w.parties.iter().flat_map(|x| batches.iter().map(move |b| (x, *b))) {
        for name in (0..256).map(|index| Name { batch, index }) {
            x.part(&name).iter().for_each(|p| part(to, p));
            x.gate(&name).iter().for_each(|g| words(to, "gate", &g.m));
            if let Some((low, _, fresh)) = x.attempt(&name) {
                low.w1.iter().for_each(|v| planes(to, "w1", v));
                near(to, &low.near);
                part(to, fresh);
            }
        }
    }
}

/// The points of c s_1 and of z for the present attempt of a run.
fn response(to: &mut Needles, x: &mut Party, attempts: &[Name]) {
    let Some((script, _)) = x.flight() else { return };
    let (c, a) = (script.tries[script.current].c, attempts[script.current]);
    let Some((_, kept, fresh)) = x.attempt(&a) else { return };
    let Some(kept) = x.part(&kept) else { return };
    let (y, long) = ([&kept.y[..], &fresh.y].concat(), x.secrets().0.opened().0);
    for (s, y) in long[..1280].as_chunks().0.iter().zip(y.chunks(256)) {
        let shift = ring::multiply(&c, s);
        words(to, "c s1", &shift);
        words(to, "z", &shift.iter().zip(y).map(|(&a, &b)| ring::add(a, b)).collect::<Vec<_>>());
    }
}

/// All steps run on the test's thread. On a pool, a moved state can carry what the driver left on another stack.
fn meter(n: usize) -> Meter {
    Meter::new(n).with_threaded_parties()
}

/// A meter that cuts the last byte off the replies of one step.
fn cutting(n: usize, step: usize) -> Meter {
    let mut m = meter(n);
    m.tamper(move |hop, mut b| {
        b.truncate(b.len() - (hop.step == step && !hop.from_party) as usize);
        Some(b)
    });
    m
}

fn sign(w: &mut World, mut to: Option<&mut Needles>) {
    let approval = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let (n, mut turn) = (w.parties.len(), w.coordinator.begin(b"", b"m").unwrap());
    while let Turn::Send(out) | Turn::Empty(out) = &turn {
        let answers: Vec<_> =
            (0..out.len()).map(|j| w.parties[j].sign(Some(&approval), &out[j]).unwrap()).collect();
        if let (Some(to), Some(live)) = (&mut to, w.coordinator.live()) {
            w.parties.iter_mut().for_each(|x| response(to, x, &live.0.attempts));
        }
        turn = if let Turn::Send(_) = turn {
            w.coordinator.round(&answers).unwrap()
        } else {
            w.batch(&mut meter(n), 3).unwrap();
            to.iter_mut().for_each(|to| items(to, w));
            w.coordinator.resume().unwrap()
        };
    }
}

/// A key generation, an import, batches and runs. The first pass notes the secrets. In the second pass a key
/// generation, a batch and a run also end early, on a short reply. It gives the name of an attempt of the last batch.
fn run(p: &Profile, mut to: Option<&mut Needles>) -> Name {
    let (n, seeds, second) = (p.n, Seeds::Run(2), to.is_none());
    let keys = common::keys::set_up(&mut meter(n), &common::terms(p, Long::Aes), seeds).unwrap();
    let (record, mut steps) = (Record::run(n, seeds), 0);
    let own = (&keys[..], &record);
    let mut count = |_: &_, round, _: &mut _| steps = round;
    let ends =
        common::keys::generate_with(&mut meter(n), &vec![*p; n], own, seeds, 0, 0, &mut count).unwrap();
    let shares: Vec<_> = ends.into_iter().map(|s| Share::decode(&s.unwrap().encode()).unwrap()).collect();
    for at in [steps - 1, steps].into_iter().filter(|_| second) {
        let mut lie = |_: &_, round, replies: &mut Vec<Vec<u8>>| {
            replies[0].pop_if(|_| round == at);
        };
        let ends = common::keys::generate_with(&mut meter(n), &vec![*p; n], own, seeds, 0, 0, &mut lie);
        assert!(!ends.is_ok_and(|ends| ends[0].is_ok()));
    }
    let (pk, sk) = common::stock_key(&[3; 32]);
    let dealt = split(p, &keys[0].terms, (&record.kems, OWNER, &keys[0].name), &keep(&sk), &[2; 64]).unwrap();
    let taken: Vec<_> =
        (0..n).map(|j| take(p, (OWNER, &[]), record.with(&keys[j]), &pk, &dealt[j]).unwrap()).collect();
    let used = take(p, (OWNER, &[taken[0].group().kid]), record.with(&keys[0]), &pk, &dealt[0]);
    assert!(used.is_err() && holds(&taken[0], &keys[0], &dealt[0]));
    assert!(matched(&dealt[0], 0, &handed(&taken[0])[..]));
    if let Some(to) = &mut to {
        keys.iter().for_each(|k| set_up(to, k));
        shares.iter().chain(&taken).for_each(|s| share(to, s));
        dealt.iter().for_each(|b| seek(to, "string", &b[GROUP_BYTES + 65..]));
        seek(to, "string", &sk[128..1536]);
        let parts = mldsa::encode::sk_decode(mldsa::Set::MlDsa65, &sk);
        for s in parts.s1[..5].iter().chain(&parts.s2[..6]) {
            words(to, "key", s);
            words(to, "key mod p", &s.map(|x| seed_engine::fp::sub(ring::add(x, 4), 4)));
        }
    }
    play(World::of(shares, keys, seeds), to)
}

/// The same from the first batch on.
fn signs(w: World, mut to: Option<&mut Needles>) -> Name {
    if let Some(to) = &mut to {
        w.parties.iter().for_each(|x| share(to, x.secrets().0));
        w.parties.iter().for_each(|x| set_up(to, x.secrets().1));
    }
    play(w, to)
}

fn play(mut w: World, mut to: Option<&mut Needles>) -> Name {
    let (n, second) = (w.parties.len(), to.is_none());
    sign(&mut w, to.as_deref_mut());
    w.coordinator.at_once = 2;
    sign(&mut w, to.as_deref_mut());
    w.discard();
    let mut m = meter(n);
    w.batch(&mut m, 3).unwrap();
    to.iter_mut().for_each(|to| items(to, &w));
    let rounds = m.of(harness::meter::Phase::Offline).rounds as usize;
    if second {
        assert!(w.sign(&mut cutting(n, 3), b"", b"n", 0).is_err());
    }
    for step in [rounds - 1, rounds] {
        w.discard();
        assert_eq!(w.batch(&mut if second { cutting(n, step) } else { meter(n) }, 3).is_err(), second);
        to.iter_mut().for_each(|to| items(to, &w));
    }
    w.discard();
    w.batch(&mut meter(n), 3).unwrap();
    to.iter_mut().for_each(|to| items(to, &w));
    w.coordinator.ready().0[0]
}

fn search() {
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, approval: true, ..Profile::least(1) };
    let all = |mut to: Option<&mut Needles>| {
        let plain = [Profile::least(2), Profile::packed(1), flat];
        let mut names = plain.map(|p| run(&p, to.as_deref_mut())).to_vec();
        names.push(signs(World::dealt(&Profile::least(4), Long::Aes, Seeds::Run(2)), to.as_deref_mut()));
        #[cfg(feature = "sealed")]
        for p in [Profile::least(1).under(Seals::All), Profile::packed(1).under(Seals::Lean)] {
            let w = World::generated(&mut meter(p.n), &p, Long::Aes, Seeds::Run(2)).unwrap();
            names.push(signs(w, to.as_deref_mut()));
        }
        names
    };
    let mut needles = Vec::new();
    let last = all(Some(&mut needles));
    needles.sort();
    needles.dedup();
    let mut near = vec![false; 1 << 20];
    needles.iter().for_each(|x| near[short_hash(&x.0)] = true);
    let first = |kind| needles.iter().find(|x| x.1 == kind).map(|x| x.0.clone());
    let samples: Vec<_> = (0..KINDS.len()).map(first).collect();
    SOUGHT.set((needles, near)).unwrap();
    assert!(all(None) == last, "both passes make the same batches");
    let found = FOUND.load(SeqCst);
    let named: Vec<_> = (0..KINDS.len()).filter(|k| found >> k & 1 == 1).map(|k| KINDS[k]).collect();
    assert!(named.is_empty(), "freed blocks hold {named:?}");
    // The control: one string of each kind is freed as it is.
    drop(samples);
    assert_eq!(FOUND.load(SeqCst), (1 << KINDS.len()) - 1);
}

#[test]
fn freed_blocks_hold_no_secret() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(search).unwrap().join().unwrap();
}
