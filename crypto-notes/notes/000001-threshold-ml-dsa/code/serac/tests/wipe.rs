//! No block of memory is freed with a piece of a set-up or of a key, or points of a nonce, a kit, a block or an attempt
//! in it.
#![cfg(feature = "lab")]
mod common;

use common::keys::{self, Record};
use common::{World, hand};
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::name::Request;
use seed_engine::prime::Six;
use serac::Party;
use serac::coordinator::{Turn, Want};
use serac::dealer::{self, Known};
use serac::key::{GROUP_BYTES, Share};
use serac::noise::Noise;
use serac::order::Name;
use serac::profile::Profile;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

/// The most and the fewest bytes of a sought string.
const LONG: usize = 48;
const SHORT: usize = 16;
/// The kinds of secrets.
const KINDS: [&str; 28] = [
    "origin", "keys", "layer", "s", "tags", "ring", "gamma", "own", "digest", "stored", "string", "key",
    "handed", "a", "u", "products", "screens", "factors", "blinds", "xi'", "bits", "w", "y", "zeta", "seed",
    "y'", "rest", "z",
];
const SIZES: [usize; 3] = [3, 4, 12];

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

fn residues(to: &mut Needles, kind: &str, v: &[F]) {
    v.chunks(64).for_each(|x| words(to, kind, &x.iter().flat_map(|x| x.0).collect::<Vec<_>>()));
}

fn both(to: &mut Needles, kind: &str, x: &(Six, K)) {
    planes(to, kind, &x.0.0);
    planes(to, kind, &x.1.0);
}

fn share(to: &mut Needles, s: &Share) {
    let ((s1, s2, ring, gamma), (over_f, over_k), b) = (s.points(), s.tags(), s.encode());
    s1.iter().chain(s2).for_each(|p| words(to, "s", p));
    over_f.iter().for_each(|v| residues(to, "tags", v));
    over_k.iter().flat_map(|v| v.iter()).for_each(|k| planes(to, "tags", &k.0));
    ring.iter().flat_map(|v| v.chunks(1280)).for_each(|v| planes(to, "ring", v));
    planes(to, "gamma", &gamma[..128]);
    seek(to, "own", &b[GROUP_BYTES + 1..][..32]);
    seek(to, "digest", &b[b.len() - 64..]);
    b[GROUP_BYTES + 33..b.len() - 129].chunks(736).for_each(|p| seek(to, "stored", p));
}

fn set_up(to: &mut Needles, k: &Keys, kid: &[u8]) {
    seek(to, "keys", &k.digest()[..]);
    for l in (0..k.terms.n).filter(|&l| l != k.me) {
        let mut layer = [0; 32];
        k.pair(l, "serac/layer", &[kid], &mut layer);
        seek(to, "keys", &k.pair_key(l));
        seek(to, "layer", &layer);
    }
    (0..1 << k.terms.n).filter_map(|set| k.seed(set)).for_each(|seed| seek(to, "keys", &seed));
}

/// All that the parties hold of the items and attempts that the coordinator knows.
fn items(to: &mut Needles, w: &World) {
    let (c, stages) = (&w.coordinator, w.parties[0].group().profile.cores.stages);
    let mut names: Vec<Name> = (0..=stages).flat_map(|part| c.free(part).0).collect();
    names.extend(c.ready().into_iter().flat_map(|x| x.1));
    for x in &w.parties {
        for y in names.iter().filter_map(|name| x.nonce(name)) {
            y.share.chunks(256).for_each(|p| words(to, "a", p));
            planes(to, "u", &y.u);
        }
        for b in names.iter().filter_map(|name| x.block(name)) {
            b.points.chunks(256).for_each(|p| words(to, "xi'", p));
            b.bits.iter().for_each(|v| planes(to, "bits", v));
        }
        for name in c.free(0).1 {
            x.blinds(&name.batch).iter().for_each(|b| both(to, "blinds", &(b.0, b.1)));
            let Some(kit) = x.kit(&name) else { continue };
            seek(to, "products", &kit.products[1..]);
            both(to, "screens", &kit.screens);
            kit.factors.iter().for_each(|f| both(to, "factors", f));
        }
        for a in c.ready().iter().filter_map(|of| x.attempt(of.0)) {
            a.0.w.iter().for_each(|v| planes(to, "w", v));
            a.0.y.chunks(256).for_each(|p| words(to, "y", p));
            residues(to, "zeta", &a.0.zeta.iter().map(|z| z.0).collect::<Vec<_>>());
            a.0.zeta.iter().for_each(|z| planes(to, "zeta", &z.1.0));
        }
    }
}

/// The seeds of the noise and y' for the attempts of the last batch.
fn noise(to: &mut Needles, w: &World, rid: &[u8; 64], fresh: &dyn Fn(usize) -> [u8; 48]) {
    let (g, ready) = (w.parties[0].group(), w.coordinator.ready());
    for ((of, names), &j) in ready.iter().flat_map(|x| w.signers.iter().map(move |j| (x, j))) {
        let (x, me, k) = (&w.parties[j], j as u8, of.1 as u8);
        let mut seed = hash::digest("serac/noise", &[&fresh(j), x.own(), &[me], rid, &[k]]);
        if x.secrets().1.sealed() {
            hash::prf(x.own(), "serac/seed", &[&g.kid, rid, &[me, k]]).squeeze(&mut seed);
        }
        let (mut y, mut low) = (Vec::new(), Vec::new());
        Noise::new(&g.profile).draw(&seed, &x.nonce(&names[0]).unwrap().share, &mut y, &mut low);
        if y == x.attempt(*of).unwrap().0.y {
            seek(to, "seed", &seed);
            low.chunks(256).for_each(|p| words(to, "y'", p));
        }
    }
}

/// The points of xi' - 16 c s_2 and the responses of the attempt in flight.
fn flight(to: &mut Needles, w: &World) {
    let Some((of, _, _, view, _)) = w.coordinator.current() else { return };
    let mut c = view.c;
    ring::ntt(&mut c);
    for &j in &w.signers {
        let x = &w.parties[j];
        x.rest(of).iter().flat_map(|v| v.chunks(256)).for_each(|p| words(to, "rest", p));
        let Some((a, _)) = x.attempt(of) else { continue };
        let weight = seed_engine::fq::lagrange(hand::set(&w.signers), j);
        for (s, y) in x.secrets().0.points().0.iter().zip(a.y.chunks(256)) {
            let shift = ring::multiply_out(&c, s);
            let z: Vec<_> = shift.iter().zip(y).map(|(&a, &b)| ring::add(ring::mul(weight, a), b)).collect();
            words(to, "z", &shift);
            words(to, "z", &z);
        }
    }
}

/// A batch by hand. With cut, the replies of this round from the end lose a byte, and all give the batch up.
fn batch(w: &mut World, want: Want, cut: Option<usize>, mut to: Option<&mut Needles>) -> usize {
    let (n, seeds, number) = (w.all.len(), w.seeds, w.batches.iter().sum::<u64>());
    let salts = w.salts(&mut meter(n), want).unwrap();
    let request = w.coordinator.request(want, SIZES[want as usize], &salts).unwrap();
    let fresh = |j| seeds.get("noise", j, number);
    let join = |(j, x): (usize, &mut Party)| x.join(&fresh(j), &request).unwrap();
    let mut sent: Vec<_> = w.parties.iter_mut().enumerate().map(join).collect();
    for round in 0.. {
        let (mut replies, last) = w.coordinator.batch(&sent).unwrap();
        replies.iter_mut().for_each(|r| r.truncate(r.len() - (cut == Some(round)) as usize));
        let step = |(x, b): (&mut Party, &Vec<u8>)| if last { x.verdict(b) } else { x.step(b) };
        let ends: Vec<_> = w.parties.iter_mut().zip(&replies).map(step).collect();
        if cut == Some(round) {
            assert!(ends.iter().all(Result::is_err));
            w.coordinator.fail();
            return round;
        }
        sent = ends.into_iter().map(Result::unwrap).collect();
        if last {
            w.coordinator.passed(&sent).unwrap();
            to.iter_mut().for_each(|to| items(to, w));
            let rid = Request::decode(&request).unwrap().name(&[]);
            to.iter_mut().filter(|_| want == Want::Attempts).for_each(|to| noise(to, w, &rid, &fresh));
            return round;
        }
    }
    unreachable!()
}

/// All steps run on the test's thread. On a pool, a moved state can carry what the driver left on another stack.
fn meter(n: usize) -> Meter {
    Meter::new(n).with_threaded_parties()
}

fn fill(w: &mut World, want: Want, to: &mut Option<&mut Needles>) {
    loop {
        let next = if want == Want::Attempts { w.coordinator.lacks(SIZES[0], SIZES[1]) } else { want };
        batch(w, next, None, to.as_deref_mut());
        if next == want {
            return;
        }
    }
}

/// Signs. With cut it ends at this step, where in the second pass the signers refuse the message after they have
/// formed their answers.
fn sign(w: &mut World, cut: Option<usize>, mut to: Option<&mut Needles>) {
    let message = [cut.map_or(9, |step| step as u8)];
    let mut turn = w.coordinator.begin(b"", &message).unwrap();
    loop {
        turn = match turn {
            Turn::Send(mut entries) => {
                let ends = cut == w.coordinator.current().map(|x| x.1);
                if ends && to.is_none() {
                    let a = hand::approval(w, &message);
                    entries.iter_mut().for_each(|e| e.push(9));
                    assert!(w.signers.iter().zip(&entries).all(|(&j, e)| w.parties[j].sign(&a, e).is_err()));
                    return;
                }
                let sent = hand::answers(w, &message, &entries).unwrap();
                to.iter_mut().for_each(|to| flight(to, w));
                if ends {
                    return;
                }
                w.coordinator.round(&sent).unwrap()
            }
            Turn::Signed(_) => return,
            Turn::Empty(want) => {
                fill(w, want, &mut to);
                w.coordinator.resume().unwrap()
            }
        }
    }
}

/// Batches and signing. In the second pass batches and signing also end early, from the same state as a run to the end
/// in the first pass. It gives the name of an attempt of the last batch.
fn play(make: &dyn Fn() -> World, mut to: Option<&mut Needles>) -> [u8; 64] {
    let (mut w, second) = (make(), to.is_none());
    if let Some(to) = &mut to {
        w.parties.iter().for_each(|x| share(to, x.secrets().0));
        w.parties.iter().for_each(|x| set_up(to, x.secrets().1, &x.group().kid));
    }
    let steps = w.parties[0].group().profile.cores.stages + 2;
    sign(&mut w, None, to.as_deref_mut());
    for step in 0..steps {
        sign(&mut make(), Some(step), to.as_deref_mut());
    }
    let mut w = make();
    for (i, want) in [Want::Kits, Want::Nonces, Want::Attempts].into_iter().enumerate() {
        let rounds = batch(&mut w, want, None, to.as_deref_mut());
        for cut in [rounds - 1, rounds].into_iter().filter(|_| second) {
            let mut twin = make();
            [Want::Kits, Want::Nonces][..i].iter().for_each(|&x| _ = batch(&mut twin, x, None, None));
            batch(&mut twin, want, Some(cut), None);
        }
    }
    w.coordinator.ready()[0].0.0
}

/// A key generation that passes, two that end early in the second pass, and in the plain form a deal.
fn keys_of(p: &Profile, mut to: Option<&mut Needles>) -> (Vec<Share>, Vec<Keys>) {
    let (n, seeds, second) = (p.cores.n, Seeds::Run(2), to.is_none());
    let (stored, record) = keys::set_up_on_kem(&mut meter(n), p, Long::Aes, seeds).unwrap();
    let mut steps = 0;
    let mut count = |_: &_, round, _: &mut _| steps = round;
    let run = |lie: keys::Lie| {
        keys::generate_on(&mut meter(n), &vec![*p; n], (&stored, &record.restarted()), seeds, 0, 0, lie)
    };
    let shares: Vec<_> = run(&mut count).unwrap().into_iter().map(Result::unwrap).collect();
    for at in [steps - 1, steps].into_iter().filter(|_| second) {
        let ends = run(&mut |_, round, replies| _ = replies[0].pop_if(|_| round == at));
        assert!(!ends.is_ok_and(|ends| ends[0].is_ok()));
    }
    if !stored[0].sealed() {
        deal(p, &stored, &record, &mut to);
    }
    (shares, stored)
}

fn deal(p: &Profile, stored: &[Keys], record: &Record, to: &mut Option<&mut Needles>) {
    let (known, first) = (Known { dealer: hash::digest("dealer", &[]), ..record.known(p) }, &stored[0]);
    let names = (&first.name, &known.dealer);
    let strings =
        (1..).find_map(|i| dealer::deal(p, &first.terms, &record.kems, names, &[i; 64]).ok()).unwrap();
    let take = |j: usize, held: &[_]| dealer::take(&known, held, &stored[j], &strings[j], &[j as u8; 32]);
    let taken: Vec<_> = (0..stored.len()).map(|j| take(j, &[]).unwrap()).collect();
    assert!(take(0, &[taken[0].group().kid]).is_err());
    assert!(dealer::holds(&known.dealer, &taken[0], first, &strings[0]));
    assert!(dealer::matched(&known.dealer, &strings[0], 0, &dealer::handed(&taken[0])[..]));
    if let Some(to) = to {
        taken.iter().for_each(|s| share(to, s));
        strings.iter().for_each(|b| seek(to, "string", &b[GROUP_BYTES + 1..]));
        seek(to, "origin", &known.dealer);
        seek(to, "handed", &dealer::handed(&taken[0])[..]);
        let key = common::clear::check(&taken);
        for s in key.s.chunks(256) {
            words(to, "key", &s.iter().map(|&x| x as u32).collect::<Vec<_>>());
            words(to, "key", &s.iter().map(|&x| ring::from_signed(x)).collect::<Vec<_>>());
        }
    }
}

fn search() {
    let all = |mut to: Option<&mut Needles>| {
        let rows = [common::forms(2, 3, 1, 2), common::forms(3, 4, 1, 2)].concat();
        let one = |p: &Profile| {
            let (shares, stored) = keys_of(p, to.as_deref_mut());
            let make = || {
                let copies = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
                World::of(copies, stored.iter().map(keys::again).collect(), Seeds::Run(2))
            };
            play(&make, to.as_deref_mut())
        };
        rows.iter().map(one).collect::<Vec<_>>()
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
