//! No block is freed with a sample of a secret in it, and what a step erases is gone from the blocks of the calls under
//! kept. A first run collects the samples, and a second one on the same seeds looks for them.
#![cfg(feature = "lab")]
#![allow(unsafe_code)]
mod common;

use common::{World, set_up};
use frazil::draw::OverRing;
use frazil::key::GROUP_BYTES;
use frazil::keygen::Keygen as Base;
use harness::{Meter, seed::Seeds};
use outside_tables::batch::Made;
use outside_tables::coordinator::{Schedule, Turn};
use outside_tables::forms::Both;
use outside_tables::key::{Host, Keygen, Share};
use outside_tables::order::Order;
use outside_tables::pairs::{self, Pairing, Pairs};
use outside_tables::profile::Profile;
use outside_tables::streams::{self, Label};
use outside_tables::view::Name;
use outside_tables::{Approval, hand};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long};
use seed_engine::name::Request;
use seed_engine::pieces::Pieces;
use seed_engine::{large, setup, wire};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed, Ordering::SeqCst};
use std::sync::{Mutex, OnceLock};

type Sample = ([u8; 32], &'static str);

static SOUGHT: OnceLock<Vec<Sample>> = OnceLock::new();
/// The first two bytes of samples.
static STARTS: [AtomicBool; 1 << 16] = [const { AtomicBool::new(false) }; 1 << 16];
static FREED: Mutex<Option<&str>> = Mutex::new(None);
/// While KEEP is set, blocks come from a room of their own, where a freed block is set to zero and serves no other.
static KEEP: AtomicBool = AtomicBool::new(false);
static START: AtomicUsize = AtomicUsize::new(0);
static USED: AtomicUsize = AtomicUsize::new(0);
const ROOM: usize = 1 << 28;

fn found(bytes: &[u8]) -> impl Iterator<Item = &'static str> {
    let sought = SOUGHT.get().map_or(&[][..], |x| x);
    let starts = |w: &&[u8]| STARTS[w[0] as usize + 256 * w[1] as usize].load(Relaxed) && w[..8] != [0; 8];
    let windows = bytes.windows(32).take_while(|_| !sought.is_empty()).filter(starts);
    let find = move |w: &[u8]| Some(sought[sought.binary_search_by(|x| x.0[..].cmp(w)).ok()?].1);
    // Samples of planes hold the low two bytes of each word.
    let low = |w: &[u8]| std::array::from_fn::<u8, 32, _>(|i| if i % 8 < 2 { w[i] } else { 0 });
    windows.filter_map(move |w| find(w).or_else(|| find(&low(w))))
}

struct Scan;
// SAFETY: blocks come from the system or from the room, with zeros. Unset bytes are read as they lie, outside Rust's rules.
unsafe impl GlobalAlloc for Scan {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !KEEP.load(SeqCst) {
            return unsafe { System.alloc_zeroed(layout) };
        }
        let at = USED.fetch_add(layout.size().next_multiple_of(64), SeqCst);
        let fits = at + layout.size() <= ROOM && layout.align() <= 64;
        if fits { (START.load(SeqCst) + at) as *mut u8 } else { std::ptr::null_mut() }
    }

    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let bytes = unsafe { std::slice::from_raw_parts_mut(at, layout.size()) };
        if let Some(name) = found(bytes).next() {
            FREED.lock().unwrap().get_or_insert(name);
        }
        if (at as usize).wrapping_sub(START.load(SeqCst)) < ROOM {
            bytes.fill(0);
        } else {
            unsafe { System.dealloc(at, layout) }
        }
    }
}
#[global_allocator]
static HEAP: Scan = Scan;

/// A call whose blocks lie in the room, in the second run.
fn kept<T>(on: bool, call: impl FnOnce() -> T) -> T {
    KEEP.store(on && SOUGHT.get().is_some(), SeqCst);
    let out = call();
    KEEP.store(false, SeqCst);
    out
}

/// In the second run, whether the live blocks of the room hold samples with these names.
#[track_caller]
fn holds(want: &[(&str, bool)]) {
    let room = unsafe { std::slice::from_raw_parts(START.load(SeqCst) as *const u8, USED.load(SeqCst)) };
    let all: Vec<_> = found(room).collect();
    for (name, held) in want.iter().filter(|_| SOUGHT.get().is_some()) {
        assert_eq!(all.contains(name), *held, "{name}");
    }
}

/// The samples, which the second run does not form again.
struct Samples(Vec<Sample>);

impl Samples {
    fn learn(&mut self, f: impl FnOnce(&mut Samples)) {
        if SOUGHT.get().is_none() {
            f(self);
        }
    }

    fn put(&mut self, name: &'static str, b: &[u8]) {
        assert!(b[..8] != [0; 8]);
        self.0.push((b[..32].try_into().unwrap(), name));
    }

    fn short(&mut self, name: &'static str, x: &[u32]) {
        self.put(name, &x.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
    }

    fn long(&mut self, name: &'static str, x: &[u64]) {
        self.put(name, &x.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
    }

    fn sums(&mut self, name: &'static str, x: &[u128]) {
        self.put(name, &x.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
    }

    /// Values in both widths.
    fn widths(&mut self, name: &'static str, x: &[u32]) {
        self.short(name, x);
        self.long(name, &x.iter().map(|&x| x as u64).collect::<Vec<_>>());
    }

    fn both(&mut self, name: &'static str, x: &Both) {
        self.long(name, &x.p[x.p.len() - 4..]);
        x.k.iter().take(2).for_each(|k| self.long(name, &k.0));
    }
}

const SEEDS: Seeds = Seeds::Run(3);
const S: u64 = 0b011;

/// A run for pair keys, in which the last party is refused at the end, beside runs that stop early.
fn pairing(p: &Profile, s: &mut Samples) {
    let (own, fresh) = (|j| SEEDS.get::<64>("lasting", j, 0), |j| SEEDS.get::<64>("fresh", j, 0));
    let key = |j| setup::kem_key(&own(j));
    let (kems, engine): (Vec<_>, Vec<_>) = ((0..6).map(key).collect(), (6..9).map(key).collect());
    let first = |j| Pairing::new(p, j, (&kems, &engine), &own(j), &fresh(j)).unwrap();
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..6).map(|j| kept(j == 0, || first(j))).unzip();
    holds(&[("own seed", true), ("fresh", true)]);
    drop(first(1));
    for round in 1..pairs::ROUNDS {
        let replies = pairs::relay(p, round, &sent).unwrap();
        drop(first(1).0.step(&replies[1]));
        let each = states.into_iter().zip(&replies).enumerate();
        (states, sent) = each.map(|(j, (x, b))| kept(j == 0, || x.step(b).unwrap())).unzip();
        holds(&[("own seed", round == 1), ("fresh", false), ("e", round == 1), ("pair key", round == 2)]);
    }
    let mut replies = pairs::relay(p, pairs::ROUNDS, &sent).unwrap();
    replies[5][0] ^= 1;
    let ends: Vec<_> = states.into_iter().zip(&replies).map(|(x, b)| x.finish(b)).collect();
    assert!(ends[0].is_ok() && ends[5].is_err());
    s.learn(|s| {
        for (j, end) in ends.iter().flatten().enumerate() {
            own(j).chunks(32).for_each(|x| s.put("own seed", x));
            fresh(j).chunks(32).for_each(|x| s.put("fresh", x));
            (0..6).filter(|&l| l != j).for_each(|l| s.put("pair key", &end.encode()[198 + 32 * l..][..32]));
            let ends = [j as u8, 5];
            let coins = hash::digest("frazil-outside/pairs-coins", &[&own(j), &fresh(j), end.run(), &ends]);
            let e = kem::encapsulate(kem::Set::MlKem1024, &kems[5], coins[..32].try_into().unwrap());
            s.put("coins", &coins[..32]);
            s.put("e", &e.unwrap().1[..]);
        }
    });
    drop(ends);
    holds(&[("pair key", false)]);
}

/// The parts of a stored share, and the pieces of its lock keys.
fn share(s: &mut Samples, share: &Share, keys: &Keys, pairs: &Pairs) {
    let (b, at, p) = (share.encode(), GROUP_BYTES + 161, pairs.profile());
    s.put("own key", &b[at - 96..at - 64]);
    s.put("digest", &b[at - 64..at]);
    s.put("stores", &hash::digest("frazil-outside/stores", &[&pairs.encode(), &keys.encode()]));
    [0, 3680, 4464, b.len() - at - 57].into_iter().for_each(|i| s.put("vectors", &b[at + i..]));
    s.widths("s_1", &wire::take_residues(&b[at..at + 3680], 1280).unwrap());
    s.long("gamma", &large::take(&b[at + 3680..at + 4464], 128).unwrap());
    let (count, bits) = (p.inner.small().m * 2816, p.inner.held());
    s.long("ring", &wire::take_wide(&b[at + 4464..b.len() - 57], count, bits).unwrap());
    keys.encode()[132..].chunks(32).take(4).for_each(|x| s.put("set-up", x));
    s.both("lock", &share.locks()[0]);
    s.sums("sums", &share.locks()[0].p.iter().map(|&x| x as u128).collect::<Vec<_>>());
    let mut pieces = Pieces::new(keys, &hash::digest("frazil-outside/lock", &[share.record().kid()]));
    for at in 0..pieces.sets().len() {
        let mut x = vec![0; 8];
        pieces.read(at, &[(0, 4)], &mut x);
        x.chunks(4).for_each(|x| s.long("pieces", x));
    }
}

/// One key generation. The first run plays that of the base on the same replies, for the lane that a helper erases.
fn generate(pairs: &[Pairs], keys: &[Keys], run: u64, s: &mut Samples) -> Option<Vec<Share>> {
    let (fresh, own) = (|a| SEEDS.get::<64>("keygen", a, run), |a| SEEDS.get::<32>("own", a, run));
    let (p, terms, tie) = (pairs[0].profile(), &keys[0].terms, pairs[0].tie());
    let first = |a: usize| Keygen::new(&keys[a], &pairs[a], &fresh(a)).unwrap();
    drop(first(0));
    let (mut states, sent): (Vec<_>, Vec<_>) = (0..3).map(|a| kept(a == 0, || first(a))).unzip();
    let mut host = Host::new(p, terms, &keys[0].name, &tie).unwrap();
    let mut replies = vec![host.round(&sent).ok()?];
    while !states[0].waits_for_verdict() {
        let step = |a: usize| kept(a == 0, || states[a].step(&keys[a], &replies.last()?[a]).ok());
        let sent: Vec<_> = (0..3).map(step).collect::<Option<_>>()?;
        replies.push(host.round(&sent).ok()?);
    }
    holds(&[("stores", true)]);
    let (last, before) = replies.split_last()?;
    let end =
        |(a, x): (usize, Keygen)| kept(a == 0, || x.finish(&keys[a], &pairs[a], &last[a], &own(a)).ok());
    let shares: Vec<_> = states.into_iter().enumerate().map(end).collect::<Option<_>>()?;
    s.learn(|s| {
        let kid = hash::digest("frazil-outside/stand-in", &[&p.encode(), &terms.encode(), &tie]);
        for a in 0..3 {
            let mut base = Base::named(&p.inner, &keys[a], &kid, &fresh(a)).unwrap().0;
            before.iter().for_each(|x| drop(base.step(&keys[a], &x[a]).unwrap()));
            s.short("lane", &base.finish(&keys[a], &last[a], &own(a)).unwrap().points().0[1]);
            share(s, &shares[a], &keys[a], &pairs[a]);
            fresh(a).chunks(32).chain([&own(a)[..]]).for_each(|x| s.put("fresh", x));
        }
    });
    holds(&[("stores", false), ("lane", false), ("s_1", true)]);
    Some(shares)
}

/// What a helper draws for attempt 0 and for eight kits in one slot.
fn sources(s: &mut Samples, keys: &Keys, p: &Profile, rid: &Digest) {
    let mut pieces = Pieces::new(keys, &hash::digest("frazil-outside/pieces", &[rid]));
    let (mut r, mut long, mut scaled) = ([0u32; 16], [0u128; 16], [0u32; 8]);
    let (n, big, strings) = (p.inner.ring(0), large::P as u128, p.wires()[0] + 1);
    for at in 0..pieces.sets().len() {
        let (set, mut x) = (pieces.sets()[at], vec![0; 128]);
        let (w, weight) = (OverRing::new(keys, 0).of(set)[0], streams::phi(set, keys.me, 0));
        pieces.read(at, &[(0, 64)], &mut x);
        s.long("pieces", &x);
        for k in 0..16 {
            let piece = (x[k / 2] >> (32 * (k % 2))) as u32;
            r[k] = r[k].wrapping_add(piece.wrapping_mul(w));
            long[k] += (((piece as u128 % (1 << n)) * big + (1 << (n - 1))) >> n) * weight as u128;
        }
        for i in 0..8 {
            pieces.read(at, &[((1 << 30) + 128 * i, 64)], &mut x);
            let piece = (((x[1] as u128 % big) << 22) + x[0] as u128 % big) / big;
            scaled[i] = scaled[i].wrapping_add((piece as u32).wrapping_mul(w));
            s.long("pieces", &x[strings..strings + 4]);
        }
    }
    s.widths("r", &r);
    s.widths("scaled", &scaled);
    s.sums("long", &long);
    s.long("u", &long.map(large::reduce_long));
}

/// What a batch has made, and what a hand-off hides for its last attempt and coin, which no list names.
fn made(s: &mut Samples, w: &mut World, (a, fresh): (usize, &[u8]), made: &Made, sent: &[u8]) {
    let (share, layer) = w.nodes[a].helper().own();
    let (own, lock, layer) = (share.encode(), share.locks()[0].clone(), layer.to_vec());
    let (p, name) = (&w.p, Name { rid: made.rid, kind: 0, index: 3 });
    made.x[3].iter().for_each(|x| s.long("planes", &[x[0], x[1], x[2], x[3]].map(|x| x & 0xffff)));
    s.long("made", &made.u[3]);
    s.both("wires", &made.wires[0]);
    s.sums("sums", &made.wires[0].p[1..].iter().map(|&x| x as u128).collect::<Vec<_>>());
    s.put("bits", &made.bits[0]);
    s.long("products", &lock.p.iter().map(|&x| large::mul(x, made.wires[0].p[0])).collect::<Vec<_>>());
    let input = [fresh, &own[GROUP_BYTES + 65..][..32], &[a as u8], &made.digest, &name.bytes()];
    s.put("seed", &hash::digest("frazil-outside/noise", &input));
    if a < 2 {
        let (mut tokens, mut seed, mut bytes) = (Both::zeros([6, 2]), Both::zeros([0, 1]), Vec::new());
        // Each helper makes all attempts, and keeps two of three.
        let keeps = |y| p.keepers_of(0, y).contains(&a) as usize;
        let rows = |y| 1568 * p.senders(0, y).contains(&a) as usize + 6272;
        let at = (0..3).map(|y| 2112 + keeps(y) * (3680 + 128) + rows(y)).sum::<usize>() + 2112;
        let mut y = wire::take_residues(&sent[at..at + 3680], 1280).unwrap();
        for j in p.numbers(S) {
            let (mut r, coin) = (vec![0; 1280], Label::Hand(Name { kind: 2, ..name }));
            streams::tokens(&layer[j], &name, (a, j), 0, &mut tokens.p, &mut tokens.k);
            streams::mix_k(&mut streams::stream(&layer[j], &coin, streams::SEED, a, j), &mut seed.k);
            streams::mix_q(
                &mut streams::stream(&layer[j], &Label::Hand(name), streams::LONG, a, j),
                &mut r,
                true,
            );
            s.short("stream", &r);
            y.iter_mut().zip(r).for_each(|(y, r)| *y = mldsa::ring::add(*y, r));
        }
        let mut cover = streams::cover(w.record.kid(), &name, a, (&tokens.p, &tokens.k[1]), 0);
        streams::mix_q(&mut cover, &mut y, true);
        let mut pad = hash::prf(&layer[1 - a], "frazil-outside/makers", &[&name.bytes(), &[4, 0, 1]]);
        streams::mix_q(&mut pad, &mut y, a == 1);
        s.short("nonce", &y);
        s.short("image", &frazil::view::times(w.record.group(), &y));
        s.both("tokens", &tokens);
        hand::put(&tokens, &mut bytes);
        s.put("tokens", &bytes);
        s.long("seed", &seed.k[0].0);
    }
}

/// A batch that all give up after one step, one that fails at helper 0, and one that passes.
fn batches(w: &mut World, keys: &[Keys], s: &mut Samples) -> Digest {
    let order = Order { counts: [4, 8, 4], short: true, turn: 0, signers: S };
    for number in 0.. {
        let fresh = |j| SEEDS.get::<64>("salt", j, number);
        let mut salts: Vec<_> = (0..3).map(|a| w.nodes[a].helper().salt(&fresh(a)).unwrap()).collect();
        salts.extend((3..5).map(|j| w.nodes[j].signer().salt(&fresh(j)).unwrap()));
        let request = w.coordinator.request(&order, &salts).unwrap();
        let rid = Request::decode(&request).unwrap().name(&[]);
        s.learn(|s| (0..5).for_each(|j| s.put("fresh", &fresh(j))));
        s.learn(|s| keys.iter().for_each(|k| sources(s, k, &w.p, &rid)));
        (3..5).for_each(|j| w.nodes[j].signer().join(&request).unwrap());
        let mut sent: Vec<_> = (0..3).map(|a| w.nodes[a].helper().join(&request).unwrap()).collect();
        for round in 0.. {
            let (mut replies, last) = w.coordinator.batch(&sent).unwrap();
            if last {
                let noise = |a| SEEDS.get::<48>("noise", a, 0);
                holds(&[("planes", true)]);
                for a in 0..3 {
                    let x = w.nodes[a].helper();
                    if SOUGHT.get().is_some() {
                        sent[a] = kept(a == 0, || x.verdict(&noise(a), &replies[a]).unwrap());
                        continue;
                    }
                    let all = x.made(&replies[a]).unwrap();
                    sent[a] = x.hand(&all, &noise(a));
                    s.put("fresh", &noise(a));
                    made(s, w, (a, &noise(a)), &all, &sent[a]);
                }
                holds(&["r", "u", "scaled", "wires", "planes", "made", "bits"].map(|x| (x, false)));
                holds(&["fresh", "nonce", "tokens", "seed"].map(|x| (x, false)));
                let told = w.coordinator.handed(&sent).unwrap();
                (3..5).for_each(|j| w.nodes[j].signer().take(&told[j - 3]).unwrap());
                return rid;
            }
            if number < 2 && round == 1 + number {
                replies[0].pop();
                assert!(number == 0 || w.nodes[0].helper().step(&replies[0]).is_err());
                (0..3).for_each(|a| w.nodes[a].helper().abandon());
                holds(&[("r", false), ("u", false), ("scaled", false)]);
                w.coordinator.fail();
                break;
            }
            let step = |a: usize| {
                kept(a == 0 && (round == 0 || number == 2), || w.nodes[a].helper().step(&replies[a]).unwrap())
            };
            sent = (0..3).map(step).collect();
            let drawn = [("r", true), ("u", true), ("scaled", true), ("wires", number == 2)];
            if round == 0 {
                holds(&drawn);
            }
        }
    }
    unreachable!()
}

/// One list up to Answer and Respond in one message, which the second signer refuses in the second run.
fn list(w: &mut World, pairs: &[Pairs], rid: Digest, s: &mut Samples) {
    let (p, record) = (w.p, w.record.clone());
    s.learn(|s| {
        for j in 3..5 {
            let layer: Vec<_> = (0..6).map(|l| pairs[j].layer_key(record.kid(), l)).collect();
            let (own, name) = ((&layer[..], j), Name { rid, kind: 0, index: 0 });
            let (key, kit) = (hand::keyed(&p, own, record.kid(), S), Label::Hand(Name { kind: 1, ..name }));
            s.short("key", &key.s1);
            [&key.wires, &key.products].into_iter().for_each(|x| s.both("key", x));
            s.both("kit", &hand::shares(&p, own, (&kit, streams::WIRES), &p.senders(0, 0), 0, p.wires()));
            s.both("kit", &hand::shares(&p, own, (&kit, streams::PRODUCTS), &[0, 1, 2], 0, p.products()));
            s.long("round", &hand::round(&p, own, &name, &p.senders(0, 0), 1));
            s.long("round", &hand::round(&p, own, &name, &[0, 1, 2], 4));
            for a in 0..3 {
                let (label, mut r) = (Label::Enrol(*record.kid(), S), vec![0; 1280]);
                streams::mix_q(&mut streams::stream(&layer[a], &label, streams::LONG, a, j), &mut r, true);
                s.short("stream", &r);
            }
        }
    });
    w.coordinator.reschedule(Schedule { width: 1, early: true, length: 2, least: 1 }).unwrap();
    let mut turn = w.coordinator.begin(S, b"", b"m").unwrap();
    for step in 0..4 {
        let (Turn::List(b) | Turn::Step(b)) = turn else { panic!("a message") };
        let mut sign = |j: usize, b: &[u8]| w.nodes[j].signer().sign(Approval::new(&record, S, b"", b"m"), b);
        let first = kept(true, || sign(3, &b).unwrap());
        holds(&[("key", true), ("kit", step == 1 || step == 2)]);
        if step == 3 {
            s.learn(|s| {
                let unsent = sign(4, &b).unwrap();
                let (answer, z) = unsent.split_at(unsent.len() - 3680);
                [answer, z].into_iter().for_each(|x| s.put("unsent", x));
                s.both("unsent", &hand::take(answer, [12, 4]).unwrap());
                s.short("unsent", &wire::take_residues(z, 1280).unwrap());
            });
            assert!(sign(4, &[&b[..], &[9; 12]].concat()).is_err());
            break;
        }
        let answers = [first, sign(4, &b).unwrap()];
        turn = w.coordinator.round(&answers).unwrap();
    }
    w.nodes[3].signer().withdraw();
    holds(&[("key", false)]);
}

fn run(s: &mut Samples) {
    let (p, mut m) = (Profile::row(3, 1, 3, 2).unwrap(), Meter::new(6).with_threaded_parties());
    pairing(&p, s);
    let (pairs, keys) = set_up(&mut m, &p, Long::Aes, SEEDS).unwrap();
    let shares = (0..8).find_map(|run| generate(&pairs, &keys, run, s)).unwrap();
    let macs: Vec<_> = (0..3).map(|a| shares[a].macs(&keys[a], &pairs[a]).unwrap()).collect();
    let (kid, told) = (*shares[0].record().kid(), shares[0].record().tell(&macs).unwrap());
    s.learn(|s| {
        for (j, l) in (0..6).flat_map(|j| (0..j).map(move |l| (j, l))) {
            s.put("pair key", &pairs[j].encode()[198 + 32 * l..][..32]);
            s.put("layer key", &pairs[j].layer_key(&kid, l));
        }
    });
    // Stored forms that load, and a share with a fill bit that is set.
    let mut torn = shares[0].encode();
    let at = torn.len() - 33;
    torn[at] |= 128;
    assert!(Share::decode(&p, &torn).is_err());
    let shares = shares.iter().map(|x| Share::decode(&p, &x.encode()).unwrap()).collect();
    let pairs: Vec<_> = pairs.iter().map(|x| Pairs::decode(&x.encode()).unwrap()).collect();
    let copies: Vec<_> = keys.iter().map(|x| Keys::decode(&x.encode()).unwrap()).collect();
    let mut w = World::of((shares, &told), keys, &pairs, SEEDS);
    w.enrol(&mut m, S).unwrap();
    let rid = batches(&mut w, &copies, s);
    list(&mut w, &pairs, rid, s);
}

#[test]
fn no_secret_is_freed_or_kept() {
    let search = || {
        let room = unsafe { System.alloc_zeroed(Layout::from_size_align(ROOM, 64).unwrap()) };
        assert!(!room.is_null());
        START.store(room as usize, SeqCst);
        let mut s = Samples(Vec::new());
        run(&mut s);
        s.0.sort();
        s.0.iter().for_each(|x| STARTS[x.0[0] as usize + 256 * x.0[1] as usize].store(true, SeqCst));
        let sample = s.0[7];
        SOUGHT.set(s.0).unwrap();
        run(&mut Samples(Vec::new()));
        assert_eq!(*FREED.lock().unwrap(), None);
        drop(std::hint::black_box([&[1], &sample.0[..]].concat()));
        assert_eq!(*FREED.lock().unwrap(), Some(sample.1));
    };
    std::thread::Builder::new().stack_size(64 << 20).spawn(search).unwrap().join().unwrap();
}
