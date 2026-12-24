//! A pool with helpers ahead leaves no value of the kinds below in a freed block, when it signs, is refused or is
//! closed, and a restart drops it. The search takes 16 bytes of each value, so it misses shorter blocks. It leaves out
//! the stack, the engine for coins, the keys of locks, and most values that a step turns in place into its message.
#[allow(dead_code)]
mod common;
use common::{Fail, Source, ahead, keys};
use glaze::draw::Draw;
use glaze_helped::Abort;
use glaze_helped::ahead::{Coordinator, Pool, Shape};
use glaze_helped::key::Key;
use glaze_helped::nonce::{self, Samplers};
use glaze_helped::rows::{self, Kind};
use harness::meter::Hop;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::keccak::Stream;
use mldsa::ring;
use pingo::engine::ext::Ext;
use pingo::field::Fe;
use pingo::hash::{self, number};
use pingo::names::{KAPPA_SIZES, SD, challenge, commit as commit_of, input, statement};
use pingo::params::{SIZES, at, centre};
use pingo::seeds::{BIT, lagrange, mask_of};
use pingo::{latent, relation, stream, wire};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};

/// The last seven stand under the secret coin alone.
const KINDS: [&str; 41] = [
    "pair key",
    "share",
    "pad of cells",
    "response before its masks",
    "seed of a block",
    "a",
    "salt",
    "shut leaf",
    "sd",
    "latent",
    "nonce",
    "sums of bits",
    "scores",
    "kappa",
    "entry",
    "mask",
    "point of a mask",
    "blind",
    "coin",
    "screen",
    "factor",
    "point of a sum of series bits",
    "limbs of such a sum",
    "blind in L",
    "screen in L",
    "factor in L",
    "planes",
    "planes of bits",
    "Y",
    "value of the pool",
    "value for a kappa",
    "value of a series",
    "value in L",
    "entry at a checker",
    "power",
    "mask of a power",
    "blind of Verdict",
    "kept message of Verdict",
    "polynomial on the powers",
    "mask of the second part",
    "claim",
];

/// Values with the number of their kind.
#[derive(Default)]
struct Marks(Vec<(u128, usize)>);
type Messages = Vec<(Hop, Vec<u8>)>;

static MARKS: [OnceLock<Marks>; 2] = [const { OnceLock::new() }; 2];
/// The list of marks that is in use, counted from 1.
static WATCH: AtomicUsize = AtomicUsize::new(0);
static FOUND: AtomicU64 = AtomicU64::new(0);

struct Search;

#[allow(unsafe_code)]
// SAFETY: each call passes its layout to the system's allocator, and a block is read only while it is owned.
// Blocks start as zeros, but the search reads bytes that may be unset, outside the language's rules.
unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        if let Some(Marks(marks)) = WATCH.load(Relaxed).checked_sub(1).and_then(|i| MARKS[i].get()) {
            let bytes = unsafe { std::slice::from_raw_parts(at, block.size()) };
            let words = bytes.windows(16).map(|w| u128::from_le_bytes(w.try_into().unwrap()));
            for w in words.filter(|&w| w != 0) {
                let from = marks.partition_point(|m| m.0 < w);
                for m in marks[from..].iter().take_while(|m| m.0 == w) {
                    FOUND.fetch_or(1 << m.1, Relaxed);
                }
            }
        }
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

fn found() -> Vec<&'static str> {
    let bits = FOUND.swap(0, Relaxed);
    (0..KINDS.len()).filter(|k| (bits >> k) & 1 == 1).map(|k| KINDS[k]).collect()
}

fn head(bytes: &[u8]) -> u128 {
    u128::from_le_bytes(bytes[..16].try_into().unwrap())
}

fn bytes(x: &Ext) -> Vec<u8> {
    let mut out = Vec::new();
    x.encode(&mut out);
    out
}

impl Marks {
    fn raw(&mut self, kind: &str, x: u128) {
        self.0.push((x, KINDS.iter().position(|&k| k == kind).unwrap()));
    }

    fn prime(&mut self, kind: &str, x: Fe) {
        self.raw(kind, head(&x.encode()));
    }

    fn binary(&mut self, kind: &str, x: Ext) {
        self.raw(kind, head(&bytes(&x)));
    }
}

/// The message of a step toward a party or from it.
fn message(all: &Messages, phase: Phase, step: usize, party: usize, from_party: bool) -> &[u8] {
    &all.iter().find(|m| m.0 == Hop { phase, step, party, from_party }).unwrap().1
}

fn over(u: u8) -> u8 {
    (1..=255).find(|&x| Ext::small(x).times(&Ext::small(u)) == Ext::small(1)).unwrap()
}

/// The first 32 bytes of the stream of each held set, with the weight of the set over the bytes.
fn pieces(key: &Key, label: &str, name: &[u8]) -> Vec<([u8; 32], Ext)> {
    let s = key.seeds();
    let piece = |i: usize| {
        let mut x = [0; 32];
        stream::one(label, &s.seeds[i], s.groups[i], name).squeeze(&mut x);
        let places = (1..6u8).filter(|u| (s.sets[i] >> (u - 1)) & 1 == 1);
        (x, places.fold(Ext::small(1), |w, u| w.scale(u ^ (s.me as u8 + 1)).scale(over(u))))
    };
    (0..s.sets.len()).map(piece).collect()
}

/// A holder's point of the first value of a stream in the second field.
fn twin(key: &Key, label: &str, name: &[u8]) -> Ext {
    pieces(key, label, name).iter().fold(Ext::ZERO, |sum, (x, w)| sum.plus(&Ext::decode(x).times(w)))
}

/// The first word of each stream of bits, with the slots of the signers that its set lacks.
fn slots(key: &Key, label: &str, name: &[u8]) -> Vec<(u64, Ext)> {
    let kept =
        |set: u32| (0..4).filter(|x| (set >> (x % 3)) & 1 == 0).map(|x| 0xffff << (16 * x)).sum::<u64>();
    let all = pieces(key, label, name).into_iter().zip(&key.seeds().sets);
    all.map(|((x, w), &set)| (head(&x) as u64 & kept(set), w)).collect()
}

/// Its point of Y for the first attempt.
fn y(key: &Key, label: &str, name: &[u8]) -> Ext {
    let packed = |x: u64| (0..3).map(|a| (x >> (16 * a) & 8191) << (13 * a)).sum();
    let each =
        slots(key, label, name).into_iter().map(|(x, w)| Ext::of_words(&[packed(x), 0, 0, 0]).times(&w));
    each.fold(Ext::ZERO, |sum, x| sum.plus(&x))
}

/// The sum of the words whose weight has bit c.
fn plane(words: impl Iterator<Item = (u128, Ext)>, c: usize) -> u128 {
    words.filter(|x| bytes(&x.1)[4 * c] == 1).fold(0, |sum, x| sum ^ x.0)
}

/// A value times the weight of the holder's place in the second field.
fn term(key: &Key, x: Ext) -> Ext {
    let me = key.place() as u8 + 1;
    (1..6u8).filter(|&l| l != me).fold(x, |x, l| x.scale(l).scale(over(l ^ me)))
}

/// Its points of values modulo P that are drawn over all sets.
fn common(key: &Key, label: &str, name: &[u8], count: usize) -> Vec<Fe> {
    key.seeds().known(label, name, &[], count).points.fields.clone()
}

/// The stream under the pair key with another place.
fn with(key: &Key, other: usize, label: &str, name: &[u8]) -> Stream {
    let j = key.order()[other];
    stream::one(label, &key.links()[j], 1 << key.party() | 1 << j, name)
}

/// The sums of a signer's hand pads with both helpers, in both fields.
fn hand(key: &Key, pid: &[u8; 64], kind: u8, at: usize, count: usize) -> (Vec<Fe>, [Ext; 2]) {
    let (mut prime, mut binary) = (vec![Fe::ZERO; count], [Ext::ZERO; 2]);
    for helper in 3..5 {
        let name = [&input(pid, &[key.order()[helper], key.party()])[..], &[kind], &number(at)].concat();
        let (mut s, mut x) = (with(key, helper, "pingo/helped-hand-p", &name), [0; 64]);
        prime.iter_mut().for_each(|sum| *sum = *sum + hash::field(&mut s));
        with(key, helper, "pingo/helped-hand-l", &name).squeeze(&mut x);
        binary = [binary[0].plus(&Ext::decode(&x)), binary[1].plus(&Ext::decode(&x[32..]))];
    }
    (prime, binary)
}

/// The masked entries of a signer's proof.
fn masked(key: &Key, all: &Messages, coin: bool) -> Vec<i128> {
    let proof = message(all, Phase::Online, 2, key.party(), true);
    let end = proof.len() - 2 - 32 * if coin { 30 } else { 19 };
    wire::unpack_masked(&proof[160..end], &SIZES, key.group().d.extra).unwrap()
}

/// What a signer draws for its blocks, but for what the call of attempt 0 in block 0 shows.
fn of_blocks(key: &Key, names: [[u8; 64]; 3], seeds: Seeds, all: &Messages, out: &mut Marks) {
    let ([pid, _, tr], g, i) = (names, key.group(), key.party());
    let turn = key.turns()[0].as_ref().unwrap();
    let words = |x: &[u32]| head(&x[..4].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>());
    let c = challenge(&message(all, Phase::Online, 3, i, false)[4..52]).0;
    key.links().iter().for_each(|x| out.raw("pair key", head(x)));
    out.raw("share", words(&turn.share[0]));
    for b in 0..4 {
        let draw = |e: u8, x: [u8; 32]| {
            Draw::new("pingo/draw", &[&key.links()[i], &pid, &number(b), &number(i), &[e], &x])
        };
        let seed = draw(3, seeds.get("roots", i, 0)).key();
        let fresh = if b == 0 { seeds.get("commit", i, 0) } else { [9; 32] };
        let (mut fix, mut commit, mut sd) = (draw(4, seed), draw(5, fresh), [0; SD]);
        let early = key.seeds().known("pingo/early", &input(&pid, &[b / 2, i]), &SIZES[..258], 0);
        commit.fill(&mut sd);
        out.raw("seed of a block", head(&seed));
        out.raw("mask", early.ints[0] as u128);
        for k in 0..2 {
            let (fixed, salt) = (latent::fix(&mut fix), fix.key());
            // A public list of places can hold two small numbers, and holds no negative one.
            let at = fixed.a.iter().position(|&x| x < -16).unwrap();
            out.raw("a", head(&fixed.a.map(i64::to_le_bytes)[at..].concat()));
            if (b, k) != (0, 0) {
                out.raw("salt", head(&salt));
                out.raw("shut leaf", (fixed.a[0] as i128 + early.ints[0]) as u128);
            }
            let latent = latent::draw(&mut commit, &fixed, &latent::twist(&tr, b, k, i));
            let samplers = Samplers::new(&g.d.row);
            let y = nonce::build(&mut commit, &samplers, &g.public, &turn.shape, &latent.g[..256]);
            out.raw("latent", latent.g[0] as u128);
            out.raw("nonce", words(&glaze::fips::reduce(&y.y[0])));
            if (b, k) == (0, 0) {
                let mut response = ring::multiply(&c, &turn.share[0]);
                ring::add_assign(&mut response, &glaze::fips::reduce(&y.y[0]));
                out.raw("response before its masks", words(&response));
            }
        }
        let sums = key.seeds().bit_sums(&input(&pid, &[b]), 3, key.place(), 1)[0];
        out.raw("sums of bits", head(&sums.map(u16::to_le_bytes).concat()));
        if b > 0 {
            out.raw("sd", head(&sd));
            out.raw("pad of cells", words(&commit_of(&input(&pid, &[b, i]), &sd, 2).1));
        }
    }
}

/// A signer's kappa, scores, product and masks in the block that signs. Small scores are too plain to tell from chance.
fn of_call(key: &Key, pid: &[u8; 64], all: &Messages, coin: bool, out: &mut Marks) {
    let (i, folds) = (key.party(), if coin { 41 } else { 19 });
    let late = key.seeds().known("pingo/late", &input(pid, &[0, i]), &SIZES[258..], folds);
    let product = masked(key, all, coin)[at::PRODUCT] - late.ints[at::PRODUCT - 258];
    out.raw("kappa", key.turns()[0].as_ref().unwrap().shape.kappa[0] as u128);
    out.raw("entry", product as u128);
    out.raw("entry", head(&Fe::signed(product).encode()) ^ (product > 0) as u128);
    out.raw("mask", late.ints[at::PRODUCT - 258] as u128);
    out.raw("mask", key.seeds().known("pingo/kappa", &input(pid, &[0, i]), &KAPPA_SIZES, 0).ints[0] as u128);
    out.prime("mask", late.fields[0]);
    if coin {
        [30, 39].iter().for_each(|&x| out.prime("mask of the second part", late.fields[x]));
    }
    let sums = key.seeds().bit_sums(&input(pid, &[0]), 3, key.place(), 2);
    let sent = message(all, Phase::Online, 1, i, true);
    let score = |k: usize| {
        let n = u16::from_le_bytes([sent[2 * k], sent[2 * k + 1]]).wrapping_add(mask_of(&sums[k]));
        (n << 3) as i16 as i64 >> 3
    };
    if score(0).abs() + score(1).abs() > 20 && score(0).min(score(1)) < 0 {
        out.raw("scores", head(&[score(0), score(1)].map(i64::to_le_bytes).concat()));
    }
}

/// The first place of the right side of the claim that a signer keeps for its second part. It reads no sum of bits.
fn of_claim(key: &Key, names: [[u8; 64]; 3], ct: &[u8; 64], all: &Messages, out: &mut Marks) {
    let ([pid, _, tr], i, masked) = (names, key.party(), masked(key, all, true));
    let [sent, proof, call] =
        [(1, true), (2, true), (3, false)].map(|x| message(all, Phase::Online, x.0, i, x.1));
    let chi = &proof[proof.len() - 962..][..2];
    let name = [&statement(&input(&pid, &[0, i]), ct, 0, &call[4..52])[..], &[0, 0], chi].concat();
    let mut s = hash::xof("pingo/fold", &[&[0], &name, &sent[..2], &relation::as_bytes(&masked)]);
    s.squeeze(&mut [0; 64]);
    let b: Vec<_> = (0..relation::EQUATIONS).map(|_| hash::field(&mut s)).collect();
    let early = key.seeds().known("pingo/early", &input(&pid, &[0, i]), &SIZES[..258], 0);
    let late = key.seeds().known("pingo/late", &input(&pid, &[0, i]), &SIZES[258..], 41);
    let masks = [&early.ints[..], &late.ints].concat();
    let x: Vec<_> = (0..masked.len()).map(|e| Fe::signed(masked[e] - masks[e] + centre(e))).collect();
    let kappa = key.turns()[0].as_ref().unwrap().shape.kappa.map(|x| Fe::signed(x as i128));
    let (c, rotation) = (challenge(&call[4..52]).1, latent::twist(&tr, 0, 0, i).matrix());
    let st = relation::Statement { name: &name, c: &c, rotation: &rotation, shift: 0, sent: 0 };
    let claim = relation::claim(&key.group().d, st, &b, &x, &kappa, &[Fe::ZERO; 13], Fe::ZERO);
    out.prime("claim", claim.y[0]);
}

/// A signer's values at some places of pool, series and block, less its hand pads, and an entry that it checks.
fn of_places(key: &Key, first: &Key, pid: &[u8; 64], all: &Messages, coin: bool, out: &mut Marks) {
    let (weight, blind) = (lagrange(5)[key.place()], term(key, twin(key, "pingo/helped-blind-l", pid)));
    let (one, (pads, twins)) =
        (weight * common(key, "pingo/helped-blind-p", pid, 1)[0], hand(key, pid, 0, 0, 385));
    let name = input(pid, &[0, first.party()]);
    let masks = key.seeds().points(0, "pingo/kappa", &name, &KAPPA_SIZES, 0);
    let sent = first.turns()[0].as_ref().unwrap().shape.kappa[0] as i128
        + first.seeds().known("pingo/kappa", &name, &KAPPA_SIZES, 0).ints[0];
    let (held, value) = (one - pads[0], one * masks.ints[0] - pads[1]);
    [held, value].iter().for_each(|&x| out.prime("value of the pool", x));
    out.prime("value for a kappa", Fe::signed(sent) * held - value);
    out.binary("value in L", blind.plus(&twins[0]));
    let (places, of_u) = if coin { (96, 17) } else { (343, at::U) };
    for s in 0..2 {
        let (name, (pads, twins)) = (input(pid, &[s]), hand(key, pid, 1, s, 3 * places + 3));
        let early = key.seeds().points(0, "pingo/early", &input(pid, &[s, first.party()]), &SIZES[..258], 0);
        let value = one * early.ints[at::U] - pads[of_u];
        let [a, nu] = ["pingo/helped-screen-p", "pingo/helped-factor-p"].map(|x| common(key, x, &name, 1)[0]);
        [value, weight * nu * a - pads[3 * places]].iter().for_each(|&x| out.prime("value of a series", x));
        let [a, nu] = ["pingo/helped-screen-l", "pingo/helped-factor-l"].map(|x| twin(key, x, &name));
        out.binary("value in L", blind.times(&y(key, "pingo/helped-series", &name)).plus(&twins[0]));
        out.binary("value in L", term(key, nu.times(&a)).plus(&twins[1]));
        if s == 0 {
            let sent = Fe::signed(masked(first, all, coin)[at::U] + centre(at::U));
            out.prime("entry at a checker", sent * held - value);
        }
    }
    let pad = hand(key, pid, 2, 0, 0).1[0];
    out.binary("value in L", blind.times(&y(key, BIT, &input(pid, &[0]))).plus(&pad));
}

/// A holder's points of the powers, with masks, blinds and the polynomial of column 0 on them.
fn of_powers(key: &Key, pid: &[u8; 64], all: &Messages, out: &mut Marks) {
    let (weight, mut g) = (lagrange(5)[key.place()], *pid);
    let mut mu = vec![[common(key, "pingo/helped-blind-p", pid, 1)[0]; 2]];
    for r in 1..32 {
        let (count, reply) =
            (if r < 31 { 2 } else { 1 }, message(all, Phase::Offline, r + 1, key.party(), false));
        let reply = &reply[reply.len() - 32 * count..];
        let masks = common(key, "pingo/helped-power-mask", &input(pid, &[r]), count);
        let point = |s: usize| Fe::decode(reply[32 * s..32 * s + 32].try_into().unwrap()).unwrap() + masks[s];
        mu.push([point(0), point(count - 1)]);
        masks.iter().for_each(|&x| out.prime("mask of a power", x));
        g = hash::digest("pingo/helped-power-chain", &[&number(r), &g, reply]);
    }
    mu[1..31].iter().flatten().for_each(|&x| out.prime("power", x));
    let blinds = common(key, "pingo/helped-power-blind", &g, 5);
    blinds.iter().for_each(|&x| out.prime("blind of Verdict", x));
    let mut kept = weight * blinds[key.place()] * mu[31][0];
    for other in (0..5).filter(|&p| p != key.place()) {
        let name = input(&g, &[key.place()]);
        let pad = hash::field(&mut with(key, other, "pingo/helped-power-verdict", &name));
        kept = if other > key.place() { kept + pad } else { kept - pad };
    }
    out.prime("kept message of Verdict", kept);
    // The polynomial with the value 1 at 0 and 0 at 1 to 15.
    let mut node = [Fe::ZERO; 16];
    node[0] = Fe::ONE;
    for l in 1..16 {
        (1..16).rev().for_each(|u| node[u] = node[u] - node[u - 1] * Fe::small(l).inverse());
    }
    for s in 0..2 {
        let sum = (0..16).fold(Fe::ZERO, |sum, u| sum + node[u] * mu[u][s]);
        out.prime("polynomial on the powers", weight * sum);
    }
}

/// A holder's points of blinds, coins, screens, factors, masks, Y and sums of series bits.
fn of_points(key: &Key, pid: &[u8; 64], out: &mut Marks) {
    let blind = common(key, "pingo/helped-blind-p", pid, 1)[0];
    [blind, lagrange(5)[key.place()] * blind].iter().for_each(|&x| out.prime("blind", x));
    let blind = twin(key, "pingo/helped-blind-l", pid);
    [blind, term(key, blind)].iter().for_each(|&x| out.binary("blind in L", x));
    for s in 0..2 {
        let name = input(pid, &[s]);
        out.prime("coin", common(key, "pingo/helped-first-coin", &name, 1)[0]);
        out.prime("screen", common(key, "pingo/helped-screen-p", &name, 1)[0]);
        out.prime("factor", common(key, "pingo/helped-factor-p", &name, 1)[0]);
        out.binary("screen in L", twin(key, "pingo/helped-screen-l", &name));
        out.binary("factor in L", twin(key, "pingo/helped-factor-l", &name));
        out.binary("Y", y(key, "pingo/helped-series", &name));
        let (whole, bits) =
            (pieces(key, "pingo/helped-screen-l", &name), slots(key, "pingo/helped-series", &name));
        let of_bits = |c| plane(bits.iter().map(|x| (x.0 as u128, x.1)), c);
        for c in 0..7 {
            let (whole, low, high) =
                (plane(whole.iter().map(|x| (head(&x.0), x.1)), c), of_bits(c), of_bits(c + 1));
            (whole != 0).then(|| out.raw("planes", whole));
            (low != 0 && high != 0).then(|| out.raw("planes of bits", low | high << 64));
        }
        let name = input(pid, &[s, key.order()[0]]);
        let late = key.seeds().points(0, "pingo/late", &name, &SIZES[258..], 19);
        let early = key.seeds().points(0, "pingo/early", &name, &SIZES[..258], 0);
        [early.ints[3], late.ints[20], late.fields[5]].iter().for_each(|&x| out.prime("point of a mask", x));
    }
    let name = input(pid, &[0, key.order()[0]]);
    out.prime("point of a mask", key.seeds().points(0, "pingo/kappa", &name, &KAPPA_SIZES, 0).ints[9]);
    let (s, point) = (key.seeds(), |u: usize| Fe::signed(u as i128 - key.place() as i128));
    let weight = |i: usize| {
        let places = (0..5).filter(|u| (s.sets[i] >> u) & 1 == 1);
        places.fold(Fe::ONE, |w, u| w * point(u) * Fe::small(u as u64 + 1).inverse())
    };
    let bits = slots(key, "pingo/helped-series", &input(pid, &[0]));
    let read =
        |l: usize| (0..s.sets.len()).filter(|&i| (bits[i].0 >> l) & 1 == 1).map(weight).collect::<Vec<_>>();
    let sum = |l: usize| read(l).iter().fold(Fe::ZERO, |sum, &w| sum + w).encode();
    // A sum of few public weights can be such a weight, so these marks span two sums that are no small numbers.
    let span = |l: usize| head(&[&sum(l)[24..], &sum(l + 1)[..8]].concat());
    let wide = |x: &u128| [40, 104].iter().all(|at| ![0, 255].contains(&((x >> at) as u8)));
    (0..12).map(span).filter(wide).for_each(|x| out.raw("point of a sum of series bits", x));
    for l in (0..12).filter(|&l| read(l).len() > 1 && read(l + 1).len() > 1) {
        let top: u64 = read(l).iter().map(|w| w.words()[3] >> 32).sum();
        let low: u64 = read(l + 1).iter().map(|w| w.words()[0] & 0xffff_ffff).sum();
        (top >> 8 != 0 && low >> 8 != 0)
            .then(|| out.raw("limbs of such a sum", top as u128 | (low as u128) << 64));
    }
}

/// A meter that keeps all messages, and changes the one with this number.
fn meter(number: usize, change: fn(&mut Vec<u8>)) -> (Meter, Rc<RefCell<Messages>>) {
    let (mut m, all) = (Meter::new(5), Rc::new(RefCell::new(Vec::new())));
    let kept = all.clone();
    m.tamper(move |hop, mut x| {
        if kept.borrow().len() == number {
            change(&mut x);
        }
        kept.borrow_mut().push((hop, x.clone()));
        Some(x)
    });
    (m, all)
}

#[test]
fn freed_blocks_hold_no_point() {
    let (plan, seeds) = (ahead::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap()), Seeds::Fixed("cheats"));
    let stores = keys::deal(&plan, &seeds.get("deal", 0, 0)).unwrap().0;
    let own = keys::keys(&stores, &[0, 1, 2, 3, 4], &[0, 2, 3]);
    for coin in [false, true] {
        let shape = Shape { coin, series: 2, blocks: 2, attempts: 2 };
        let pool = |m: &mut Meter| ahead::pool(m, &own, shape, Source::Middle(0), seeds, 0, &|_, _| {});
        // One block signs, one is refused after Commit with values ahead, one is closed, and the pool is dropped.
        let play = || {
            let (mut m, all) = meter(usize::MAX, |_| {});
            let mut run = pool(&mut m).unwrap();
            run.sign(&mut m, b"ctx", b"msg").unwrap();
            for p in run.pools.iter_mut().flatten() {
                p.ahead(1).unwrap();
                p.commit(&[2, 0], &[9; 32]).unwrap();
                p.score(&[2, 0], &[9; 32]).unwrap_err();
                p.close(3);
            }
            (run.coordinator.names().map(|x| *x), run.content, all.take())
        };
        let ((names, ct, all), mut marks) = (play(), Marks::default());
        for key in &own {
            of_points(key, &names[0], &mut marks);
            if coin {
                of_powers(key, &names[0], &all, &mut marks);
            }
            if key.place() < 3 {
                of_blocks(key, names, seeds, &all, &mut marks);
                of_call(key, &names[0], &all, coin, &mut marks);
                of_places(key, &own[0], &names[0], &all, coin, &mut marks);
            }
            if key.place() < 3 && coin {
                of_claim(key, names, &ct, &all, &mut marks);
            }
        }
        marks.0.sort();
        let control: Vec<u8> = marks.0.iter().flat_map(|x| x.0.to_le_bytes()).collect();
        MARKS[coin as usize].get_or_init(|| marks);
        WATCH.store(1 + coin as usize, Relaxed);
        drop(control);
        assert_eq!(found(), KINDS[..if coin { 41 } else { 34 }], "the control sees each kind");
        assert!(play().0 == names);
        assert_eq!(found(), [""; 0], "a whole run");
        // A signer and a helper get a short message, and one with a changed bit, at each step but some of the engines.
        let some = |hop: &Hop| {
            hop.phase == Phase::Online || !(3..27).contains(&hop.step) || hop.step.is_multiple_of(8)
        };
        for (number, (hop, x)) in all.iter().enumerate() {
            if hop.from_party || ![2, 4].contains(&hop.party) || x.is_empty() || !some(hop) {
                continue;
            }
            let run = |change| {
                let mut m = meter(number, change).0;
                let signed = pool(&mut m).and_then(|mut run| run.block(&mut m, b"ctx", b"msg"));
                assert_eq!(found(), [""; 0], "a change at {hop:?}");
                signed
            };
            assert!(matches!(run(|x| x.truncate(x.len() - 1)), Err(Fail::Party(..))), "{hop:?}");
            let _ = run(|x| *x.last_mut().unwrap() ^= 1);
            // In the long requests of a block this byte lies in the own cm, an sd, a path or a second part.
            if hop.phase == Phase::Online && x.len() > 100 {
                let _ = run(|x| x[100] ^= 1);
            }
        }
        WATCH.store(0, Relaxed);
    }
}

/// After a restart a holder has its store and no pool. Old requests find no state, and a new pool has another name.
#[test]
fn a_restart_drops_pools() {
    let (plan, seeds) =
        (ahead::plan(&rows::find(Kind::Triangle, true, 5, 3).unwrap()), Seeds::Fixed("restart"));
    let (mut m, shape) = (Meter::new(5), Shape { coin: true, series: 3, blocks: 1, attempts: 2 });
    let made = keys::generated(&mut m, &plan, seeds);
    let (set, signers) = ahead::sets(&plan, 0);
    let own = keys::keys(&made.stores, &set, &signers);
    let mut old = ahead::pool(&mut m, &own, shape, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
    old.sign(&mut m, b"", b"before").unwrap();
    let load = |d: &Vec<u8>| keys::load(&made.description, d, &made.certificate).unwrap();
    let stores: Vec<_> = made.disks.iter().map(load).collect();
    let new = keys::keys(&stores, &set, &signers);
    let (mut c, request) = Coordinator::new(new[0].group().clone(), &set, &signers, shape).unwrap();
    let name =
        |k: &Arc<Key>, run| Pool::name(k.clone(), &request, [3, 1, 2], &seeds.get("name", k.party(), run));
    let list = c.named(&own.iter().map(|k| name(k, 0).unwrap().1).collect::<Vec<_>>()).unwrap();
    assert_eq!(c.names()[0], old.coordinator.names()[0]);
    assert_eq!(name(&new[0], 1).unwrap().0.commit(&[2, 0], &[1; 32]), Err(Abort::Refused));
    assert_eq!(name(&new[0], 1).unwrap().0.start(&list), Err(Abort::Refused));
    assert!(name(&new[0], 0).unwrap().0.start(&list).is_ok(), "the twin: the old bytes give the old name");
    let mut next = ahead::pool(&mut m, &new, shape, Source::Middle(0), seeds, 1, &|_, _| {}).unwrap();
    assert_ne!(next.coordinator.names()[0], old.coordinator.names()[0]);
    next.sign(&mut m, b"", b"after").unwrap();
}
