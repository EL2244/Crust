//! Each pad serves once, and each wrap, lock and weight reads what it must, beside a second forming from the text.
#![cfg(feature = "lab")]
mod common;

use common::hand::*;
use common::{World, forms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::{Stream, ring};
use seed_engine::fq::{self, F};
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Long;
use seed_engine::prime::{self, P, Six};
use seed_engine::program::{Family, Parties, Plan, Program, Ring, Wire, members};
use seed_engine::{draw, hash, wire};
use serac::answer::OPEN;
use serac::coordinator::{Turn, Want};
use serac::deposits::{Both, Places, of_nonces, of_pool};
use serac::items::{Blinds, Kit, Nonce};
use serac::party::{CLOSE, ENTRY, START};
use serac::profile::{Kind, Profile};
use serac::view::{FIRST, Limits};
use serac::{Approval, rule};
use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

type Cell = (usize, usize, usize);
type Lie = fn(usize, &mut [u8]);

const SLOTS: Cell = (3, 4, 1);
const ALONE: Cell = (2, 3, 1);

const TOP: Lie = |step, reply| reply[100] ^= (step == 0) as u8;
const LOW: Lie = |step, reply| reply[0] ^= (step == 1) as u8;
/// D moves by one, which most kits judge as they judge D.
const NEAR_D: Lie = |step, reply| {
    if step == 2 {
        let (at, mut out) = (reply.len() - 7, Vec::new());
        wire::put_wide(&mut out, &[prime::add(prime::take(&reply[at..], 1).unwrap()[0], 1)], 49);
        reply[at..].copy_from_slice(&out);
    }
};

/// A part of a message: bytes that add bit by bit, residues modulo q (also of two blocks in one run), or residues modulo
/// P in groups of a given size.
#[derive(Clone, Copy)]
enum Part {
    Bits(usize),
    Low(usize),
    Blocks(usize, usize),
    Wide(usize, usize),
}

/// The head of a difference, up to its sign.
fn head(values: Vec<u64>, modulus: u64) -> Vec<u64> {
    let values: Vec<_> = values.into_iter().take(11).collect();
    values.iter().map(|x| (modulus - x) % modulus).collect::<Vec<_>>().min(values)
}

/// The pads of a message, part by part: the padded form less the bare one.
fn pads(parts: &[Part], padded: &[u8], bare: &[u8]) -> Vec<Vec<u64>> {
    let (mut out, mut at) = (Vec::new(), 0);
    for &part in parts {
        let len = match part {
            Part::Bits(len) => len,
            Part::Low(count) => wire::bytes(count, 23),
            Part::Blocks(first, second) => wire::bytes(first + second, 23),
            Part::Wide(groups, size) => wire::bytes(groups * size, 49),
        };
        let (a, b) = (&padded[at..at + len], &bare[at..at + len]);
        match part {
            Part::Bits(_) => out.push(K::decode(a).plus(&K::decode(b)).0.to_vec()),
            Part::Low(count) => {
                let [a, b] = [a, b].map(|x| wire::take_residues(x, count).unwrap());
                out.push(head((0..count).map(|i| ring::sub(a[i], b[i]) as u64).collect(), mldsa::Q as u64));
            }
            Part::Blocks(first, second) => {
                let [a, b] = [a, b].map(|x| wire::take_residues(x, first + second).unwrap());
                let gap = |from, to| (from..to).map(|i: usize| ring::sub(a[i], b[i]) as u64).collect();
                out.push(head(gap(0, first), mldsa::Q as u64));
                out.extend((second > 0).then(|| head(gap(first, first + second), mldsa::Q as u64)));
            }
            Part::Wide(groups, size) => {
                let [a, b] = [a, b].map(|x| prime::take(x, groups * size).unwrap());
                let gap: Vec<_> = (0..a.len()).map(|i| prime::sub(a[i], b[i])).collect();
                out.extend(gap.chunks(size).map(|x| head(x.to_vec(), P)));
            }
        }
        at += len;
    }
    assert!(at == padded.len() && at == bare.len());
    out
}

fn repeats(all: &[Vec<u64>]) -> usize {
    all.len() - all.iter().collect::<HashSet<_>>().len()
}

/// A step of signing: its number, the digest that its pads read, and the messages of all signers.
type Step = (usize, Digest, Vec<Vec<u8>>);

const CONTEXT: &[u8] = b"context";

/// The digest of the step in flight as sections 4 and 6 give it, from that of the step before and the entries to a
/// signer. A kit names one of these pools.
fn specified_view(w: &World, d: &Digest, pools: &[Digest], message: &[u8], entries: &[u8]) -> Digest {
    let (p, (of, step)) =
        (w.parties[0].group().profile, w.coordinator.current().map(|x| (x.0, x.1)).unwrap());
    if step == 0 {
        let formatted = [&[0, CONTEXT.len() as u8], CONTEXT, message].concat();
        let message = hash::digest("serac/message", &[&formatted]);
        return hash::digest("serac/view", &[&of.0, &[of.1 as u8], &message]);
    }
    // Entries that close, the reply with the sums of tags after its common part, and Next with the name of a kit.
    let from = ENTRY * (1 + entries.chunks(ENTRY).take_while(|e| e[0] == CLOSE).count());
    let tags = 64 * (p.kind == Kind::First && step == p.cores.stages + 1) as usize;
    let (rest, kit) = entries.split_at(entries.len() - 10 * (step == p.cores.stages) as usize);
    let common = &rest[from..rest.len() - ENTRY - tags];
    if step == p.cores.stages + 2 {
        return hash::digest("serac/opened", &[d, common]);
    }
    let d = hash::digest("serac/reply", &[d, common]);
    match pools.iter().find(|pool| !kit.is_empty() && pool[..8] == kit[..8]) {
        Some(pool) => hash::digest("serac/kit", &[&d, pool, &kit[8..]]),
        None => d,
    }
}

/// All steps up to the end of this many releases, and the count of steps before Answer at which the coordinator holds
/// another digest.
fn steps(w: &mut World, message: &[u8], releases: usize) -> (Vec<Step>, usize) {
    let (p, mut out, mut view, mut other) = (w.parties[0].group().profile, Vec::new(), [0; 64], 0);
    let last = p.cores.stages + 1 + (p.kind == Kind::First) as usize;
    let approval = Approval::new(w.parties[0].group(), set(&w.signers), CONTEXT, message).unwrap();
    let names = |w: &World| w.coordinator.free(0).1.iter().map(|kit| kit.batch).collect::<Vec<_>>();
    let mut pools = names(w);
    let mut turn = w.coordinator.begin(CONTEXT, message).unwrap();
    while out.iter().filter(|x: &&Step| x.0 == last).count() < releases {
        turn = match turn {
            Turn::Send(entries) => {
                let (step, held) = w.coordinator.current().map(|x| (x.1, x.2)).unwrap();
                view = specified_view(w, &view, &pools, message, &entries[0]);
                other += (step <= p.cores.stages + 1 && view != held) as usize;
                let sign = |(&j, e): (&usize, &Vec<u8>)| w.parties[j].sign(&approval, e).unwrap();
                out.push((step, view, w.signers.iter().zip(&entries).map(sign).collect()));
                w.coordinator.round(&out[out.len() - 1].2).unwrap()
            }
            Turn::Signed(_) => w.coordinator.begin(CONTEXT, message).unwrap(),
            Turn::Empty(want) => {
                w.fill(&mut Meter::new(p.cores.n), want, SIZES).unwrap();
                pools.extend(names(w));
                w.coordinator.resume().unwrap()
            }
        }
    }
    (out, other)
}

fn messages(cell: Cell, without: u64, message: &[u8], releases: usize) -> (World, Vec<Step>) {
    let mut w = world(cell, "once", without);
    let out = steps(&mut w, message, releases).0;
    (w, out)
}

/// A generated key with a full pool.
fn generated(p: &Profile, label: &'static str) -> World {
    let mut m = Meter::new(p.cores.n);
    let mut w = World::generated(&mut m, p, Long::Aes, Seeds::Fixed(label)).unwrap();
    w.coordinator.look_ahead = false;
    w.batch(&mut m, Want::Kits, SIZES[2]).unwrap();
    w.fill(&mut m, Want::Attempts, SIZES).unwrap();
    w
}

/// Locks open only if signers and coordinator hold one view.
#[test]
fn views_are_as_specified() {
    for (t, n, stages) in [(2, 3, 1), (3, 3, 1), (2, 3, 3), (3, 4, 3)] {
        for p in forms(t, n, 1, stages) {
            let mut w = generated(&p, "views");
            assert!(steps(&mut w, b"m", 3).1 == 0 && w.coordinator.counts.passed > 0);
        }
    }
}

/// The twins, each of which leaves one input out.
#[test]
fn views_read_message_reply_and_kit() {
    for cell in [SLOTS, ALONE] {
        let other = |without| steps(&mut world(cell, "views", without), b"m", 1).1 > 0;
        assert_eq!([0, rule::MESSAGE, rule::VIEW, rule::KIT_NAME].map(other), [false, true, true, true]);
    }
}

/// The pads of signer j in a step as the specification gives them, for a signer whose pads all have one sign.
fn specified(w: &World, j: usize, step: usize, view: &Digest) -> Vec<Vec<u64>> {
    let (group, q) = (w.parties[j].group(), mldsa::Q as u64);
    let blocks = group.profile.parts(set(&w.signers));
    let own: Vec<_> = blocks.iter().filter(|b| b.2 >> j & 1 == 1).collect();
    let among = |set: u32, label, number: &[u8]| {
        let one = |l: usize| {
            let mut key = [0; 32];
            w.parties[j].secrets().1.pair(l, "serac/layer", &[&group.kid], &mut key);
            hash::prf(&key, label, &[&group.kid, view, &[number, &[j.min(l) as u8, j.max(l) as u8]].concat()])
        };
        members(set & !(1 << j)).into_iter().map(one).collect::<Vec<_>>()
    };
    let all = |label, number: &[u8]| among(set(&w.signers), label, number);
    let k = |s: &mut [Stream]| s.iter_mut().fold(K::ZERO, |x, s| x.plus(&K::draw(s))).0.to_vec();
    let f = |s: &mut [Stream]| s.iter_mut().fold(F::ZERO, |x, s| x.plus(&F::draw(s))).0.map(u64::from);
    let f = |s: &mut [Stream]| head(f(s).to_vec(), q);
    let six = |s: &mut [Stream]| s.iter_mut().fold(Six::default(), |x, s| x.plus(&Six::draw(s)));
    let six = |s: &mut [Stream]| head(six(s).0.to_vec(), P);
    let low = |mut s: Vec<Stream>| {
        let (mut sum, mut pad) = (vec![0; 11], [0; 11]);
        for s in &mut s {
            hash::residues(s, &mut pad);
            (0..11).for_each(|i| sum[i] = (sum[i] + pad[i] as u64) % q);
        }
        head(sum, q)
    };
    let mask =
        || head(vec![all("serac/mask", &[0]).iter_mut().fold(0, |x, s| prime::add(x, prime::draw(s)))], P);
    // In these cells a pair shares one block.
    match (group.profile.kind, step) {
        (_, 0) => own.iter().map(|b| k(&mut among(b.2, "serac/top", &[0]))).collect(),
        (_, 1) => own.iter().map(|b| low(among(b.2, "serac/stage", &[0]))).collect(),
        (Kind::Second, 2) => {
            own.iter().map(|b| low(among(b.2, "serac/stage", &[1]))).chain([mask()]).collect()
        }
        (Kind::Second, _) => {
            let mut s = all("serac/release-pad", &[0]);
            let [a, b] = [0; 2].map(|_| [k(&mut s), f(&mut s), six(&mut s), k(&mut s)]);
            [&a[..3], &b[..3], &a[3..], &b[3..], &[low(all("serac/response", &[0]))]].concat()
        }
        (_, 2) => {
            let mut tag = all("serac/tag", &[3 - j as u8]);
            vec![low(all("serac/stage", &[1])), mask(), f(&mut tag), k(&mut tag)]
        }
        (_, 3) => vec![six(&mut all("serac/open-p", &[])), k(&mut all("serac/open-k", &[]))],
        _ => {
            let (mut s, mut t) = (all("serac/answer-p", &[]), all("serac/answer-k", &[]));
            vec![six(&mut s), six(&mut s), k(&mut t), k(&mut t), low(all("serac/answer-mask", &[]))]
        }
    }
}

/// All pads of the last signer, and at 2 of 3 those of the other signer's tags, beside their specified values. Pads
/// change no sum, so both runs take one path.
fn signing(cell: Cell, without: u64, message: &[u8], releases: usize) -> [Vec<Vec<u64>>; 2] {
    let [(w, padded), (_, bare)] =
        [0, rule::PADS].map(|off| messages(cell, without | off, message, releases));
    let (p, last, mut out) = (w.parties[0].group().profile, cell.0 - 1, [Vec::new(), Vec::new()]);
    let blocks = p.parts(set(&w.signers));
    let own: Vec<_> = blocks.iter().filter(|b| b.2 >> (cell.1 - 1) & 1 == 1).collect();
    let (k, f, six) = (Part::Bits(32), Part::Low(11), Part::Wide(1, 6));
    assert_eq!(padded.len(), bare.len());
    for ((step, view, a), (_, _, b)) in padded.iter().zip(&bare) {
        let stage = Part::Blocks(own[0].1, own[1..].iter().map(|b| b.1).sum());
        let parts = match (cell, step) {
            (_, 0) => own.iter().map(|b| Part::Bits(Limits::new(&p).top_bytes(b))).collect(),
            (_, 1) => vec![stage],
            (SLOTS, 2) => vec![stage, Part::Wide(1, 1)],
            (SLOTS, _) => vec![k, f, six, k, f, six, k, k, Part::Low(1280)],
            (_, 2) => vec![stage, Part::Wide(1, 1), f, k],
            (_, 3) => vec![six, k],
            _ => vec![Part::Wide(2, 6), k, k, Part::Low(1280)],
        };
        out[0].extend(pads(&parts, &a[last], &b[last]));
        out[1].extend(specified(&w, cell.1 - 1, *step, view));
        if (cell, *step) == (ALONE, 2) {
            out[0].extend(pads(&parts, &a[0], &b[0]).split_off(2));
            out[1].extend(specified(&w, 1, 2, view).split_off(2));
        }
    }
    out
}

/// Steps, attempts, releases, keepers and receivers of tags.
#[test]
fn no_pad_of_signing_serves_twice() {
    for cell in [SLOTS, ALONE] {
        let [all, specified] = signing(cell, 0, b"m", 3);
        assert!(all.len() > 40 && repeats(&all) == 0, "{cell:?}: {} of {}", repeats(&all), all.len());
        assert!(all == specified);
    }
}

/// The twin: with no message in the view, a second run on the same seeds repeats the pads of its first top.
#[test]
fn two_messages_take_other_pads() {
    let both = |without| repeats(&[b"m", b"n"].map(|m| signing(SLOTS, without, m, 1)[0].clone()).concat());
    assert!(both(0) == 0 && both(rule::MESSAGE) > 1);
}

#[test]
fn two_attempts_of_a_batch_take_other_pads() {
    let tops = |without, second: usize| {
        let mut w = world(SLOTS, "attempts", without | rule::ONCE);
        let ready = w.coordinator.ready();
        assert_eq!(ready[0].0.0, ready[1].0.0);
        [0, second].map(|i| {
            let start = [&[START], &ready[i].0.0[..8], &[ready[i].0.1 as u8]].concat();
            answers(&mut w, b"m", &vec![start; 3]).unwrap().remove(2)
        })
    };
    let seen = [1, 0].map(|second| {
        let (padded, bare) = (tops(0, second), tops(rule::PADS, second));
        repeats(&[0, 1].map(|i| pads(&[Part::Bits(256); 2], &padded[i], &bare[i])).concat())
    });
    assert_eq!(seen, [0, 2]);
}

/// Five sign, and three open each block. If a pair read its stream anew for each block, the pads of the middle openers
/// of all blocks would cancel.
#[test]
fn the_pads_of_a_pair_differ_from_block_to_block() {
    let run = |without, step| {
        let mut w = world((5, 7, 2), "blocks", without);
        let entries = until(&mut w, b"m", step).unwrap();
        (answers(&mut w, b"m", &entries).unwrap(), w.parties[0].group().profile, w.signers)
    };
    let cancel = |without, step| {
        let ((padded, p, signers), bare) = (run(without, step), run(rule::PADS, step).0);
        let (blocks, mut sum) = (p.parts(set(&signers)), [0; 150]);
        for b in 0..5 {
            let j = (b + 1) % 5;
            let own = |to| blocks[..to].iter().filter(|x| x.2 >> signers[j] & 1 == 1).map(|x| x.1).sum();
            let (from, count): (usize, usize) = (own(b), own(5));
            if step == 0 {
                // In two stages a place takes one byte of the top.
                (0..150).for_each(|i| sum[i] ^= (padded[j][from + i] ^ bare[j][from + i]) as u32);
            } else {
                let [x, y] = [&padded, &bare].map(|m| wire::take_residues(&m[j], count).unwrap());
                (0..150).for_each(|i| sum[i] = ring::add(sum[i], ring::sub(x[from + i], y[from + i])));
            }
        }
        sum.iter().filter(|x| **x == 0).count()
    };
    assert!(cancel(0, 0) < 8 && cancel(0, 1) == 0 && cancel(rule::PADS_GO_ON, 1) == 150);
}

/// What helper 0 deposits for two pools, each with two kits and two batches of two nonces.
fn deposits(without: u64) -> Vec<Both> {
    let mut w = World::dealt(&Profile::row(2, 3, 1, 2).unwrap(), Long::Aes, Seeds::Fixed("hands"));
    w.parties.iter_mut().for_each(|p| p.leave_out(without));
    let mut out = Vec::new();
    for want in [Want::Kits, Want::Nonces, Want::Nonces].repeat(2) {
        let (last, mut m) = (Rc::new(RefCell::new(Vec::new())), Meter::new(3));
        let seen = last.clone();
        m.tamper(move |hop, bytes| {
            if hop.party == 0 && hop.from_party {
                seen.replace(bytes.clone());
            }
            Some(bytes)
        });
        w.batch(&mut m, want, 2).unwrap();
        let items = if want == Want::Kits {
            vec![Places::Pool, Places::Kit(0), Places::Kit(1)]
        } else {
            vec![Places::Nonce([0; 64], 0); 2]
        };
        let (sent, mut at) = (last.take(), 0);
        for places in items {
            let mut x = Both::zeros(places.sizes(2));
            x.add(&sent[at..at + places.bytes(2)]).unwrap();
            out.push(x);
            at += places.bytes(2);
        }
        assert_eq!(at, sent.len());
    }
    out
}

/// Places, kits, nonces, batches and pools. The twin is a second run with no pads, whose differences are all zero.
#[test]
fn no_hand_pad_serves_twice() {
    let bare = deposits(rule::HANDS);
    let seen = [0, rule::HANDS].map(deposits).map(|sent| {
        let mut all = Vec::new();
        for (a, b) in sent.iter().zip(&bare) {
            all.extend(a.p.iter().zip(&b.p).map(|(x, y)| x.minus(y).0.to_vec()));
            all.extend(a.k.iter().zip(&b.k).map(|(x, y)| x.plus(y).0.to_vec()));
        }
        (all.len(), repeats(&all))
    });
    let count = 2 * (130 + 2 * 68 + 4 * 256);
    assert_eq!(seen, [(count, 0), (count, count - 2)]);
}

/// The deposits for items of zeros are their pads, and the index of an item takes two bytes.
#[test]
fn the_hand_pads_of_a_large_pool_differ_and_are_as_specified() {
    let p = Profile::row(2, 3, 1, 2).unwrap();
    let w = World::dealt(&p, Long::Aes, Seeds::Fixed("zeros"));
    let (signers, preparers, screens) = (6, 7, (Six::default(), K::ZERO));
    let kit = |_| Kit {
        signers,
        preparers,
        slot: 0,
        mask: 0,
        products: [0; 64],
        screens,
        factors: vec![screens; 2],
    };
    let nonce = |_| Nonce { signers, preparers, share: Vec::new(), u: vec![0; 256] };
    let (kits, nonces): (Vec<_>, Vec<_>) = ((0..1024).map(kit).collect(), (0..2).map(nonce).collect());
    let (layer, pool, batch, zero) = ([[0; 32], [1; 32], [2; 32]], [3; 64], [4; 64], Blinds::default());
    let pads = |places: Places, batch: &Digest, tail: [u8; 3]| {
        let (mut x, mut out) = (Both::zeros(places.sizes(2)), Vec::new());
        for l in [1, 2] {
            let label = [&[0, l as u8], &tail[..]].concat();
            let [mut s, mut t] = ["serac/hand-p", "serac/hand-k"]
                .map(|name| hash::prf(&layer[l], name, &[&pool, batch, &label]));
            x.p.iter_mut().for_each(|x| *x = x.plus(&Six::draw(&mut s)));
            x.k.iter_mut().for_each(|x| *x = x.plus(&K::draw(&mut t)));
        }
        x.encode(&mut out);
        out
    };
    let seen = [0, rule::HANDS].map(|without| {
        let own = (w.parties[0].secrets().0, &Limits::without(&p, without));
        let (sent, more) = (
            of_pool(own, &layer, &pool, &zero, &kits),
            of_nonces(own, &layer, &pool, &zero, &batch, &nonces),
        );
        let (first, rest) = sent.split_at(Places::Pool.bytes(2));
        let each: Vec<_> = rest.chunks(Places::Kit(0).bytes(2)).collect();
        let ends = |x: &&[u8]| [K::decode(x).0.to_vec(), K::decode(&x[x.len() - 32..]).0.to_vec()];
        let same = [
            first == pads(Places::Pool, &[0; 64], [0, 0, 0]),
            each[770] == pads(Places::Kit(0), &[0; 64], [1, 2, 3]),
            more[more.len() / 2..] == pads(Places::Nonce(batch, 0), &batch, [2, 1, 0]),
        ];
        (repeats(&each.iter().flat_map(ends).collect::<Vec<_>>()), same)
    });
    assert_eq!(seen, [(0, [true; 3]), (2047, [false; 3])]);
}

/// All ways to leave keys out of an input.
fn subsets(keys: &[&[u8]]) -> Vec<Vec<u8>> {
    let pick =
        |s: usize| (0..keys.len()).filter(|i| s >> i & 1 == 1).flat_map(|i| keys[i].to_vec()).collect();
    (0..1 << keys.len()).map(pick).collect()
}

fn wrap(label: &str, view: &[u8], owner: usize, keys: &[u8]) -> K {
    let mut out = [0; 32];
    hash::oracle(label, &[view, &[owner as u8], keys]).squeeze(&mut out);
    K::decode(&out)
}

/// The first keeper cheats. It takes off the wrap that the sums toward the other keeper give, with any of them left
/// out, and looks for its own fourth key. In the twin the wire on the lie is left out, so that the sums are the keys.
#[test]
fn the_wrap_of_a_keeper_reads_its_three_keys() {
    for (lie, wire) in [(TOP, rule::TOP_WIRE), (LOW, rule::LOW_WIRE), (NEAR_D, rule::MASK_WIRE)] {
        let seen = [0, wire].map(|without| {
            let (mut w, mut count) = (world(SLOTS, "wraps", without), [0; 2]);
            let (cheater, other) = (w.signers[0], w.signers[1]);
            w.parties[cheater].leave_out(without | rule::WRAP);
            w.coordinator.lie = Some(lie);
            for _ in 0..6 {
                let entries = until(&mut w, b"m", 3).unwrap();
                let (of, view) = w.coordinator.current().map(|x| (x.0, x.2)).unwrap();
                let slot = w.parties[cheater].attempt(of).unwrap().1.unwrap().0.slot;
                let (sent, mut keys) = (answers(&mut w, b"m", &entries).unwrap(), Vec::new());
                let parts = |at: usize| sent.iter().map(move |m| &m[at..]);
                parts(FIRST).fold(K::ZERO, |s, m| s.plus(&K::decode(m))).encode(&mut keys);
                let second = parts(FIRST + 32).map(|m| wire::take_f(&m[..32]).unwrap());
                wire::put_f(&mut keys, &second.fold(F::ZERO, |s, x| s.plus(&x)));
                let third = parts(FIRST + 64).map(|m| Six::decode(&m[..37]).unwrap());
                third.fold(Six::default(), |s, x| s.plus(&x)).encode(&mut keys);
                let last = parts(2 * FIRST).fold(K::ZERO, |s, m| s.plus(&K::decode(m)));
                let own = w.parties[cheater].release_keys(set(&w.signers), &view, slot)[1];
                for (s, input) in subsets(&[&keys[..32], &keys[32..64], &keys[64..]]).iter().enumerate() {
                    count[(s == 7) as usize] +=
                        (last.plus(&wrap("serac/wrap", &view, other, input)) == own) as u32;
                }
            }
            count
        });
        assert!(seen[0] == [0, 0] && seen[1][0] == 0 && seen[1][1] > 2, "{seen:?}");
    }
}

/// The same in Answer, where the twin is told the true D. The sums over P are then the keys, which no view repeats.
#[test]
fn the_wrap_of_answer_reads_its_key() {
    let seen = [Some(NEAR_D), None].map(|lie| {
        let (mut w, mut count, mut keys) = (world(ALONE, "answers", 0), [0; 2], Vec::new());
        let (cheater, other) = (w.signers[0], w.signers[1]);
        w.parties[cheater].leave_out(rule::WRAP);
        w.coordinator.lie = lie;
        for _ in 0..6 {
            let entries = until(&mut w, b"m", 4).unwrap();
            let reply = &entries[0][entries[0].len() - 10 - OPEN..][..OPEN];
            let view = hash::digest("serac/opened", &[&w.coordinator.current().unwrap().2, reply]);
            let (sent, mut sums) = (answers(&mut w, b"m", &entries).unwrap(), Both::zeros((2, 0)));
            let kit = w.coordinator.kit_sums().unwrap();
            sums.p.copy_from_slice(&kit.p[1..]);
            sent.iter().for_each(|m| sums.add(&m[..74]).unwrap());
            let (last, mut key) =
                (sent.iter().fold(kit.k[63], |s, m| s.plus(&K::decode(&m[74..]))), Vec::new());
            let parts: [&[u8]; 2] = [&view, &[cheater as u8]];
            let own = K::draw(&mut hash::prf(w.parties[cheater].own(), "serac/key-k", &parts));
            sums.p[1].encode(&mut key);
            for (s, input) in subsets(&[&key]).iter().enumerate() {
                count[s] += (last.plus(&wrap("serac/answer-wrap", &view, other, input)) == own) as u32;
            }
            keys.extend(sums.p.iter().map(|x| x.0.to_vec()));
        }
        assert_eq!(repeats(&keys), 0);
        count
    });
    assert!(seen[0] == [0, 0] && seen[1][0] == 0 && seen[1][1] > 2, "{seen:?}");
}

/// The short responses in six releases with no wraps. The last keys then come out on a lie, and the locks alone hold.
fn short(cell: Cell, without: u64, lie: Option<Lie>) -> u64 {
    let mut w = world(cell, "locks", without | rule::WRAP);
    w.coordinator.lie = lie;
    releases(&mut w, 6).unwrap()
}

#[test]
fn the_lock_of_a_keeper_reads_its_first_three_keys() {
    for (lie, wire) in [(TOP, rule::TOP_WIRE), (LOW, rule::LOW_WIRE), (NEAR_D, rule::MASK_WIRE)] {
        assert!(short(SLOTS, 0, Some(lie)) == 0 && short(SLOTS, wire, Some(lie)) > 2);
    }
}

#[test]
fn the_lock_of_answer_reads_its_key_over_p() {
    assert!(short(ALONE, 0, Some(NEAR_D)) == 0 && short(ALONE, 0, None) > 2);
}

/// Whether the responses, which end the messages, add up to a short vector once these locks are off.
fn opens(sent: &[Vec<u8>], locks: impl Iterator<Item = Stream>) -> bool {
    let (mut z, mut lock) = (vec![0; 1280], vec![0; 1280]);
    for m in sent {
        let part = wire::take_residues(&m[m.len() - wire::bytes(1280, 23)..], 1280).unwrap();
        (0..1280).for_each(|i| z[i] = ring::add(z[i], part[i]));
    }
    for mut s in locks {
        hash::residues(&mut s, &mut lock);
        (0..1280).for_each(|i| z[i] = ring::sub(z[i], lock[i]));
    }
    z.iter().all(|&x| ring::centre(x).abs() < 1 << 21)
}

/// The numbers of the subsets of the first owner's keys on which the responses open, where the others give all keys.
fn opening(sent: &[Vec<u8>], label: &str, view: &Digest, keys: &[(usize, Vec<Vec<u8>>)]) -> Vec<usize> {
    let lock = |owner: usize, input: &[u8]| hash::oracle(label, &[view, &[owner as u8], input]);
    let others = || keys[1..].iter().map(|(owner, own)| lock(*owner, &own.concat()));
    let first = subsets(&keys[0].1.iter().map(|x| &x[..]).collect::<Vec<_>>());
    (0..first.len()).filter(|&s| opens(sent, others().chain([lock(keys[0].0, &first[s])]))).collect()
}

fn bytes(put: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let mut out = Vec::new();
    put(&mut out);
    out
}

#[test]
fn the_locks_of_keepers_are_as_specified() {
    for p in [forms(3, 4, 1, 2), forms(5, 5, 2, 2)].concat() {
        let mut w = generated(&p, "locks");
        for _ in 0..3 {
            let entries = until(&mut w, b"m", 3).unwrap();
            let (from, view) = (sources(&w), w.coordinator.current().unwrap().2);
            let four = |(own, &j): (&[Wire; 3], &usize)| {
                let drawn = draw::outside(w.parties[j].secrets().1, &from.plan, &from.name);
                let keys = vec![
                    bytes(|out| drawn.known_k(own[0])[0].encode(out)),
                    bytes(|out| wire::put_f(out, &drawn.known_f(own[1])[0])),
                    bytes(|out| Six::of(drawn.known_p(own[2])).encode(out)),
                    bytes(|out| drawn.known_k(own[0])[1].encode(out)),
                ];
                (j, keys)
            };
            let keys: Vec<_> = from.keys.iter().zip(&w.signers).map(four).collect();
            let sent = answers(&mut w, b"m", &entries).unwrap();
            assert_eq!(opening(&sent, "serac/lock", &view, &keys), [15]);
        }
    }
}

#[test]
fn the_keys_and_locks_of_answer_are_as_specified() {
    for p in [forms(2, 3, 1, 2), forms(3, 5, 2, 2)].concat() {
        let mut w = generated(&p, "locks");
        let (sealed, kid) = (p.encode()[4] > 128, w.parties[0].group().kid);
        for _ in 0..3 {
            let entries = until(&mut w, b"m", 4).unwrap();
            let reply = &entries[0][entries[0].len() - ENTRY - OPEN..][..OPEN];
            let view = hash::digest("serac/opened", &[&w.coordinator.current().unwrap().2, reply]);
            let both = |&j: &usize| {
                let [plain, under_kid] = [&[][..], &kid].map(|first| [first, &view, &[j as u8]].concat());
                let stream = |label: [&str; 2]| {
                    let input = if sealed { &under_kid } else { &plain };
                    hash::prf(w.parties[j].own(), label[sealed as usize], &[input])
                };
                let over_p = Six::draw(&mut stream(["serac/key-p", "serac/sealed-key-p"]));
                let over_k = K::draw(&mut stream(["serac/key-k", "serac/sealed-key-k"]));
                (j, vec![bytes(|out| over_p.encode(out)), bytes(|out| over_k.encode(out))])
            };
            let keys: Vec<_> = w.signers.iter().map(both).collect();
            let sent = answers(&mut w, b"m", &entries).unwrap();
            assert_eq!(opening(&sent, "serac/answer-lock", &view, &keys), [3]);
        }
    }
}

/// x to the power q^11 - 2, digit by digit in base q.
fn inverse(x: F) -> F {
    let step =
        |x: F, e: u32| move |y: F, b: u32| y.times(&y).times(&if e >> b & 1 == 1 { x } else { F::embed(1) });
    let power = |x, e| (0..23).rev().fold(F::embed(1), step(x, e));
    let digit =
        |(out, y): (F, F), i| (out.times(&power(y, mldsa::Q - 1 - (i == 0) as u32)), power(y, mldsa::Q));
    (0..11).fold((F::embed(1), x), digit).0
}

/// The program of Algorithm 8 for the release in flight, with the slot of its kit.
struct Sources {
    plan: Plan,
    name: Digest,
    slot: usize,
    keys: Vec<[Wire; 3]>,
    /// The blinds on the top in slot 0, on the low part and on the verdict.
    blinds: [Wire; 3],
}

fn sources(w: &World) -> Sources {
    let ((of, view), t) = (w.coordinator.current().map(|x| (x.0, x.2)).unwrap(), w.terms);
    let (slot, all) = (w.parties[w.signers[0]].attempt(of).unwrap().1.unwrap().0.slot, set(&w.all));
    let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: t.slots == 1 };
    let mut p = Program::new(&t, parties);
    let top = p.source_in_all_slots(t.f + 1)[0];
    let own = |&v: &usize| {
        [(Ring::K, 2), (Ring::F, 1), (Ring::P, 6)].map(|x| p.source(Family::Known(v, 0), x.0, x.1))
    };
    let keys = w.signers[..t.f + 1].iter().map(own).collect();
    let (low, _) = (p.source(Family::All, Ring::F, t.f + 1), p.source(Family::All, Ring::P, 6 * (t.f + 1)));
    p.turn_to(slot);
    let last = p.source(Family::All, Ring::K, t.f + 1);
    let name = hash::digest("serac/release", &[&w.parties[0].group().kid, &view]);
    Sources { plan: p.outside().unwrap(), name, slot, keys, blinds: [top, low, last] }
}

/// The values of the wires on the top and on the low part in the release in flight: the sums toward the first keeper,
/// less its keys, over its blinds.
fn wires(w: &mut World, entries: &[Vec<u8>]) -> (K, F) {
    let (from, view, all, t) = (sources(w), w.coordinator.current().unwrap().2, set(&w.signers), w.terms);
    let (e, [top, low, last], mut blinds) = (t.small(), from.blinds, (K::ZERO, F::ZERO));
    for &j in &w.signers {
        let drawn = draw::outside(w.parties[j].secrets().1, &from.plan, &from.name);
        assert_eq!(drawn.k(last)[0], w.parties[j].release_points(all, &view, from.slot)[0].1);
        blinds.0 = blinds.0.plus(&drawn.k(top)[0].times(&K::embed(e, e.lagrange_at(all, j, t.slot(0)))));
        blinds.1 = blinds.1.plus(&drawn.f(low)[0].scale(fq::lagrange(all, j)));
    }
    let keys = w.parties[w.signers[0]].release_bytes(all, &view, from.slot);
    let sent = answers(w, b"m", entries).unwrap();
    let first = sent.iter().fold(K::decode(&keys), |s, m| s.plus(&K::decode(m)));
    let second = sent.iter().fold(F::ZERO, |s, m| s.plus(&wire::take_f(&m[32..64]).unwrap()));
    let second = second.minus(&wire::take_f(&keys[32..64]).unwrap());
    (first.times(&blinds.0.inverse()), second.times(&inverse(blinds.1)))
}

/// One false bit or value at a fixed place makes its wire the weight of its group, times a constant. The twin repeats a
/// view in a second run on the same seeds.
#[test]
fn the_weights_of_a_release_change_with_the_view() {
    for (part, lie) in [TOP, LOW].into_iter().enumerate() {
        let run = |count| {
            let mut w = world(SLOTS, "weights", 0);
            w.coordinator.lie = Some(lie);
            let one = |_| {
                let entries = until(&mut w, b"m", 3).unwrap();
                let (top, low) = wires(&mut w, &entries);
                assert_eq!([top == K::ZERO, low == F::ZERO], [part != 0, part != 1]);
                if part == 0 { top.0.to_vec() } else { head(low.0.map(u64::from).to_vec(), mldsa::Q as u64) }
            };
            (0..count).map(one).collect::<Vec<_>>()
        };
        let all = run(4);
        assert!(repeats(&all) == 0 && repeats(&[all, run(1)].concat()) == 1);
    }
}

/// One false bit of the top, or one false lowest bit of the low part, at an early place and at the last one. With three
/// signers and two stages a block has 256 places, and the slots halve a stage.
#[test]
fn the_weights_of_a_release_are_as_specified() {
    let last_top: Lie = |step, reply| reply[reply.len() - 1] ^= 128 * (step == 0) as u8;
    let last_low: Lie = |step, reply| reply[767 * 23 / 8 * (step == 2) as usize] ^= 2 * (step == 2) as u8;
    for cell in [SLOTS, (3, 3, 1)] {
        for (lie, top, at) in
            [(TOP, true, 800), (last_top, true, 6143), (LOW, false, 0), (last_low, false, 1535)]
        {
            let mut w = world(cell, "weights", 0);
            w.coordinator.lie = Some(lie);
            let entries = until(&mut w, b"m", 3).unwrap();
            let (view, told) = w.coordinator.current().map(|x| (x.2, x.3.low[at % 1536])).unwrap();
            let mut s = hash::oracle("serac/weights", &[&view]);
            let over_k: Vec<_> = (0..24).map(|_| K::draw(&mut s)).collect();
            let over_f: Vec<_> = (0..140).map(|_| F::draw(&mut s)).collect();
            let (mut bit, mut gap, each) = (K::ZERO, F::ZERO, 768 / w.terms.slots);
            let (row, place) = (at % 2048 / 256, at / 2048 * 256 + at % 256);
            let lane = place / each * 8 * each + row * each + place % each;
            bit.0[lane % 256 / 64] = (top as u64) << (lane % 64);
            gap.0[at % 11] = if top { 0 } else { ring::sub(told ^ 1, told) };
            let want = (bit.times(&over_k[lane / 256]), gap.times(&over_f[at % 1536 / 11]));
            assert!(want != (K::ZERO, F::ZERO) && wires(&mut w, &entries) == want);
        }
    }
}
