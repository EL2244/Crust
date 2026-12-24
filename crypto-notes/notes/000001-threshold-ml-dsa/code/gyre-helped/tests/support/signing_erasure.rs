//! Erasure in a signing batch, the hand-off and signing, read in memory, in setting A with two signers and the
//! parties and lanes that the test names. Party 0 of a test dealer's key helps in a batch. It also sends three of the
//! dealer's groups and takes them. It signs on two, where one attempt fails the test and one passes, and closes an
//! attempt of the third. It forgets a nonce, and stores and loads its keys. A first run shows its keys, points,
//! shares, streams, pads, the values under them, its fresh seeds, and the states of the sponges that make its nonces
//! and seal a stored key. A second run on the same seeds searches for these in each block that the party frees and in
//! its dead stack after each kind of call that the party makes on them in the run, but those by which the dealer
//! makes keys and senders. The dealer holds most of them, so live memory is not read. Of the engine it seeks the
//! first dealing. The tests of key generation seek the second one and the vectors of the check, on one lane.
use crate::common::{Dealt, Shape, attempt, deal, hand_off, prepare, request, senders, shown_of};
use crate::search::{DEPTH, FREED, NOTED, SIZES, SOUGHT, Sought, in_dead_stack, litter, noted, watched};
use crate::{LANES, PARTIES};
use gyre_helped::circuit::{Attempts, R_CANDIDATES, XI_CANDIDATES};
use gyre_helped::deal::{self, Use, dealings, pair_stream, receive};
use gyre_helped::engine::{Relay, Step, relay};
use gyre_helped::extension::F11;
use gyre_helped::field::{add, inverse, mul, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{collect, pack_digits, pack_mask, width};
use gyre_helped::hash::{self, Digest};
use gyre_helped::key::{HelperKey, HolderKey, N1, N2, inner, poly_of, vector};
use gyre_helped::pack::{Geometry, lane, point, weights};
use gyre_helped::prepare::Preparer;
use gyre_helped::shows::{Program, View, apply};
use gyre_helped::sign::{AT_E, Signer, draw, first_link, next_link, unlocking, weight_of};
use gyre_helped::wire::Reader;
use mldsa::keccak::keccak_p;
use mldsa::ring::ntt;
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::thread::Builder;
use zeroize::Zeroize;

const GROUPS: usize = 24;
const SIGNERS: [u32; 2] = [0, 1];
const MESSAGE: &[u8] = b"\0\0a message";
const TASK: [u8; 32] = [7; 32];

/// All parties send.
fn all_parties() -> [u32; PARTIES] {
    std::array::from_fn(|a| a as u32)
}

/// The calls after which a secret lay in dead stack.
static LEFT: AtomicUsize = AtomicUsize::new(0);

/// Runs a call of party 0 as watched code, on a thread whose stack no other code has used.
fn guarded<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    let call = || {
        let (out, top) = watched(work);
        LEFT.fetch_add(in_dead_stack(top) as usize, Relaxed);
        out
    };
    std::thread::scope(|s| {
        Builder::new().stack_size(4 * DEPTH).spawn_scoped(s, call).unwrap().join().unwrap()
    })
}

/// A fresh seed of party 0, or the key under which it seals its strings.
fn seed(what: &[u8]) -> [u8; 32] {
    hash::short(b"gyre-helped/test", &[what])
}

/// A batch of one group. look sees each reply of helper 0, which then becomes a sender and drops. It gives rid.
fn batch(dealt: &Dealt, mut look: impl FnMut(&[u8])) -> Digest {
    let (geo, stored, fresh) = (Geometry::new(PARTIES, 1, LANES).unwrap(), dealt.helper(0), seed(b"batch"));
    let new = |key, seed: &[u8; 32]| Preparer::for_key(&dealt.public, key, TASK, seed, 1).unwrap();
    let key = guarded(|| stored.copy());
    let mut me = guarded(|| {
        NOTED.set(true);
        new(key, &fresh)
    });
    let mut others: Vec<_> = (1..PARTIES).map(|a| new(dealt.helper(a), &[a as u8; 32])).collect();
    let mut due = vec![TASK.to_vec(); PARTIES];
    while me.step() != Step::Passed {
        let mut replies = vec![guarded(|| me.round(&due[0])).unwrap()];
        look(&replies[0]);
        replies.extend(others.iter_mut().zip(&due[1..]).map(|(a, message)| a.round(message).unwrap()));
        due = match relay(&geo, &replies) {
            Ok(Relay::All(message)) => vec![message; PARTIES],
            Ok(Relay::Each(messages)) => messages,
            Err(_) => Vec::new(),
        };
    }
    let rid = me.rid();
    let sender = guarded(|| me.sender(&dealt.public).unwrap());
    guarded(|| drop(sender));
    rid
}

/// Helper 0's points of the batch's first dealing, before and after extraction, which came from streams or under
/// pads, the points that it sent, and all these pads. The ends of each list stand for it, so that chance gives no hit.
fn first_dealing(sought: &mut Sought, dealt: &Dealt, rid: &Digest) {
    let (geo, keys) = (Geometry::new(PARTIES, 1, LANES).unwrap(), dealt.helper_pair_keys(0));
    let program = Attempts::for_key(View::of(geo.to_points[0].clone()), &dealt.public);
    let [kept, opened] = program.shows();
    let n = (program.fresh() + kept, kept + opened);
    let (randoms, covers) = (dealings(&geo, n.0), dealings(&geo, n.1));
    let by = |i: usize| deal::deal(&geo, i, &dealt.helper_pair_keys(i), rid, 1, randoms, covers);
    let (own, sent) = (by(0).1, Vec::from_iter((0..PARTIES).map(|i| by(i).0.remove(0))));
    let mut ends = |list: &[u32]| sought.point(&[&list[..64], &list[list.len() - 64..]].concat());
    for i in 1..PARTIES {
        let stream = |what, count| hash::uniforms(&mut pair_stream(&keys[i], rid, 1, what, i, 0), count);
        let pads = stream(Use::Pad, sent[i].len());
        let bare = less(&sent[i], &pads);
        if !pads.is_empty() {
            ends(&pads);
        }
        let (seeded, solved) = (geo.seeded[i].contains(&0), geo.solved[i].contains(&0));
        ends(&if seeded { stream(Use::Random, randoms) } else { bare[..randoms].to_vec() });
        ends(&if solved { bare[bare.len() - covers..].to_vec() } else { stream(Use::Cover, covers) });
    }
    for (j, out) in by(0).0.iter().enumerate().filter(|(_, out)| !out.is_empty()) {
        let pads = hash::uniforms(&mut pair_stream(&keys[j], rid, 1, Use::Pad, 0, j), out.len());
        ends(&pads);
        ends(&less(out, &pads));
    }
    let taken = receive(&geo, 0, &keys, rid, 1, &sent, &own, n);
    [&own.randoms, &own.covers, &taken.0, &taken.1].into_iter().for_each(|list| ends(list));
}

/// The first group whose attempt in lane 0 fails, the first whose attempt passes, and the last group.
fn fail_and_pass(dealt: &Dealt) -> [u32; 3] {
    let (mut batch, mut signers) = (prepare(dealt, "erasure", GROUPS), dealt.signers());
    let all: Vec<u32> = (0..GROUPS as u32).collect();
    let request = request(dealt, &mut signers, &all, &SIGNERS, &all_parties(), "all", 0);
    let mut senders = senders(dealt, &mut batch);
    let handed = hand_off(dealt, &batch, &mut senders, &mut signers, &request).unwrap().0;
    let passes = |g: usize| attempt(dealt, &handed, &mut signers, g, 0, MESSAGE).is_ok();
    let passes: Vec<bool> = (0..GROUPS - 1).map(passes).collect();
    let [fails, passes] = [false, true].map(|want| passes.iter().position(|&p| p == want).unwrap() as u32);
    [fails, passes, GROUPS as u32 - 1]
}

/// The hand-off of three groups, an attempt on each of the first two, a close and a nonce that is forgotten. It gives
/// the label and party 0's two nonces, and for each round that party 0 answered the chain and the answer.
fn play(dealt: &Dealt, groups: &[u32; 3]) -> ([Digest; 3], Vec<(Digest, Vec<u8>)>) {
    let (public, mut batch, mut signers) =
        (&dealt.public, prepare(dealt, "erasure", GROUPS), dealt.signers());
    let mut request = request(dealt, &mut signers, groups, &SIGNERS, &all_parties(), "three", 0);
    let (key, fresh) = (dealt.holder(0), seed(b"nonce"));
    signers[0] = guarded(|| Signer::resume(key, 1));
    request.nonces[0] = guarded(|| signers[0].nonce(&fresh)).unwrap();
    let bytes = request.encode();
    let mut senders = senders(dealt, &mut batch);
    let mut sent = vec![guarded(|| senders[0].hand_off(public, &bytes)).unwrap()];
    sent.extend(senders[1..].iter_mut().map(|a| a.hand_off(public, &bytes).unwrap()));
    let handed = collect(public, &batch.rid, &shown_of(&batch, groups), &bytes, &sent).unwrap();
    let (mut other, mut me, mut said) = (signers.remove(1), signers.remove(0), Vec::new());
    guarded(|| me.take(public, &handed.takes[0])).unwrap();
    other.take(public, &handed.takes[1]).unwrap();
    for (place, &group) in groups[..2].iter().enumerate() {
        let (mut session, one) = Session::open(public, &handed, place, 0, MESSAGE).unwrap();
        let mine = guarded(|| me.round1_among(public, &SIGNERS, MESSAGE, &one)).unwrap();
        let e = session
            .sum_one(&[mine.clone(), other.round1_among(public, &SIGNERS, MESSAGE, &one).unwrap()])
            .unwrap();
        let first = first_link(&handed.label, group, 0, MESSAGE);
        said.push((first, mine));
        let two = session.claim_one(&e).unwrap();
        let mine = guarded(|| me.round2(public, &two)).unwrap();
        let both = [mine.clone(), other.round2(public, &two).unwrap()];
        let (psi, psi2) = session.sum_two(public, &both).unwrap();
        let second = next_link(&first, &e);
        said.push((second, mine));
        let (three, passes) = session.claim_two(public, &psi, &psi2).unwrap();
        let mine = guarded(|| me.round3(public, &three));
        assert_eq!((passes, mine.is_ok()), (place == 1, place == 1));
        if let Ok(mine) = mine {
            session.finish(public, &[mine.clone(), other.round3(public, &three).unwrap()]).unwrap();
            said.push((next_link(&second, &[psi, psi2].concat()), mine));
        }
    }
    assert!(guarded(|| me.close(&handed.label, groups[2], 0)));
    let unused = guarded(|| me.nonce(&fresh)).unwrap();
    assert!(guarded(|| me.forget_nonce(&unused)) && me.held() == 3 * (LANES - 1));
    let sender = senders.remove(0);
    guarded(|| drop((me, sender)));
    ([handed.label, request.nonces[0], unused], said)
}

fn guard() -> [u8; 32] {
    seed(b"guard")
}

/// The state of the sponge of a hash, before its last permutation and after it. The output heads the second. Either
/// state of a seal seals a body with another end, and either state of a nonce gives the private seed.
fn sponge(label: &[u8], parts: &[&[u8]]) -> [Vec<u8>; 2] {
    let number = |n: usize| {
        let bytes = (8 * n as u64).to_be_bytes();
        let from = bytes.iter().position(|&b| b != 0).unwrap();
        [&[8 - from as u8][..], &bytes[from..]].concat()
    };
    let mut input = [&[1, 136, 1, 0][..], &number(label.len()), label].concat();
    input.resize(136, 0);
    parts.iter().for_each(|part| input.extend([&number(part.len()), *part].concat()));
    let (mut state, bytes) = ([0u64; 25], |s: &[u64; 25]| s.map(u64::to_le_bytes).concat());
    for (i, &b) in input.iter().enumerate() {
        state[i % 136 / 8] ^= (b as u64) << (8 * (i % 8));
        if i % 136 == 135 {
            keccak_p(&mut state, 24);
        }
    }
    let before = bytes(&state);
    state[input.len() % 136 / 8] ^= 4 << (8 * (input.len() % 8));
    state[16] ^= 0x80 << 56;
    keccak_p(&mut state, 24);
    assert_eq!(bytes(&state)[..32], hash::short(label, parts));
    [before, bytes(&state)]
}

/// A string with a value out of range in the last element before the pair keys, under the MAC that it had.
fn spoiled(string: &[u8]) -> Vec<u8> {
    let mut other = string.to_vec();
    other[string.len() - (2 * PARTIES + 2) * 32 - 1] = 255;
    other
}

/// Party 0 stores both keys, loads them, and fails to load a string with a false MAC, with another body, with a
/// value out of range under a true MAC, or with bytes lost from its head, so that secrets stand in the place of t.
fn store_and_load(dealt: &Dealt) {
    let (public, holder, helper) = (&dealt.public, dealt.holder(0), dealt.helper(0));
    let guard = guard();
    let strings = [
        guarded(|| holder.store(public, &guard)).unwrap(),
        guarded(|| helper.store(public, &guard)).unwrap(),
    ];
    for (role, string) in strings.iter().enumerate() {
        let load = |bytes: &[u8]| match role {
            0 => guarded(|| HolderKey::load(&guard, &public.kid(), 0, bytes).map(drop)),
            _ => guarded(|| HelperKey::load(&guard, &public.kid(), 0, bytes).map(drop)),
        };
        let (mut other, body) = (string.to_vec(), string.len() - 32);
        other[body] ^= 1;
        assert_eq!((load(string), load(&other)), (Some(()), None));
        other = spoiled(string);
        assert_eq!(load(&other), None);
        let seal = hash::short(b"gyre-helped/stored", &[&guard, &other[..body]]);
        other[body..].copy_from_slice(&seal);
        assert_eq!(load(&other), None);
        other = string.to_vec();
        other.drain(1024..1024 + N2);
        assert_eq!(load(&other), None);
        other.resize(string.len(), 0);
        assert_eq!(load(&other), None);
    }
    guarded(|| drop(strings));
}

fn flat(v: &[F11]) -> Vec<u32> {
    v.iter().flat_map(|e| e.0).collect()
}

fn less(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&x, &y)| sub(x, y)).collect()
}

/// What party 0 holds and forms in the run.
fn learn(dealt: &Dealt, groups: &[u32; 3]) -> Sought {
    let (([label, signer_nonce, unused], said), mut replies) = (play(dealt, groups), Vec::new());
    let (mut sought, holder, helper) = (Sought::new(), dealt.holder(0), dealt.helper(0));
    // The circuit makes lists of words in the order of its fields. The first holds the bits. Of the last 14, two
    // hold public values, and one holds y0 - m, which A multiplies. At one lane the opened D has one of these sizes.
    let candidates = XI_CANDIDATES + R_CANDIDATES;
    let counts =
        [23 * candidates + 6 * N1 + 8 * N2, 3 * N2, 2 * (N1 + N2), candidates, 2 * candidates, N1, N2];
    assert!(SIZES.set(counts.map(|n| 4 * n).to_vec()).is_ok());
    let rid = batch(dealt, |reply| {
        replies.push(reply.to_vec());
        let mut lists = noted(N2);
        if LANES == 1 {
            lists.remove(lists.len() - 2);
        }
        let last = &lists[lists.len() - 14..];
        assert_eq!([0, 4, 10, 12].map(|i| last[i].len()), [N2, N2, N1, N1]);
        (0..14).filter(|i| ![2, 3].contains(i)).for_each(|i| sought.point(&last[i]));
        sought.point(&lists[0]);
        sought.point(&apply(&dealt.public.stock().a, &last[12]));
    });
    first_dealing(&mut sought, dealt, &rid);
    let keys = holder.holders();
    // Its keys, and its share of s1 under the weight of the signers, with the transforms that round 2 forms.
    keys.iter().for_each(|key| sought.string(key));
    sought.string(&guard());
    for string in [holder.store(&dealt.public, &guard()), helper.store(&dealt.public, &guard())] {
        let string = string.unwrap();
        for whole in [&string[..], &spoiled(&string)] {
            let states = sponge(b"gyre-helped/stored", &[&guard(), &whole[..whole.len() - 32]]);
            states.iter().for_each(|state| sought.string(state));
        }
    }
    // A nonce is sent. The first 80 bytes of the state before it hold the private seed and the fresh seed.
    for (label, fresh, end, nonce) in [
        (&b"gyre-helped/nonce"[..], seed(b"batch"), &TASK[..], &replies[0][1..]),
        (b"gyre-helped/signer-nonce", seed(b"nonce"), &1u64.to_le_bytes(), &signer_nonce),
        (b"gyre-helped/signer-nonce", seed(b"nonce"), &2u64.to_le_bytes(), &unused),
    ] {
        let [before, after] = sponge(label, &[&keys[0], &0u32.to_le_bytes(), &fresh, end]);
        assert_eq!(&after[..64], nonce);
        [&fresh[..], &before[..80], &after[64..]].into_iter().for_each(|s| sought.string(s));
    }
    sought.string(&hash::bytes_of(&holder.s1()[..32]));
    sought.string(&hash::bytes_of(&flat(&helper.k()[0])[..32]));
    holder.sigma().iter().chain(helper.k()).for_each(|list| sought.point(&flat(list)));
    let weighted: Vec<u32> = holder.s1().iter().map(|&v| mul(v, weight_of(&SIGNERS, 0))).collect();
    let (mut hat, mut a_hat) = ([[0u32; 256]; 5], [[0u32; 256]; 6]);
    for (i, poly) in hat.iter_mut().enumerate() {
        *poly = poly_of(&weighted, i);
        ntt(poly);
    }
    dealt.public.stock().a.times_ntt(&hat, &mut a_hat);
    for list in [&flat(holder.k()), holder.s1(), &weighted, hat.as_flattened(), a_hat.as_flattened()] {
        sought.point(list);
    }
    let (batch, n) = (prepare(dealt, "erasure", GROUPS), width(SIGNERS.len()));
    let lanes: Vec<u32> = (0..LANES).map(lane).collect();
    let to_lanes = weights(&all_parties().map(|a| point(a as usize)), &lanes);
    for (place, &g) in groups.iter().enumerate() {
        let stream = |peer: u32, a: u32, j: u32| {
            let [a, j, g] = [a, j, g].map(u32::to_le_bytes);
            hash::values(b"gyre-helped/hand-off", &[&keys[peer as usize], &a, &j, &label, &g], n)
        };
        // As a sender: its points, their packed forms, its tags and its masks.
        let group = &batch.groups[0][g as usize];
        let (e, m) = (pack_digits(&group.e), pack_mask(&group.m));
        let v0 = vector(&e, &group.xi, &group.x);
        let tags = flat(&SIGNERS.map(|j| inner(&helper.k()[j as usize], &v0)));
        let out = [&group.xi[..], &group.x, &e, &m, &tags].concat();
        for list in [&out, &group.e, &group.m, &flat(&v0), &stream(1, 0, 1), &less(&out, &stream(0, 0, 0))] {
            sought.point(list);
        }
        // As a signer: its streams, its share of each lane, and c s1 and c A s1 on its share of the key.
        let mut shares = vec![vec![0; n]; LANES];
        for a in all_parties() {
            let part = stream(a, a, 0);
            for (share, to_lane) in shares.iter_mut().zip(&to_lanes) {
                share.iter_mut().zip(&part).for_each(|(s, &v)| *s = add(*s, mul(to_lane[a as usize], v)));
            }
            sought.point(&part);
        }
        shares.iter().for_each(|share| sought.point(share));
        let (share, answered) = (&shares[0], [&said[..2], &said[2..], &[]][place]);
        for (round, (chain, answer)) in answered.iter().enumerate() {
            let sent = Reader::new(answer).list(1 << 12).unwrap();
            let parts: [&[u8]; 4] = [&keys[1], &0u32.to_le_bytes(), &1u32.to_le_bytes(), chain];
            let pad = hash::values(b"gyre-helped/pad", &parts, sent.len());
            let bare = less(&sent, &pad);
            assert!(round != 0 || bare == share[AT_E..AT_E + bare.len()], "round 1 sends the share of E");
            sought.point(&pad);
            sought.point(&bare);
            if round == 1 {
                let by = |c: usize| inverse(if c < N1 { 8 } else { 16 });
                let products = less(&bare, share).into_iter().enumerate().map(|(c, v)| mul(v, by(c)));
                sought.point(&products.collect::<Vec<_>>());
            }
            if round == 2 {
                let seed = draw(&keys[0], chain, 0);
                sought.point(&seed.0);
                sought.point(&unlocking(chain, 0, &seed));
                sought.string(&hash::bytes_of(&seed.0));
            }
        }
    }
    (sought.run, sought.kept) = (sought.pieces.len(), sought.pieces.len());
    sought
}

fn search() {
    let dealt = deal(Shape::a(2, PARTIES, LANES), "erasure");
    let groups = fail_and_pass(&dealt);
    assert!(SOUGHT.set(learn(&dealt, &groups)).is_ok());
    batch(&dealt, |_| {});
    play(&dealt, &groups);
    store_and_load(&dealt);
    assert_eq!(FREED.load(Relaxed), 0, "blocks were freed with secrets");
    assert_eq!(LEFT.load(Relaxed), 0, "calls left secrets in dead stack");
    // The controls: a list of points that grows by push, and a key in dead frames.
    guarded(|| {
        let mut grown = Vec::new();
        dealt.s1_share(0)[..16].iter().for_each(|&v| black_box(&mut grown).push(v));
        grown.zeroize();
    });
    assert_eq!(FREED.load(Relaxed), 1);
    let (key, left) = (dealt.helper_pair_keys(0)[1], LEFT.load(Relaxed));
    guarded(|| litter(&key));
    assert_eq!(LEFT.load(Relaxed), left + 1);
}

pub fn run_search() {
    Builder::new().stack_size(16 * DEPTH).spawn(search).unwrap().join().unwrap();
}
