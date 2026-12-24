//! Key generation's erasure, read in memory, on the committee that the test names. A first run shows what helper 0
//! holds, in setting A as a holder too, and in setting B with the holders' seeds and one holder's key. Later runs on
//! the same seeds search for it in each block that a party frees, in the helper's dead stack after Party::new and each
//! round, and in all memory of the process once it should be gone: after the echo on kid and the last message to the
//! holders of setting B, after a refusal, after a drop, and after keys were taken and dropped. The host moves the
//! helper before each round and keeps the old bytes. Controls show that the same searches find what is held or left.
use crate::search::{DEPTH, FREED, NOTED, SIZES, SOUGHT, Sought};
use crate::search::{below, in_dead_stack, in_memory, litter, noted, watched};
use crate::{M, PARTIES, committee};
use gyre_helped::check::{CHUNKS, schedule};
use gyre_helped::deal::{self, deal, dealings, pair_stream, receive};
use gyre_helped::engine::check_counts;
use gyre_helped::ext::{CIPHERTEXT_BYTES, KEY_BYTES, decapsulate, encapsulate, kem_key};
use gyre_helped::field::{add, cube_root, inverse, mul, sub};
use gyre_helped::hash::{self, Digest};
use gyre_helped::key::{self, N1, N2};
use gyre_helped::keycircuit::{FRESH, INVERSE_ROOT, RHO_DRAWS, TRIT_DRAWS};
use gyre_helped::keygen::{K_VALUES, Party, Step, first_message, relay};
use gyre_helped::levels::{self, Form, Use};
use gyre_helped::links::{Linking, Links, route_first, route_second};
use gyre_helped::pack::dot;
use gyre_helped::shows::apply;
use gyre_helped::wire::Reader;
use std::hint::black_box;
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::mpsc::channel;
use std::thread::Builder;
use zeroize::Zeroize;

const TASK: [u8; 32] = [5; 32];

/// The calls of Party::new after which a secret of helper 0 lay in dead stack.
static MADE: AtomicUsize = AtomicUsize::new(0);

fn own(p: usize) -> [u8; 64] {
    hash::digest(b"test/own", &[&[p as u8]])
}

fn keys() -> Vec<Vec<u8>> {
    (0..PARTIES).map(|p| kem_key(&own(p))).collect()
}

/// Party p's fresh seed, of which the box holds the only copy.
fn fresh(p: usize) -> Box<[u8; 32]> {
    ct::wiped!(1 << 14, { Box::new(hash::short(b"test/fresh", &[&[p as u8]])) })
}

/// Party p, moved into a box as a host would. The caller wipes the seed that it lent. A careless host has copies of
/// the seed on its stack while the party is made, and clears them only afterwards.
#[inline(never)]
fn party(p: usize, careless: bool) -> Box<Party> {
    let (mut seed, keys) = (fresh(p), keys());
    if careless {
        litter(&seed);
    }
    let new = || Box::new(Party::new(&committee(), p, &TASK, keys, &own(p), &seed).unwrap());
    let (party, top) = if careless { (below(new), 0) } else { watched(new) };
    MADE.fetch_add((p == 0 && !careless && in_dead_stack(top)) as usize, Relaxed);
    seed.zeroize();
    if careless {
        litter(&[0; 32]);
    }
    party
}

/// How a run ends: whole, or at a round in which helper 0 refuses a short message or is dropped.
#[derive(Clone, Copy, PartialEq, Debug)]
enum End {
    Whole,
    Refused(usize),
    Dropped(usize),
}

/// Moves the party through the next place of a list, where its old bytes stay.
fn moved(party: Box<Party>, trail: &mut Vec<ManuallyDrop<Party>>) -> Box<Party> {
    assert!(trail.len() < trail.capacity());
    trail.push(ManuallyDrop::new(*party));
    // SAFETY: the value is taken once, and the list never reads or drops it.
    Box::new(unsafe { ManuallyDrop::take(trail.last_mut().unwrap()) })
}

/// A party, with the keys that it gives out.
fn with_keys(mut party: Box<Party>) -> impl Sized {
    (party.helper_key(), party.holder_key(), party)
}

/// Runs key generation with helper 0 on a thread of its own, whose stack nothing else overwrites. look sees the step
/// at which helper 0 took each message, the message and its reply. In a run that is cut, helper 0 has a careless host,
/// and the other parties drop at the cut. Else the helpers send their echoes on kid, and the holders of setting B take
/// their last messages. Then last runs on the other parties while helper 0 waits, the helpers take the echoes, and all
/// keys are taken and dropped. It gives the rounds after which a secret lay in the helper's dead stack.
fn run(
    end: End,
    mut look: impl FnMut(Step, &[u8], &[u8]),
    last: impl FnOnce(&mut [Box<Party>]),
) -> Vec<usize> {
    let (c, mut left) = (committee(), Vec::new());
    let ((to_helper, inbox), (outbox, from_helper)) = (channel::<Option<Vec<u8>>>(), channel());
    std::thread::scope(|scope| {
        let helper = move || {
            NOTED.set(true);
            let (mut held, mut trail) = (Some(party(0, end != End::Whole)), Vec::with_capacity(128));
            for message in inbox {
                let mut party = moved(held.take().unwrap(), &mut trail);
                let step = party.step();
                if let Some(message) = message {
                    let (reply, top) = watched(|| party.round(&message));
                    outbox.send((step, reply.unwrap_or_default(), party.step(), top)).unwrap();
                    held = Some(party);
                } else {
                    let top = watched(|| drop(party)).1;
                    outbox.send((step, Vec::new(), Step::Failed, top)).unwrap();
                }
            }
            black_box(&trail);
            watched(|| drop(held.map(with_keys)));
        };
        Builder::new().stack_size(4 * DEPTH).spawn_scoped(scope, helper).unwrap();
        let mut others: Vec<Box<Party>> = (1..PARTIES).map(|p| party(p, false)).collect();
        let (mut due, mut at, mut round) = (first_message(&c, &TASK), Step::Start, 0);
        while at != Step::Failed && (at != Step::Final || end != End::Whole) {
            let mut replies = vec![Vec::new(); PARTIES];
            for p in 1..PARTIES {
                if let Some(message) = due[p].take() {
                    replies[p] = watched(|| others[p - 1].round(&message)).0.unwrap();
                }
            }
            let mut message = due[0].take().unwrap();
            message.truncate(message.len() - (end == End::Refused(round)) as usize);
            to_helper.send((end != End::Dropped(round)).then(|| message.clone())).unwrap();
            let (step, reply, next, top) = from_helper.recv().unwrap();
            left.extend(in_dead_stack(top).then_some(round));
            look(step, &message, &reply);
            (replies[0], at, round) = (reply, next, round + 1);
            due = relay(&c, &replies).unwrap_or_default();
        }
        assert_eq!(at == Step::Failed, end != End::Whole);
        if end != End::Whole {
            watched(|| others.clear());
        }
        for p in M..others.len() + 1 {
            watched(|| others[p - 1].round(&due[p].take().unwrap())).0.unwrap();
        }
        last(&mut others);
        if end == End::Whole {
            for p in 1..M {
                watched(|| others[p - 1].round(&due[p].take().unwrap())).0.unwrap();
            }
            to_helper.send(due[0].take()).unwrap();
            let (_, _, next, top) = from_helper.recv().unwrap();
            assert_eq!(next, Step::Done);
            left.extend(in_dead_stack(top).then_some(round));
        }
        watched(|| others.drain(..).map(with_keys).for_each(drop));
        drop(to_helper);
    });
    left
}

/// The links of all parties, made again from their seeds, with the fresh keys and the two messages to helper 0.
fn links(name: &Digest) -> (Vec<Links>, Vec<Vec<u8>>, [Vec<u8>; 2]) {
    let new = |p: usize| Linking::new(p, name, keys(), &own(p), &fresh(p), &[0; 32]).unwrap();
    let mut linking: Vec<Linking> = (0..PARTIES).map(new).collect();
    let first: Vec<_> = linking.iter_mut().map(|l| l.first().unwrap()).collect();
    let mut at_first = route_first(&first, 0).unwrap();
    let second: Vec<_> = (0..PARTIES).map(|p| linking[p].second(&at_first[p]).unwrap()).collect();
    let mut to = route_second(&second, 0).unwrap();
    let links = (0..PARTIES).map(|p| linking[p].third(&to[p]).unwrap()).collect();
    (links, first.iter().map(|f| f[..KEY_BYTES].to_vec()).collect(), [at_first.remove(0), to.remove(0)])
}

/// Helper 0's points of one dealing of a batch, before and after extraction, and the last values that its short lists
/// hold. With more than three helpers some points come under pads. With one lane all covers come from streams.
fn dealt(sought: &mut Sought, links: &[Links], rid: &Digest, phase: u8, n: (usize, usize)) -> [Vec<u32>; 2] {
    let (geo, keys) = (committee().geometry().unwrap(), &links[0].run[..M]);
    let (randoms, covers) = (dealings(&geo, n.0), dealings(&geo, n.1));
    let by = |i: usize| deal(&geo, i, &links[i].run[..M], rid, phase, randoms, covers);
    let (own, sent) = (by(0).1, Vec::from_iter((0..M).map(|i| by(i).0.remove(0))));
    let stream = |what, from: usize, to: usize, count| {
        hash::uniforms(&mut pair_stream(&keys[from + to], rid, phase, what, from, to), count)
    };
    for i in 1..M {
        let pads = stream(deal::Use::Pad, i, 0, sent[i].len());
        let random = match geo.seeded[i].contains(&0) {
            true => stream(deal::Use::Random, i, 0, randoms),
            false => sent[i].iter().zip(&pads).map(|(&v, &pad)| sub(v, pad)).collect(),
        };
        for list in [random, stream(deal::Use::Cover, i, 0, covers)] {
            sought.point(&list);
            sought.last(&list);
        }
        sought.last(&stream(deal::Use::Random, 0, i, randoms));
        sought.last(&stream(deal::Use::Cover, 0, i, covers));
    }
    [&own.randoms, &own.covers].into_iter().for_each(|list| sought.last(list));
    let (randoms, covers) = receive(&geo, 0, keys, rid, phase, &sent, &own, n);
    [&own.randoms, &own.covers, &randoms, &covers].into_iter().for_each(|list| sought.point(list));
    [randoms, covers]
}

/// A helper's points of one party's dealing, of which the first keyed values are a K, whose levels its key keeps.
fn forms(sought: &mut Sought, points: &[u32], keyed: usize) {
    let half = |odd: usize| Vec::from_iter(points.iter().skip(odd).step_by(2).copied());
    let (share, level) = (half(0), half(1));
    sought.point(&share);
    sought.kept_point(&level[..keyed]);
    sought.point(&level[keyed..]);
    sought.last(&share);
    sought.last(&level);
}

/// The pairs in the check of the circuit's batch and of the products' batch.
fn pairs() -> [usize; 2] {
    [RHO_DRAWS + 2 * TRIT_DRAWS, 11 * 11 * 256 * committee().holders]
}

/// The bytes of the claim of a check, and of a vector after each fold but the last.
fn fold_sizes() -> Vec<usize> {
    let mut sizes = vec![64];
    for mut len in pairs() {
        while len > CHUNKS {
            len = len.div_ceil(CHUNKS);
            sizes.push(64 * len);
        }
    }
    sizes
}

/// What helper 0 holds, from its messages and the seeds, with 16 of its points of Sigma and the last value of a short
/// list, each bit turned. The vectors and claims of the folds are read from the blocks that it holds between rounds.
fn learn() -> (Sought, Vec<u32>, u32) {
    let (c, mut seen, mut folds, mut holder) = (committee(), Vec::new(), Vec::new(), None);
    let look = |step: Step, message: &[u8], reply: &[u8]| {
        seen.push((step, message.to_vec(), reply.to_vec()));
        folds.extend(noted(256).concat());
    };
    run(End::Whole, look, |others| holder = others.get_mut(M - 1).and_then(|p| p.holder_key()));
    let at = |step: Step, n: usize| seen.iter().filter(|s| s.0 == step).nth(n).unwrap();
    let listed = hash::digest(b"gyre-helped/parties", &[&keys().concat()]);
    let mut shape: Vec<u8> = c.shape().iter().flat_map(|&x| (x as u32).to_le_bytes()).collect();
    shape.push(c.shared as u8);
    let name = hash::digest(b"gyre-helped/keygen", &[&TASK, &shape, &listed]);
    let ((links, fresh_keys, [first, second]), seed) = (links(&name), fresh(0));
    let mut sought = Sought::new();
    sought.point(&folds);
    // Its fresh seed and the holders', the seed and coins of its links, and the secrets behind its keys.
    let (mut kem_seed, mut coins) = ([0u8; 64], [0u8; 32]);
    let mut stream = hash::stream(b"gyre-helped/link-seeds", &[&seed[..], &own(0), &name]);
    stream.squeeze(&mut kem_seed);
    stream.squeeze(&mut coins);
    [&seed[..], &kem_seed, &coins].into_iter().for_each(|s| sought.string(s));
    (M..PARTIES).for_each(|p| sought.string(&fresh(p)[..]));
    for q in 1..PARTIES {
        let came = [
            &first[(q - 1) * (KEY_BYTES + CIPHERTEXT_BYTES) + KEY_BYTES..][..CIPHERTEXT_BYTES],
            &second[(q - 1) * (CIPHERTEXT_BYTES + 32)..][..CIPHERTEXT_BYTES],
        ];
        for (pass, peer, mine) in [(0, &keys()[q], &own(0)), (1, &fresh_keys[q], &kem_seed)] {
            let parts: [&[u8]; 5] = [&coins, &own(0), peer, &[pass], &(q as u32).to_le_bytes()];
            let coin = hash::short(b"gyre-helped/link-coins", &parts);
            sought.string(&coin);
            sought.string(&encapsulate(peer, &coin).unwrap().1);
            sought.string(&decapsulate(mine, came[pass as usize]).unwrap());
        }
    }
    sought.early = sought.pieces.len();
    links[0].run.iter().for_each(|key| sought.string(key));
    // Its points of each dealer's shares and levels, and its own values with the points that it deals to the others.
    // Keys keep each K and its levels.
    let mut last = 0;
    for p in 0..PARTIES {
        let (n, keyed) = (c.dealt_values(p), if c.is_holder(p) { K_VALUES } else { 0 });
        let values = hash::values(b"gyre-helped/values", &[&fresh(p)[..], &own(p), &name], n);
        let all = levels::deal(&Form::new(M, c.level, c.seeds(p)), &links[p].run[..M], &name, p, &values);
        for b in 0..if p == 0 { M } else { 1 } {
            if !levels::is_seeded(&c.seeds(p), b) {
                forms(&mut sought, &all.points[b], keyed);
                continue;
            }
            let points = levels::from_streams(&links[p].run[b], &name, (p, b), n);
            // A dealer holds no list of a seeded helper's points, only the last of them.
            forms(&mut sought, &points[if p == 0 { 2 * n - 2 } else { 0 }..], if p == 0 { 0 } else { keyed });
            last = !points[2 * n - 1];
        }
        if p == 0 {
            sought.kept_point(&values[..keyed]);
            sought.point(&values[keyed..]);
        }
    }
    // Both dealings of both batches, and the squares and trits of the circuit.
    let (products, [shows, all_pairs]) = (11 * 256 * c.holders, pairs());
    let (mut trits, mut sigmas) = (Vec::new(), Vec::new());
    for (step, what, n, pairs) in [
        (Step::Circuit, &b"circuit"[..], (FRESH + TRIT_DRAWS, shows), shows),
        (Step::Products, b"products", (products, products), all_pairs),
    ] {
        let task = hash::short(b"gyre-helped/keygen-batch", &[&name, what]);
        sought.string(&hash::short(b"gyre-helped/nonce-seed", &[&seed[..], &task]));
        let rid = hash::digest(b"gyre-helped/batch", &[&name, &task, &at(step, 0).1]);
        let [randoms, _] = dealt(&mut sought, &links, &rid, 1, n);
        let [masks, covers] = dealt(&mut sought, &links, &rid, 2, check_counts(1, pairs));
        // The last replies with the tag 3 show the folds' products less masks and covers. A coin takes 16 sharings
        // before each fold, and the last fold 32 more. The masks plus the lanes that return are kept.
        let plan = schedule(pairs);
        let shown: Vec<usize> = (0..seen.len()).filter(|&i| seen[i].0 == step && seen[i].2[0] == 3).collect();
        let (mut mask, mut cover) = (masks.iter(), covers.iter());
        for (f, &i) in shown[shown.len() - plan.len()..].iter().enumerate() {
            mask.nth(if f + 1 == plan.len() { 47 } else { 15 });
            let sent = Reader::new(&seen[i].2[1..]).list(1 << 10).unwrap();
            let lanes = Reader::new(&seen[i + 1].1).list(1 << 10).unwrap();
            assert_eq!(sent.len(), 32 * plan[f] - if f + 1 == plan.len() { 0 } else { 32 });
            for (&value, &lane) in sent.iter().zip(&lanes) {
                let (&r, &z) = (mask.next().unwrap(), cover.next().unwrap());
                sought.point(&[add(add(value, r), z), add(r, lane)]);
            }
        }
        let lanes = |n: usize| Reader::new(&at(step, n).1).list(1 << 20).unwrap();
        if step == Step::Products {
            sigmas.extend(randoms.iter().zip(&lanes(2)).map(|(&r, &lane)| add(r, lane)));
            continue;
        }
        let (first, cubes) = (lanes(2), lanes(3));
        for i in 0..TRIT_DRAWS {
            let (square, r) =
                (add(randoms[FRESH + i], first[RHO_DRAWS + i]), inverse(cube_root(cubes[i]).unwrap()));
            let trit = sub(mul(randoms[RHO_DRAWS + i], r), mul(square, mul(r, r)));
            trits.push(mul(trit, INVERSE_ROOT));
            sought.point(&[square, trits[i]]);
        }
    }
    // Its points of s1 and of each sigma_i, which it keeps as a holder in setting A.
    let s = Vec::from_iter((0..N1 + N2).map(|i| add(mul(3, trits[2 * i]), trits[2 * i + 1])));
    let points = [&s[..N1], &sigmas].concat();
    if c.shared {
        sought.kept_point(&points);
    } else {
        // Its last reply holds MACs, rho, t, a digest, and these points less its masks.
        let mut r = Reader::new(&seen.last().unwrap().2[1 + 32 * M + 32..]);
        let (_, _, sent) = (r.values(N2).unwrap(), r.digest().unwrap(), r.values(c.handed()).unwrap());
        let seeds = levels::mask_seeds(c.holders, c.threshold, 0);
        let (zero, rows) = levels::mask_tables(c.holders, &seeds);
        let stream = |&j: &usize| levels::stream(&links[0].run[M + j], &name, Use::Mask, 0, M + j);
        let (mut streams, mut held) = (Vec::from_iter(seeds.iter().map(stream)), Vec::new());
        for (&point, &v) in points.iter().zip(&sent) {
            held = streams.iter_mut().map(hash::uniform).collect();
            assert_eq!(point, add(v, dot(&zero, &held)));
            sought.point(&[held[0], held[1], dot(&rows[2], &held)]);
        }
        held.chunks(1).for_each(|v| sought.last(v));
        sought.point(&points);
    }
    // The helpers open rho and t as points under MACs. Any kid serves below.
    let opened = |step: Step, n: usize| {
        let (mut r, mut sums) = (Reader::new(&at(step, 0).1), vec![0; n]);
        for &weight in &c.geometry().unwrap().to_lanes[0] {
            let (list, _) = (r.values(n).unwrap(), r.short().unwrap());
            sums.iter_mut().zip(list).for_each(|(sum, v)| *sum = add(*sum, mul(weight, v)));
        }
        sums
    };
    let rho = Vec::from_iter(opened(Step::Rho, 32).iter().map(|&b| b as u8)).try_into().unwrap();
    let public = key::Public::new(&rho, &opened(Step::Vector, N2), &[0; 64], c.shape()).unwrap();
    let a_s1 = apply(&public.stock().a, &points[..N1]);
    let t_points = Reader::new(&at(Step::Rho, 0).2[1..]).values(N2).unwrap();
    sought.point(&a_s1);
    assert!((0..N2).all(|i| t_points[i] == add(a_s1[i], s[N1 + i])));
    sought.point(&s[N1..]);
    let sigma: Vec<u32> = key::sigma(&public, &points[..N1]).iter().flat_map(|e| e.0).collect();
    sought.point(&sigma);
    sought.point(&sigma.iter().map(|&v| mul(2, v)).collect::<Vec<_>>());
    // The points that it opens as coins (the tags of such replies are 4 and 19) and those of rho are public.
    for (_, _, reply) in seen.iter().filter(|s| s.2[0] == 4 || s.2[0] == 19) {
        sought.public(&Reader::new(&reply[1..]).list(64).unwrap());
    }
    sought.public(&Reader::new(&at(Step::Form, 0).2[1..]).values(32).unwrap());
    sought.run = sought.pieces.len();
    // What keys keep: its pair keys and private seed, and in setting B the first holder's shares and K.
    links[0].lasting[1..].iter().for_each(|key| sought.string(key));
    sought.string(&hash::short(b"gyre-helped/private", &[&seed[..], &own(0), &name]));
    assert_eq!(holder.is_none(), c.shared);
    if let Some(holder) = holder {
        sought.kept_point(holder.s1());
        holder.sigma().iter().flatten().chain(holder.k()).for_each(|e| sought.kept_point(&e.0));
    }
    sought.kept = sought.pieces.len();
    sought.string(&own(0));
    (sought, sigma[..16].iter().map(|v| !v).collect(), last)
}

fn search() {
    assert!(SIZES.set(fold_sizes()).is_ok());
    let learning = Builder::new().stack_size(16 * DEPTH).spawn(|| ct::wiped!(4 * DEPTH, { learn() }));
    let (sought, turned, last) = learning.unwrap().join().unwrap();
    let (early, all, kept) = (sought.early, sought.run, sought.kept);
    assert!(SOUGHT.set(sought).is_ok());
    assert_eq!(in_memory(kept), (false, false), "the test itself holds a copy");
    let (mut seen, mut steps, mut end) = (Vec::new(), Vec::new(), None);
    let look = |step: Step, _: &[u8], _: &[u8]| {
        steps.push(step);
        match step {
            Step::Start | Step::Deals => seen.push((step, in_memory(early).1)),
            Step::Vector => seen.push((step, in_memory(all) == (true, true))),
            _ => {}
        }
    };
    let mut keys = None;
    let left = run(End::Whole, look, |_| (end, keys) = (Some(in_memory(all)), Some(in_memory(kept))));
    // The seeds are there at the start and gone once the dealings are taken. Points and run keys are there as the
    // products' batch begins, and gone once the echo on kid has left and the holders of setting B are done.
    assert_eq!(seen, [(Step::Start, true), (Step::Deals, false), (Step::Vector, true)]);
    assert_eq!(end, Some((false, false)), "points or keys of the run are left at the end");
    assert_eq!(left, [0; 0], "rounds left secrets in dead stack");
    assert_eq!(MADE.load(Relaxed), 0, "Party::new left secrets in dead stack");
    assert_eq!(keys, Some((true, true)), "keys keep their levels, shares and pair keys");
    assert_eq!(in_memory(kept), (false, false), "keys that were taken and dropped are left");
    // A refusal in the links, early and late in each batch, between the batches and at the echo on kid, and a drop in
    // the links, between two folds and before that echo. The keys go too.
    let first = |step: Step| steps.iter().position(|s| *s == step).unwrap();
    let (circuit, products, echo) = (first(Step::Circuit), first(Step::Products), steps.len());
    let refused =
        [first(Step::Ciphers), circuit + 1, circuit + 9, first(Step::Rho), products + 2, echo - 1, echo];
    let dropped = [first(Step::Ciphers), first(Step::Vector), products + 9, echo];
    for cut in refused.map(End::Refused).into_iter().chain(dropped.map(End::Dropped)) {
        let left = run(cut, |_, _, _| {}, |_| end = Some(in_memory(kept)));
        assert_eq!((end, left), (Some((false, false)), vec![]), "after {cut:?}");
    }
    assert_eq!(FREED.load(Relaxed), 0, "blocks were freed with secrets of the run");
    // The controls: a list of points that grows by push, a short list, and a seed in dead frames.
    watched(|| {
        let mut grown = Vec::new();
        turned.iter().for_each(|v| black_box(&mut grown).push(!v));
        grown.zeroize();
    });
    assert_eq!(FREED.load(Relaxed), 1);
    watched(|| drop(black_box(vec![0, !last])));
    assert_eq!(FREED.load(Relaxed), 2);
    let top = watched(|| litter(&fresh(0))).1;
    assert!(in_dead_stack(top) && in_memory(early).1);
}

/// The whole search, on a thread with room for it.
pub fn run_search() {
    Builder::new().stack_size(16 * DEPTH).spawn(search).unwrap().join().unwrap();
}
