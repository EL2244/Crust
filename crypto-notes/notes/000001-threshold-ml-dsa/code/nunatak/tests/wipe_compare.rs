//! What the proofs, a batch, key generation and an import leave in freed heap blocks, by comparison. Each case runs
//! twice, on other secrets. A block that a call frees must be equal in both runs, so that it reads no secret, once
//! the test has struck from it addresses, strings of 16 bytes or more that the run makes known, and up to seven
//! bytes, such as padding. A batch makes its name and its messages known. Key generation adds pk, t0 and the
//! encapsulation keys as decoded. Batches and key generation stop at a lost message or a failed MAC or head, and key
//! generation also at four false values under a good MAC. The test does not read the stack, and it plays no signing,
//! whose steps differ from run to run.
#![allow(unsafe_code)]

#[path = "common/handing.rs"]
mod handing;
#[path = "common/links.rs"]
mod links;

use harness::seed::Seeds;
use links::{Caller, Links};
use mldsa::{Set, Stream, Xof};
use nunatak::engine::{self, OldNonce, Plan};
use nunatak::field::{Field, Fq11, Gf256};
use nunatak::keygen::{self, DEALT, Job, Listed, Share};
use nunatak::params::{LANES, LEVELS};
use nunatak::party::Party;
use nunatak::proof::{self, Coin, First, Prover, Second, Shape};
use nunatak::{Roles, hash};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::HashSet;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering::SeqCst};

/// Bytes kept of freed blocks in one run.
const CAP: usize = 1 << 26;
/// Bytes in which a block may differ between the runs.
const SLACK: usize = 7;
/// No message is lost or changed.
const NEVER: usize = usize::MAX;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
}
static LOG: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
static AT: AtomicUsize = AtomicUsize::new(0);
static LOW: AtomicUsize = AtomicUsize::new(usize::MAX);
static HIGH: AtomicUsize = AtomicUsize::new(0);

/// The length of bytes up to the last that is not zero.
fn used(bytes: &[u8]) -> usize {
    bytes.iter().rposition(|&b| b != 0).map_or(0, |i| i + 1)
}

/// The system's allocator, with fresh blocks zeroed and every growth a move. It keeps the size and the bytes of each
/// block that a watched call frees, and the range of the addresses that it has given.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(layout) };
        LOW.fetch_min(p as usize, SeqCst);
        HIGH.fetch_max(p as usize + layout.size(), SeqCst);
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if ON.get() {
            let n = used(unsafe { std::slice::from_raw_parts(p, layout.size()) });
            let at = AT.fetch_add(16 + n, SeqCst);
            if at + 16 + n <= CAP {
                let (log, head) = (LOG.load(SeqCst), [layout.size() as u64, n as u64]);
                unsafe {
                    std::ptr::copy_nonoverlapping(head.as_ptr().cast(), log.add(at), 16);
                    std::ptr::copy_nonoverlapping(p, log.add(at + 16), n);
                }
            }
        }
        unsafe { System.dealloc(p, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs a call with its freed blocks kept.
fn watched<T>(call: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = call();
    ON.set(false);
    out
}

/// The blocks kept since the last call, in order, with zeros for each part of 16 bytes that a known string holds and
/// for each word that may be an address of the heap.
fn freed(known: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let end = AT.swap(0, SeqCst);
    assert!(end <= CAP, "the log is too short");
    let log = unsafe { std::slice::from_raw_parts(LOG.load(SeqCst), end) };
    let number = |at: usize| u64::from_ne_bytes(log[at..at + 8].try_into().unwrap()) as usize;
    let parts: HashSet<&[u8]> = known.iter().flat_map(|string| string.windows(16)).collect();
    let heap = LOW.load(SeqCst) as u64..=HIGH.load(SeqCst) as u64;
    let (mut out, mut at) = (Vec::new(), 0);
    while at < end {
        let (size, n) = (number(at), number(at + 8));
        let mut whole = log[at + 16..at + 16 + n].to_vec();
        whole.resize(size.min(n + 15), 0);
        let mut block = whole.clone();
        for (i, part) in whole.windows(16).enumerate() {
            if parts.contains(part) {
                block[i..i + 16].fill(0);
            }
        }
        for word in block.as_chunks_mut::<8>().0 {
            if heap.contains(&u64::from_ne_bytes(*word)) {
                *word = [0; 8];
            }
        }
        block.resize(size, 0);
        out.push(block);
        at += 16 + n;
    }
    out
}

/// The places and sizes of the blocks that read a secret, as two runs show them. The runs free blocks of the same
/// sizes in the same order.
fn secret(one: &[Vec<u8>], two: &[Vec<u8>]) -> Vec<(usize, usize)> {
    assert!(!one.is_empty() && one.iter().map(Vec::len).eq(two.iter().map(Vec::len)), "other blocks");
    let apart = |i: usize| one[i].iter().zip(&two[i]).filter(|(x, y)| x != y).count() > SLACK;
    (0..one.len()).filter(|&i| apart(i)).map(|i| (i, one[i].len())).collect()
}

/// A stream of one run for one purpose.
fn stream(seeds: Seeds, label: &str) -> Stream {
    Xof::labelled(b"nunatak/test").with(&seeds.get::<32>(label, 0, 0)).finish()
}

/// How a run of a proof ends.
#[derive(Clone, Copy, Debug, PartialEq)]
enum End {
    /// The three roles drop after this many levels.
    Stop(usize),
    /// At this level the prover takes a node for a coin, V1 a coin of the wrong kind and V2 a message whose last
    /// value is out of range, or cut where all bytes are in range.
    Refuse(usize),
    /// Both verifiers finish.
    Finish,
    /// The control: they finish, and the prover's last message drops unwiped.
    Leak,
}

/// One proof in boxed roles, as a signer keeps them, on the tables, streams and coins of these seeds.
fn proof<F: Field>(seeds: Seeds, oracle: bool, end: End, base: fn(&mut Stream) -> F::Base) -> Vec<Vec<u8>> {
    let shape = Shape { products: (0..150).map(|j| 1 + j % 4).collect() };
    let mut s = stream(seeds, "tables");
    let mut table = |n: usize| -> Vec<F::Base> { (0..LANES * n).map(|_| base(&mut s)).collect() };
    let (u, v) = (table(shape.slots()), table(shape.slots()));
    let (l1, l2) = (table(shape.relations()), table(shape.relations()));
    let mut head = [0; 64];
    s.squeeze(&mut head);
    let first =
        if oracle { Coin::Oracle([7; 64], head) } else { Coin::Weights(head[..32].try_into().unwrap()) };
    let points: Vec<F> = (0..LEVELS).map(|_| F::coin(&mut s)).collect();
    let coin = |i: usize| if i == 0 { first } else { Coin::Point(points[i - 1]) };
    let (mut p1, mut p2) = (stream(seeds, "v1"), stream(seeds, "v2"));
    let (mut q1, mut q2) = (stream(seeds, "v1"), stream(seeds, "v2"));
    let mut p = watched(|| Box::new(Prover::<F>::new(&shape, &u, &v).unwrap()));
    let mut v1 = watched(|| Box::new(First::<F>::new(&shape, &u, &l1).unwrap()));
    let mut v2 = watched(|| Box::new(Second::<F>::new(&shape, &v, &l2).unwrap()));
    let mut message = Vec::new();
    for i in 0..LEVELS {
        if end == End::Stop(i) {
            break;
        }
        if end == End::Refuse(i) {
            message = vec![255; proof::sent(shape.slots())[i] * F::BYTES];
            let last = message.len() - F::BYTES;
            message[..last].chunks_mut(F::BYTES).for_each(|value| F::draw(&mut s).to_bytes(value));
            let cut = message.len() - F::from_bytes(&message[last..]).is_some() as usize;
            assert!(watched(|| p.level(Coin::Point(F::node(3)), &mut p1, &mut p2)).is_err());
            assert!(watched(|| v1.level(coin((i == 0) as usize), &mut q1)).is_err());
            assert!(watched(|| v2.level(coin(i), &message[..cut], &mut q2)).is_err());
            break;
        }
        message = watched(|| p.level(coin(i), &mut p1, &mut p2)).unwrap();
        watched(|| v1.level(coin(i), &mut q1)).unwrap();
        watched(|| v2.level(coin(i), &message, &mut q2)).unwrap();
    }
    if end == End::Finish || end == End::Leak {
        watched(|| (v1.finish(points[LEVELS - 1]).unwrap(), v2.finish(points[LEVELS - 1]).unwrap()));
    } else {
        watched(|| drop((v1, v2)));
    }
    watched(|| drop(p));
    if end == End::Leak {
        watched(|| drop(message));
    }
    freed(&[])
}

/// Values as words, as they lie in memory.
fn words(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|v| v.to_ne_bytes()).collect()
}

/// A run of key generation or an import: the replies of each round, sid, and the shares if it ends.
type Run = (Vec<Vec<Vec<u8>>>, [u8; 64], Vec<Share>);

/// The strings that a run makes known: sid, the replies as sent, and the encapsulation keys as decoded.
fn sent(run: &Run) -> Vec<Vec<u8>> {
    let mut known = run.0.concat();
    for key in run.0[0].iter().flat_map(|hello| hello[32..].chunks(1568)) {
        let pair = |b: &[u8; 3]| [b[0], b[1] & 15, b[1] >> 4 | b[2] << 4, b[2] >> 4];
        known.push(key.as_chunks::<3>().0.iter().flat_map(pair).collect());
    }
    known.push(run.1.to_vec());
    known
}

/// How a run of key generation or an import is changed.
#[derive(Clone, Copy)]
enum Change {
    /// The input of party at % 3 at step at / 3 has one bit changed (from step 3 on in its last MAC if it has one,
    /// else in its head).
    Bit(usize),
    /// Party 0, whose messages here have no head, sets three bytes of its message of a step to a party at a place,
    /// under a good MAC. It holds these pair keys.
    Lie(usize, usize, usize, [[u8; 32]; 3]),
    /// The owner of an import moves the first value of piece 2 for both holders.
    Moved,
}

/// Party 0's reply of a step, with three bytes of 255 from a place of its message to a party, under the link's MAC.
fn lie(job: Job, sid: &[u8; 64], key: &[u8; 32], (step, to, at): (usize, usize, usize), reply: &mut [u8]) {
    let start: usize = (0..to).map(|j| keygen::length(job, step, 0, j)).sum();
    let (body, tag) = reply[start..].split_at_mut(keygen::length(job, step, 0, to) - 32);
    let pad = |body: &mut [u8], tag: &[u8]| {
        let name = hash::sid(&[&sid[..], &tag[..32]].concat());
        let mut pad = hash::stream(key, &name, b"nunatak/keygen-pad", 3 * step as u32);
        body.iter_mut().for_each(|b| *b ^= pad.byte());
    };
    pad(body, tag);
    body[at..at + 3].fill(255);
    let mut one = [0; 32];
    hash::stream(key, sid, b"nunatak/keygen-link", 3 * step as u32).squeeze(&mut one);
    tag[..32].copy_from_slice(&hash::mac(&one, b"nunatak/keygen-link", body));
    pad(body, tag);
}

/// The rounds and the last delivery from these states. At the first refusal all states drop.
fn rounds(job: Job, states: Vec<Listed>, change: Change) -> Run {
    let steps = if job == Job::Import { 4 } else { 9 };
    let mut states = Caller::all(&Links::unsigned(Seeds::Fixed("links")), job, states);
    let (mut inputs, mut wire, mut sid) = (vec![Vec::new(); 3], Vec::new(), [0; 64]);
    for step in 0..=steps {
        if let Change::Bit(at) = change
            && at / 3 == step
        {
            let (state, input) = (states.remove(at % 3), &mut inputs[at % 3]);
            let place = if step < 3 { 0 } else { input.len() - 1 };
            input[place] ^= 1;
            assert!(
                watched(|| if step == steps { state.finish(input).err() } else { state.round(input).err() })
                    .is_some()
            );
            states.into_iter().for_each(|state| watched(|| drop(state)));
            return (wire, sid, Vec::new());
        }
        if step < steps {
            let round = |(i, s): (usize, Caller)| watched(|| s.round(&inputs[i])).ok();
            let (next, mut replies): (Vec<_>, Vec<_>) =
                states.into_iter().enumerate().filter_map(round).unzip();
            wire.push(replies.clone());
            if next.len() < 3 {
                next.into_iter().for_each(|state| watched(|| drop(state)));
                return (wire, sid, Vec::new());
            }
            sid = next[0].sid().unwrap_or(sid);
            if let Change::Lie(when, to, at, keys) = change
                && when == step
            {
                lie(job, &sid, &keys[3 - to], (step, to, at), &mut replies[0]);
                wire.push(replies.clone());
            }
            inputs = links::relay(job, step, &replies).unwrap();
            states = next;
        }
    }
    let finish = |(i, s): (usize, Caller)| watched(|| s.finish(&inputs[i])).unwrap();
    (wire, sid, states.into_iter().enumerate().map(finish).collect())
}

/// A generation, or the split and import of the stock key of this seed, on these seeds. An import first refuses
/// bytes with a false digest, and bytes whose last value is out of range.
fn run(job: Job, seeds: Seeds, stock: &[u8; 32], change: Change) -> Run {
    let own = |i: usize| (seeds.get::<32>("fresh", i, 0), seeds.get::<32>("identity", i, 0));
    let (own, list) = ([own(0), own(1), own(2)], Links::unsigned(Seeds::Fixed("links")).keys);
    if let Job::Generate(roles) = job {
        let new = |i: usize| watched(|| Listed::new(i, roles, &list, &own[i].0, &own[i].1, 0)).unwrap();
        return rounds(job, (0..3).map(new).collect(), change);
    }
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(Set::MlDsa65, stock, &mut pk, &mut sk));
    let seed = seeds.get("split", 0, 0);
    let mut dealt = watched(|| keygen::split(&sk, &seed, &list)).unwrap();
    let mut high = dealt[0].to_vec();
    high[handing::BODY - 3..handing::BODY].fill(255);
    for bytes in [handing::closed(0, &high), high] {
        assert!(watched(|| Listed::import(0, &bytes, &list, &own[0].0, &own[0].1, 0)).is_err());
    }
    for i in 0..2 * matches!(change, Change::Moved) as usize {
        dealt[i][handing::BODY - 8096] ^= 1;
        let closed = handing::closed(i, &dealt[i]);
        dealt[i].copy_from_slice(&closed);
    }
    let import = |i: usize| watched(|| Listed::import(i, &dealt[i], &list, &own[i].0, &own[i].1, 0)).unwrap();
    let states = (0..3).map(import).collect();
    watched(|| drop(dealt));
    rounds(job, states, change)
}

/// Known strings, pair keys and freed blocks.
type Whole = (Vec<Vec<u8>>, [[u8; 32]; 3], Vec<Vec<u8>>);

/// What a whole run makes known, its pair keys, and the blocks that it frees, with the drop of its shares. The last
/// block is the control, a copy of a piece that drops unwiped.
fn whole(job: Job, seeds: Seeds) -> Whole {
    let run = run(job, seeds, &seeds.get("stock", 0, 0), Change::Bit(NEVER));
    let (mut known, shares) = (sent(&run), run.2);
    let keys = [0, 1, 2].map(|j| shares[(j + 1) % 3].keys()[j]);
    known.extend([shares[0].pk().to_vec(), words(shares[0].t0())]);
    let copy = shares[0].s1()[1].clone();
    shares.into_iter().for_each(|share| watched(|| drop(share)));
    watched(|| drop(copy));
    let blocks = freed(&known);
    (known, keys, blocks)
}

/// One batch under a plan, which adds its messages and then its name to known. Message number at of the exchange, if
/// it comes, is lost or has its last bit changed.
fn batch(
    p: &mut [Party],
    plan: Plan,
    seeds: Seeds,
    clock: u64,
    at: usize,
    lost: bool,
    known: &mut Vec<Vec<u8>>,
) {
    let (r, n1, n2) = (plan.roles, seeds.get("n1", 0, clock), seeds.get("n2", 0, clock));
    let m0 = watched(|| p[r.first].begin(plan, &n1, clock)).unwrap();
    let back = watched(|| p[r.second].join(r, &m0, &n2, clock)).unwrap();
    let rq = watched(|| p[r.first].ask(&back)).unwrap();
    let reply = watched(|| p[r.dealer].deal(r, &rq)).unwrap();
    let mut next = Some(watched(|| p[r.first].dealt(&reply)).unwrap());
    let sid = hash::sid(&rq[..rq.len() - 2 * engine::REQUEST_TAG]);
    known.extend([m0, back, rq, reply]);
    let mut count = 0;
    while let Some(mut message) = next.take() {
        known.push(message.clone());
        let to = &mut p[[r.second, r.first][count % 2]];
        if count != at {
            next = watched(|| to.exchange(&message)).unwrap();
        } else if !lost {
            *message.last_mut().unwrap() ^= 1;
            assert!(watched(|| to.exchange(&message)).is_err());
        }
        count += 1;
    }
    known.push(sid.to_vec());
}

/// On one stock key, a batch of one attempt, a batch on a fresh nonce and the nonce of the first, which ends as `at`
/// and `lost` say, and the drop of the parties. The last block is the control, a copy of pair keys that drops unwiped.
fn batches(seeds: Seeds, at: usize, lost: bool) -> Vec<Vec<u8>> {
    let r = Roles::new(2, 0, 1).unwrap();
    let shares = run(Job::Import, seeds, &[5; 32], Change::Bit(NEVER)).2;
    let mut p: Vec<Party> = shares.iter().map(|share| Party::from_share(share).unwrap()).collect();
    let (mut known, copy) = (Vec::new(), shares[0].keys().concat());
    freed(&[]);
    let plan = Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
    batch(&mut p, plan, seeds, 1, NEVER, false, &mut known);
    let old = OldNonce { sid: known[known.len() - 1][..].try_into().unwrap(), number: 0 };
    let plan = Plan { roles: r, fresh: 1, old: vec![old], attempts: vec![0, 1] };
    batch(&mut p, plan, seeds, 2, at, lost, &mut known);
    assert_eq!(at == NEVER, p[r.first].ready(r) + p[r.second].ready(r) == 6);
    watched(|| p[r.first].abandon());
    p.into_iter().for_each(|party| watched(|| drop(party)));
    watched(|| drop(copy));
    freed(&known)
}

/// Each end of a proof under both kinds of first coin.
fn proofs<F: Field>(base: fn(&mut Stream) -> F::Base) {
    let ends = (0..=LEVELS).map(End::Stop).chain((0..LEVELS).map(End::Refuse));
    for end in ends.chain([End::Finish, End::Leak]) {
        for oracle in [false, true] {
            let [one, two] = BOTH.map(|seeds| proof::<F>(seeds, oracle, end, base));
            let found = secret(&one, &two);
            assert_eq!(
                found.len(),
                (end == End::Leak) as usize,
                "{end:?}, blocks by place and size: {found:?}"
            );
        }
    }
}

/// The seeds of the two runs.
const BOTH: [Seeds; 2] = [Seeds::Fixed("wipe-one"), Seeds::Fixed("wipe-two")];

#[test]
fn freed_blocks_read_no_secret() {
    LOG.store(unsafe { System.alloc_zeroed(Layout::from_size_align(CAP, 8).unwrap()) }, SeqCst);
    assert!(!LOG.load(SeqCst).is_null());
    proofs::<Gf256>(|s| s.byte() & 1);
    proofs::<Fq11>(hash::below_q);

    // A batch ends, or stops at the dealer's proof, within the openings or within the signers' proofs.
    let lost = [NEVER, 5, 33, 36].map(|at| (at, true));
    for (at, lost) in lost.into_iter().chain([0, 1, 20, 37, 40].map(|at| (at, false))) {
        let [one, two] = BOTH.map(|seeds| batches(seeds, at, lost));
        assert_eq!(secret(&one, &two), [(one.len() - 1, 96)], "message {at} of a batch, and the control");
    }

    // Key generation and an import end, or each party refuses at each step after the first. The dealer also gives E2
    // a level out of range, E1 a false hash of rho and E2 a false piece of t, and an owner deals pieces of another key.
    let lies = [(2, 2, DEALT / 256 * 736), (6, 1, 0), (6, 2, 40)];
    for (job, steps) in [(Job::Generate(Roles::new(0, 1, 2).unwrap()), 9), (Job::Import, 4)] {
        let [first, second] = BOTH.map(|seeds| whole(job, seeds));
        assert_eq!(
            secret(&first.2, &second.2),
            [(first.2.len() - 1, 5120)],
            "{job:?}, and the control after it"
        );
        let more = if job == Job::Import { 1 } else { lies.len() };
        for case in 3..3 * steps + 3 + more {
            let [one, two] = [(BOTH[0], &first), (BOTH[1], &second)].map(|(seeds, whole)| {
                let change = match case.checked_sub(3 * steps + 3) {
                    None => Change::Bit(case),
                    Some(_) if job == Job::Import => Change::Moved,
                    Some(k) => Change::Lie(lies[k].0, lies[k].1, lies[k].2, whole.1),
                };
                let run = run(job, seeds, &seeds.get("stock", 0, 0), change);
                assert!(run.2.is_empty(), "{job:?}, case {case} ends in a refusal");
                freed(&[&whole.0[..], &sent(&run)].concat())
            });
            assert_eq!(secret(&one, &two), Vec::new(), "{job:?}, case {case}");
        }
    }
}
