//! What the long calls of a party leave on the stack. The stack is marked before each call of key generation, an
//! import, a store, a batch and signing but relay, sid, plan and the five calls that wipe_stack.rs reads. After the
//! call the dead frames hold the mark, zeros and parts of the public matrix A, but for 128 bytes, such as return
//! addresses. A call may leave as many more as its arguments have (some 800 where a state moves by value), and one that
//! leaves parts of A 320 more, for the frames that expand it from rho. Signing goes on until attempts have ended in
//! all ways.
#![allow(unsafe_code)]

#[path = "common/frames.rs"]
mod frames;
#[path = "common/links.rs"]
mod links;

use frames::{DEPTH, MARK, below, dead, fill};
use harness::seed::Seeds;
use links::Links;
use mldsa::Set;
use nunatak::keygen::{self, Job, Keygen, Listed, Share};
use nunatak::party::{Party, Signed};
use nunatak::{Abort, Roles};
use std::collections::HashSet;
use std::hint::black_box;

/// What calls left: the name, the bytes that move by value, and the dead frames from the first byte that was touched.
type Left = Vec<(&'static str, usize, Vec<u8>)>;

/// The value of a call on a marked stack, with what it left.
fn after<T>(left: &mut Left, name: &'static str, call: impl FnOnce() -> T) -> T {
    let (moved, mut stack) = (size_of_val(&call), vec![0; DEPTH - 512]);
    fill();
    let out = below(call);
    dead(&mut stack);
    let low = stack.iter().position(|&b| b != MARK).unwrap();
    assert!(low > 0, "{name} goes deeper than the read");
    left.push((name, moved, stack.split_off(low)));
    out
}

/// The calls that left more than they may, under the matrix of this public key, with the count of bytes.
fn over(left: &mut Left, pk: &[u8]) -> Vec<(&'static str, usize)> {
    let a = mldsa::sample::expand_a(Set::MlDsa65, &pk[..32].try_into().unwrap());
    let entries = a.rows[..a.k].iter().flat_map(|row| &row[..a.l]);
    let words: Vec<Vec<u8>> = entries.map(|p| p.iter().flat_map(|v| v.to_ne_bytes()).collect()).collect();
    let public: HashSet<&[u8]> = words.iter().flat_map(|entry| entry.windows(16)).collect();
    let count = |(name, moved, stack): (&'static str, usize, Vec<u8>)| {
        let mut rest = stack.clone();
        for (i, part) in stack.windows(16).enumerate() {
            if part[0] != 0 && public.contains(part) {
                rest[i..i + 16].fill(0);
            }
        }
        let n = rest.iter().filter(|&&b| b != 0 && b != MARK).count();
        (n > 128 + moved + if rest == stack { 0 } else { 320 }).then_some((name, n))
    };
    left.drain(..).filter_map(count).collect()
}

/// The rounds of a run from these states, on links with no authentication.
fn rounds(left: &mut Left, job: Job, steps: usize, states: Vec<Listed>) -> Vec<Share> {
    let (listed, replies): (Vec<_>, Vec<_>) =
        states.into_iter().map(|s| after(left, "round 0", || s.round(&[])).unwrap()).unzip();
    let inputs = keygen::relay(job, 0, &replies).unwrap();
    let bind = |(i, s): (usize, Listed)| after(left, "bind", || s.bind(&inputs[i])).unwrap();
    let (bound, heads): (Vec<_>, Vec<_>) = listed.into_iter().enumerate().map(bind).unzip();
    let other = |i: usize, k: usize| &heads[(0..3).filter(|&j| j != i).nth(k).unwrap()];
    let check = |(i, s): (usize, keygen::Bound)| {
        after(left, "checked", || s.checked(other(i, 0), other(i, 1))).unwrap()
    };
    let (mut states, mut replies): (Vec<_>, Vec<_>) = bound.into_iter().enumerate().map(check).unzip();
    for step in 2..steps - 1 {
        let inputs = keygen::relay(job, step, &replies).unwrap();
        let round = |(i, s): (usize, Keygen)| after(left, "round", || s.round(&inputs[i])).unwrap();
        (states, replies) = states.into_iter().enumerate().map(round).unzip();
    }
    let inputs = keygen::relay(job, steps - 1, &replies).unwrap();
    states
        .into_iter()
        .enumerate()
        .map(|(i, s)| after(left, "finish", || s.finish(&inputs[i])).unwrap())
        .collect()
}

/// Sets the bit of the kind of each item in a signing message: 2 is a close, 4 a release, 5 a reject and 6 a skip.
fn kinds(message: &[u8], seen: &mut u8) {
    let mut at = 5;
    while at < message.len() {
        *seen |= 1 << message[at];
        at += if message[at] == 0 { 69 } else { 5 };
        at += 4 + u32::from_le_bytes(message[at..at + 4].try_into().unwrap()) as usize;
    }
}

fn run() {
    let left = &mut Vec::new();
    let (r, seeds) = (Roles::new(2, 0, 1).unwrap(), Seeds::Fixed("wipe-frames"));
    let seed = |label: &str, i: usize, n: u64| Box::new(seeds.get::<32>(label, i, n));
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(Set::MlDsa65, &seed("key", 0, 0), &mut pk, &mut sk));
    let (split, list) = (seed("split", 0, 0), Links::unsigned(seeds).keys);
    let dealt = after(left, "split", || keygen::split(&sk, &split, &list)).unwrap();
    let (mut new, mut imports) = (Vec::new(), Vec::new());
    for i in 0..3 {
        let (fresh, identity) = (seed("fresh", i, 0), seed("identity", i, 0));
        new.push(after(left, "new", || Listed::new(i, r, &list, &fresh, &identity, 0)).unwrap());
        imports.push(
            after(left, "import", || Listed::import(i, &dealt[i], &list, &fresh, &identity, 1)).unwrap(),
        );
    }
    rounds(left, Job::Import, 4, imports);
    assert_eq!(over(left, &pk), Vec::new(), "a split and an import");
    let shares = rounds(left, Job::Generate(r), 9, new);
    let stored = after(left, "encode", || shares[0].encode()).unwrap();
    assert!(after(left, "decode", || Share::decode(&stored)).is_some());
    after(left, "seal", || keygen::seal(&shares[0].salts()[1], &shares[0].s1()[1], &shares[0].s2()[1]))
        .unwrap();
    let mut p: Vec<Party> =
        shares.iter().map(|s| after(left, "from_share", || Party::from_share(s)).unwrap()).collect();
    assert_eq!(over(left, shares[0].pk()), Vec::new(), "key generation");
    let mut seen = 0;
    for n in 1.. {
        let plan = p[0].plan(r, 4);
        let m0 = p[0].begin(plan, &seed("n1", 0, n), n).unwrap();
        let n2 = p[1].join(r, &m0, &seed("n2", 0, n), n).unwrap();
        let rq = after(left, "ask", || p[0].ask(&n2)).unwrap();
        let reply = after(left, "deal", || p[2].deal(r, &rq)).unwrap();
        let mut next = Some(after(left, "dealt", || p[0].dealt(&reply)).unwrap());
        let mut to = 1;
        while let Some(message) = next {
            next = after(left, "exchange", || p[to].exchange(&message)).unwrap();
            to = 1 - to;
        }
        let mut approval = p[1].approve(r, b"", b"frames").unwrap();
        let mut message = after(left, "sign", || p[0].sign(r, b"", b"frames", 2)).unwrap();
        loop {
            let reply = after(left, "cosign", || p[1].cosign(&mut approval, &message)).unwrap();
            kinds(&message, &mut seen);
            kinds(&reply, &mut seen);
            match after(left, "signing", || p[0].signing(&reply)) {
                Ok(Signed::Send(next)) => message = next,
                Ok(Signed::Signature(_)) | Err(Abort::Used) => break,
                Err(abort) => panic!("{abort:?}"),
            }
        }
        assert_eq!(over(left, shares[0].pk()), Vec::new(), "a batch and signing");
        if seen == 0x7f {
            break;
        }
    }

    // The control: a call with no wipe.
    after(left, "control", || black_box(&mut [7u8; 2048]).fill(7));
    assert_eq!(over(left, &pk).len(), 1);
}

#[test]
fn long_calls_leave_little_on_the_stack() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}
