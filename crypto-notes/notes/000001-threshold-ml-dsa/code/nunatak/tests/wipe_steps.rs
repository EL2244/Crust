//! What the steps below Party leave on the stack of a caller that takes them itself. The stack is marked before each
//! call of engine and online on secrets. After the call the dead frames hold the mark, zeros, public values (A, tr,
//! the batch's name, mu, the commitment hash and the challenge) and words that may be addresses or lengths, but for
//! 64 bytes. They hold no 8 bytes in a row of a pair key, the MAC key of signing, a tag, a mask of a tag or a key of a
//! tag on eta. Signing goes on until attempts have ended in a close, a reject, a release and a skip.
#![allow(unsafe_code)]
mod common;
#[path = "common/frames.rs"]
mod frames;

use frames::{DEPTH, MARK, below, dead, fill};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::{PublicKey, Q, Set};
use nunatak::engine::{self, Keys, Prepared};
use nunatak::keygen::Share;
use nunatak::online::{self, BatchHeld, Held, KeyHeld, Step3};
use nunatak::pieces::{self, AttemptPiece, NoncePiece};
use nunatak::tags::{self, Chi};
use nunatak::{Plan, Roles, hash};
use std::collections::HashSet;
use std::hint::black_box;

/// Parts of public and of secret strings, and the dead frames of each call since the last test.
#[derive(Default)]
struct Watch {
    public: HashSet<[u8; 16]>,
    secret: HashSet<[u8; 8]>,
    left: Vec<(&'static str, Vec<u8>)>,
}

impl Watch {
    fn show(&mut self, string: &[u8]) {
        self.public.extend(string.windows(16).map(|part| <[u8; 16]>::try_from(part).unwrap()));
    }

    fn hide(&mut self, string: &[u8]) {
        self.secret.extend(string.windows(8).map(|part| <[u8; 8]>::try_from(part).unwrap()));
    }

    /// The value of a call on a marked stack. It moves to the heap below the mark, as a state that a caller keeps.
    fn call<T>(&mut self, name: &'static str, call: impl FnOnce() -> T) -> T {
        let mut stack = vec![0; DEPTH - 512];
        fill();
        let out = below(|| Box::new(call()));
        dead(&mut stack);
        let low = stack.iter().position(|&b| b != MARK).unwrap();
        assert!(low > 0, "{name} goes deeper than the read");
        self.left.push((name, stack.split_off(low)));
        *out
    }

    /// The calls that left a part of a secret string or more than 64 other bytes, with the count of these bytes.
    fn over(&mut self) -> Vec<(&'static str, usize)> {
        let count = |(name, stack): (&'static str, Vec<u8>)| {
            let mut rest = stack.clone();
            for (i, part) in stack.windows(16).enumerate() {
                if part[0] != 0 && self.public.contains(part) {
                    rest[i..i + 16].fill(0);
                }
            }
            // The read ends at a whole word. A challenge has the values 0, 1 and q - 1.
            for word in rest.rchunks_exact_mut(8) {
                let (low, high) = word.split_at_mut(4);
                let top = u32::from_ne_bytes(high[..].try_into().unwrap());
                if top >> 16 == 0 || top == Q - 1 && (low[1..] == [0; 3] || low == high) {
                    word.fill(0);
                }
            }
            let n = rest.iter().filter(|&&b| b != 0 && b != MARK).count();
            (n > 64 || stack.windows(8).any(|part| self.secret.contains(part))).then_some((name, n))
        };
        std::mem::take(&mut self.left).into_iter().filter_map(count).collect()
    }
}

/// What signer e (0 for E1, 1 for E2) holds for the key, the batch and attempt t, formed as Party forms it.
fn holdings(
    share: &Share,
    e: usize,
    pk: &PublicKey,
    p: &Prepared,
    t: usize,
) -> (KeyHeld, BatchHeld, Box<Held>) {
    let (own, common, sid, j) = (1 - e, 2, &p.sid, t as u32);
    let (mine, both) = (&share.keys()[own], &share.keys()[common]);
    let key = KeyHeld {
        own1: share.s1()[own].clone(),
        own2: share.s2()[own].clone(),
        common1: share.s1()[common].clone(),
        common2: share.s2()[common].clone(),
        t0: share.t0().to_vec(),
        pk: pk.clone(),
    };
    let batch = BatchHeld {
        sid: *sid,
        key_tags: (0..256).map(|k| tags::decode(&p.tags, 27 * k).unwrap()).collect(),
        chi: Chi::of(mine, sid),
        key_masks: tags::key_masks(mine, sid),
        mac_key: hash::online_mac_key(both, sid),
    };
    let (y, yc) = (NoncePiece::expand(mine, sid, j), NoncePiece::expand(both, sid, j));
    let (m, mc) = (AttemptPiece::expand(mine, sid, j), AttemptPiece::expand(both, sid, j));
    let xi2 = |y: &NoncePiece, m: &AttemptPiece, g: Option<&[u8]>| {
        pieces::commit_xi(&pieces::commit_x(&pieces::commitment(&pk.a, y, m, g), &m.dither2, g.is_some()))
    };
    let ((nonce_mask, commit_mask), at) = (tags::tag_masks(mine, sid, j), 256 * 27 + 86 * t);
    let held = Box::new(Held {
        attempt: j,
        xi: [y.xi(), yc.xi()],
        dither: [y.dither.clone(), yc.dither.clone()],
        mask: [m.mask.clone(), mc.mask.clone()],
        rounding: p.rounding[t].clone(),
        xi2: [xi2(&y, &m, None), xi2(&yc, &mc, Some(&p.rounding[t]))],
        eta: pieces::eta(mine, sid, j),
        masked: p.masked[t].clone(),
        eta_tag: tags::field_from(&p.tags, at),
        nonce_tag: tags::decode(&p.tags, at + 32).unwrap(),
        commit_tag: tags::decode(&p.tags, at + 59).unwrap(),
        eta_key: engine::eta_key(mine, sid, j),
        nonce_mask,
        commit_mask,
    });
    (key, batch, held)
}

/// A batch of eight attempts under roles (2, 0, 1), each call under the watch.
fn batch(w: &mut Watch, shares: &[Share], pk: &PublicKey, n: u8) -> [Prepared; 2] {
    let keys = |i: usize| {
        let s = &shares[i];
        Keys { party: i, pair: s.keys(), s1: s.s1(), s2: s.s2(), a: &pk.a, tr: &pk.tr }
    };
    let plan =
        Plan { roles: Roles::new(2, 0, 1).unwrap(), fresh: 8, old: Vec::new(), attempts: (0..8).collect() };
    let rq = engine::request(&pk.tr, &plan, &[n; 32], &[2; 32]);
    let sid = hash::sid(&rq);
    w.show(&sid);
    let tag = |i: usize, first: bool| engine::request_tag(&shares[i].keys()[1 - i], &sid, first);
    let tagged = [&rq[..], &tag(0, true), &tag(1, false)].concat();
    let (one, two) = w.call("dealer", || engine::dealer(&keys(2), &tagged)).unwrap();
    let first = w.call("open_first", || engine::open_first(&keys(0), &rq, Vec::new(), &one, &two));
    let (e1, message) = first.unwrap();
    let second = || engine::open_second(&keys(1), plan, &[n; 32], &[2; 32], Vec::new(), &message);
    let (e2, reply) = w.call("open_second", second).unwrap();
    let (mut signers, mut next, mut to) = ([e1, e2], Some(reply), 0);
    while let Some(message) = next {
        next = w.call("exchange", || signers[to].exchange(&message)).unwrap();
        to = 1 - to;
    }
    [0, 1].map(|e| w.call("prepared", || signers[e].prepared()).unwrap())
}

fn run() {
    let shares = common::imported(&mut Meter::new(3), Seeds::Fixed("wipe-steps")).1.unwrap();
    let pk = PublicKey::expand(Set::MlDsa65, shares[0].pk()).unwrap();
    let (fm, w) = (b"\0\0steps", &mut Watch::default());
    let mu = mldsa::hash::mu_internal(&pk.tr, fm);
    for entry in pk.a.rows[..6].iter().flat_map(|row| &row[..5]) {
        w.show(&entry.iter().flat_map(|v| v.to_ne_bytes()).collect::<Vec<u8>>());
    }
    (0..3).for_each(|j| w.hide(&shares[(j + 1) % 3].keys()[j]));
    w.show(&pk.tr);
    w.show(&mu);
    // One bit each for a close, a reject, a release and a skip.
    let mut seen = 0;
    for n in 1.. {
        let prepared = batch(w, &shares, &pk, n);
        let words = |tags: &[tags::Tag]| {
            tags.as_flattened().iter().flat_map(|v| v.to_ne_bytes()).collect::<Vec<u8>>()
        };
        for (e, t) in (0..2).flat_map(|e| (0..8).map(move |t| (e, t))) {
            let (_, b, h) = holdings(&shares[e], e, &pk, &prepared[e], t);
            let own = [h.nonce_tag, h.commit_tag, h.nonce_mask, h.commit_mask];
            [&words(&own)[..], &words(&b.key_tags), &words(&b.key_masks), &b.mac_key]
                .iter()
                .for_each(|x| w.hide(x));
            [h.eta_tag, h.eta_key.0, h.eta_key.1].iter().for_each(|x| w.hide(&tags::field_bytes(x)));
        }
        assert_eq!(w.over(), Vec::new(), "a batch");
        for t in 0..8 {
            let [(k1, b1, h1), (k2, b2, h2)] = [0, 1].map(|e| holdings(&shares[e], e, &pk, &prepared[e], t));
            let mut w1 = [[0; 256]; mldsa::MAX_K];
            for i in 0..1536 {
                w1[i / 256][i % 256] = (h1.masked[i] as u32 + 32 - h1.eta[i] as u32 - h2.eta[i] as u32) % 16;
            }
            w.show(&mldsa::hash::commitment_hash(Set::MlDsa65, &mu, &w1));
            let (started, m1) = w.call("start", || online::start(&k1, &b1, h1, fm)).unwrap();
            w.call("check_start", || online::check_start(&b2.mac_key, &b2.sid, t as u32, fm, &m1)).unwrap();
            let (answered, m2) = w.call("answer", || online::answer(&k2, &b2, h2, fm, &m1)).unwrap();
            match w.call("open", || online::open(&k1, &b1, started, &m2)).unwrap() {
                Step3::Closed(m3) => {
                    w.call("close", || online::close(&k2, &b2, answered, &m3)).unwrap();
                    seen |= 1;
                }
                Step3::Opened(opened, m3) if seen & 8 == 0 => {
                    let skip = w.call("skip", || online::skip(&k2, &b2, answered, &m3)).unwrap();
                    w.call("skipped", || online::skipped(&k1, &b1, opened, &skip)).unwrap();
                    seen |= 8;
                }
                Step3::Opened(opened, m3) => {
                    let (pass, m4) = w.call("test", || online::test(&k2, &b2, answered, &m3)).unwrap();
                    let signature = w.call("finish", || online::finish(&k1, &b1, opened, &m4)).unwrap();
                    assert_eq!(signature.is_some(), pass);
                    seen |= 2 << pass as u8;
                }
            }
            assert_eq!(w.over(), Vec::new(), "attempt {t} of batch {n}");
        }
        if seen == 15 {
            break;
        }
    }

    // The controls: four masks that come back by value, a call with no wipe, and a part of a key.
    let (key, sid) = (shares[0].keys()[1], [3; 64]);
    black_box(w.call("by value", || [tags::tag_masks(&key, &sid, 0), tags::tag_masks(&key, &sid, 1)]));
    w.call("control", || black_box(&mut [7u8; 2048]).fill(7));
    w.call("a part of a key", || black_box(&mut [0; 8]).copy_from_slice(&key[..8]));
    assert_eq!(w.over().len(), 3);
}

#[test]
fn the_steps_below_party_leave_no_secret_on_the_stack() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}
