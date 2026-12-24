//! The checks and hash inputs that guard a key, a share or a signature in the hand-off and in signing. Each test
//! states what a guard gives (a refusal, or a value that stays hidden) beside a twin that passes, or that reads the
//! value with the right keys.
mod common;
use common::*;
use gyre_helped::circuit::Ready;
use gyre_helped::extension::F11;
use gyre_helped::field::{Q, add, mul, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{
    Handed, Request, SHOWN_LANE, Sender, Share, accept, collect, label_of, pack_digits, pack_mask, rules,
    shown, width,
};
use gyre_helped::key::{
    E_VALUES, HelperKey, HolderKey, M_VALUES, N1, N2, OUTPUTS, Public, V_LEN, inner, poly_of, vector,
};
use gyre_helped::prepare::Preparer;
use gyre_helped::public_test::{offset, w1_of};
use gyre_helped::sign::{
    AT_E, AT_M, AT_TAGS, AT_X, AT_XI, Signer, challenge, digits_of, draw, first_link, formatted, next_link,
    request_one, request_three, request_two, unlocking, weight_of,
};
use gyre_helped::wire::{Abort, Reader};
use mldsa::ring::{Poly, intt, multiply};

/// A value in the middle of [0, q): claims made of it pass the public test for any key and challenge.
const MIDDLE: u32 = 4190208;

/// The places at which two lists agree, over the shorter one. Unrelated lists agree at about one place in q. The tapes
/// are fixed, so a test of hiding asks for no place: a chance place moves with the tape's label, and a bare value stays.
fn agree(a: &[u32], b: &[u32]) -> usize {
    a.iter().zip(b).filter(|(x, y)| x == y).count()
}

/// The places at which a list is zero.
fn zeros(a: &[u32]) -> usize {
    a.iter().filter(|x| **x == 0).count()
}

fn plus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(x, y)| add(*x, *y)).collect()
}

fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(x, y)| sub(*x, *y)).collect()
}

/// The list of n values that begins a message.
fn read(message: &[u8], n: usize) -> Vec<u32> {
    Reader::new(message).values(n).unwrap()
}

/// The same bytes with one bit changed at the given place.
fn near<const N: usize>(bytes: &[u8; N], at: usize) -> [u8; N] {
    let mut out = *bytes;
    out[at] ^= 1;
    out
}

/// The first, a middle and the last place of a key of 32 bytes, and of a digest of 64.
const KEY_PLACES: [usize; 3] = [0, 15, 31];
const DIGEST_PLACES: [usize; 3] = [0, 31, 63];

/// For each byte of a digest, the first number from 1 on whose digest has the same byte there as the digest of 0.
fn alike_in_one_byte(digest: impl Fn(u64) -> [u8; 64]) -> Vec<u64> {
    let (first, mut found) = (digest(0), vec![0u64; 64]);
    let mut n = 0;
    while found.contains(&0) {
        n += 1;
        let other = digest(n);
        for at in 0..64 {
            if found[at] == 0 && other[at] == first[at] {
                found[at] = n;
            }
        }
    }
    found
}

/// A sender of the given outputs, under the key's own kid and shape.
fn sender_of(public: &Public, key: HelperKey, batch: &Batch, groups: Vec<Ready>) -> Option<Sender> {
    Sender::from_parts(public, key, public.kid(), batch.rid, shape_of(public), groups)
}

/// A copy of a helper's outputs.
fn copy(r: &Ready) -> Ready {
    let (xi, x, e, m) = (r.xi.clone(), r.x.clone(), r.e.clone(), r.m.clone());
    Ready { xi, x, e, m, d: r.d.clone(), void: r.void.clone(), kid: r.kid }
}

/// Outputs of zeros under the same public part, which anyone can write down.
fn blank(r: &Ready) -> Ready {
    let (xi, x, e, m) = (vec![0; N1], vec![0; N2], vec![0; N2], vec![0; N1]);
    Ready { xi, x, e, m, d: r.d.clone(), void: r.void.clone(), kid: r.kid }
}

/// Setting B: 2 of 3 holders, and 7 helpers of which h = 1 may be corrupt, so that a hand-off needs 5 senders.
fn apart(k: usize) -> Shape {
    Shape { t: 2, n: 3, m: 7, h: 1, k, same: false }
}

/// The same key under another kid or another shape.
fn public_with(dealt: &Dealt, kid: &[u8; 64], shape: [usize; 6]) -> Public {
    Public::new(dealt.public.rho(), dealt.public.t(), kid, shape).unwrap()
}

/// A holder's key built again under other public data, with its lists cut to that shape.
fn under(public: &Public, key: &HolderKey) -> HolderKey {
    let (n, m) = (public.holders(), public.helpers());
    let (s1, sigma, k) = (key.s1().to_vec(), key.sigma()[..n].to_vec(), key.k().to_vec());
    let (holders, helpers) = (key.holders()[..n].to_vec(), key.helpers()[..m].to_vec());
    HolderKey::from_parts(public, key.me(), s1, sigma, k, holders, helpers).unwrap()
}

/// Public data under the true kid with another rho, another t, or one other count in the shape [5, 3, 5, 2, 1, 1].
fn false_under_the_kid(public: &Public) -> Vec<Public> {
    let made = |rho: &[u8; 32], t: &[u32], shape| Public::new(rho, t, &public.kid(), shape).unwrap();
    let mut all = Vec::new();
    for at in KEY_PLACES {
        let mut rho = *public.rho();
        rho[at] ^= 1;
        all.push(made(&rho, public.t(), public.shape()));
    }
    for at in [0, 700, N2 - 1] {
        let mut t = public.t().to_vec();
        t[at] = (t[at] + 1) % Q;
        all.push(made(public.rho(), &t, public.shape()));
    }
    let shapes = [[6, 3, 5, 2, 1, 1], [5, 2, 5, 2, 1, 1], [5, 3, 6, 2, 1, 1], [5, 3, 5, 1, 1, 1]];
    all.extend(shapes.map(|shape| made(public.rho(), public.t(), shape)));
    all
}

/// A sender for each helper of a batch. The batch keeps its outputs, so that a test can read them.
fn true_senders(dealt: &Dealt, batch: &Batch) -> Vec<Sender> {
    let one = |a: usize| {
        let groups = batch.groups[a].iter().map(copy).collect();
        sender_of(&dealt.public, dealt.helper(a), batch, groups).unwrap()
    };
    (0..dealt.shape.m).map(one).collect()
}

/// A sender in helper a's place that holds outputs of zeros and the given pair keys with the holders. Its message is
/// minus the masks that these keys give, with the MACs that they give.
fn shadow(public: &Public, batch: &Batch, a: usize, keys: Vec<[u8; 32]>) -> Sender {
    let k = vec![vec![F11::ZERO; V_LEN]; public.holders()];
    let key = HelperKey::from_parts(public, a, k, keys, vec![[0; 32]; public.helpers()]).unwrap();
    sender_of(public, key, batch, batch.groups[a].iter().map(blank).collect()).unwrap()
}

/// The messages of all senders that a request names.
fn replies(public: &Public, senders: &mut [Sender], req: &Request) -> Vec<Vec<u8>> {
    let bytes = req.encode();
    req.senders.iter().map(|&a| senders[a as usize].hand_off(public, &bytes).unwrap()).collect()
}

/// The MAC for the signer at place q of t in a sender's message.
fn mac_in(reply: &[u8], t: usize, q: usize) -> [u8; 32] {
    let at = reply.len() - 32 * (t - q);
    reply[at..at + 32].try_into().unwrap()
}

fn xor(macs: &[[u8; 32]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for m in macs {
        for b in 0..32 {
            out[b] ^= m[b];
        }
    }
    out
}

/// A signer's message of a hand-off, as a coordinator may write it.
fn take(req: &Request, rid: &[u8; 64], shown: &[u8], mac: &[u8; 32]) -> Vec<u8> {
    [&req.encode()[..], rid, shown, mac].concat()
}

/// What holder j makes of a take when the given nonce is live: its shares, in the order of groups and lanes.
fn shares(dealt: &Dealt, j: u32, nonce: &[u8; 64], take: &[u8]) -> Result<Vec<Share>, Abort> {
    accept(&dealt.public, &dealt.holder(j as usize), &mut vec![*nonce], take)
}

/// The same, as the number of shares.
fn taken(dealt: &Dealt, j: u32, nonce: &[u8; 64], take: &[u8]) -> Result<usize, Abort> {
    shares(dealt, j, nonce, take).map(|s| s.len())
}

/// An honest hand-off of the named groups, taken by each signer, with each signer's shares.
fn hand(
    dealt: &Dealt,
    batch: &Batch,
    senders: &mut [Sender],
    signers: &mut [Signer],
    req: &Request,
) -> (Handed, Vec<Vec<Share>>) {
    let (handed, _) = hand_off(dealt, batch, senders, signers, req).unwrap();
    let each = |q: usize| shares(dealt, req.signers[q], &req.nonces[q], &handed.takes[q]).unwrap();
    let held = (0..req.signers.len()).map(each).collect();
    (handed, held)
}

// A signer tests the rules on its own copy of a request. The MACs of no sender, or of senders named twice, XOR to
// zero, so without that test the coordinator alone could make it hold shares that hide nothing in round 2. A sender
// past m has no key. Nor may the h corrupt helpers send alone, though their MACs hold.
#[test]
fn a_signer_refuses_a_take_without_enough_senders() {
    let dealt = deal(Shape::a(3, 5, 1), "no sender");
    let public = &dealt.public;
    let batch = prepare(&dealt, "no sender", 1);
    let mut signers = dealt.signers();
    let s = [2u32, 3, 4];
    let lists: [&[u32]; 4] = [&[], &[0, 0, 1, 1, 2, 2], &[0, 1, 2, 3, 5], &[0, 1, 2, 0, 1, 2]];
    for (n, h) in lists.into_iter().enumerate() {
        let req = request(&dealt, &mut signers, &[0], &s, h, "no sender", n as u64);
        let forged = take(&req, &[0; 64], &[0; SHOWN_LANE], &[0; 32]);
        for &j in &s {
            assert_eq!(
                signers[j as usize].take(public, &forged),
                Err(Abort::Rule),
                "senders {h:?}, signer {j}"
            );
        }
    }
    // Helpers 0 and 1 send under a shape of their own in which two senders suffice.
    let lax = public_with(&dealt, &public.kid(), [5, 3, 3, 0, 1, 1]);
    let req = request(&dealt, &mut signers, &[0], &s, &[0, 1], "no sender", 4);
    let mut two: Vec<Sender> =
        (0..2).map(|a| shadow(&lax, &batch, a, dealt.helper(a).holders().to_vec())).collect();
    let sent = replies(&lax, &mut two, &req);
    for (q, &j) in s.iter().enumerate() {
        let mac = xor(&[mac_in(&sent[0], 3, q), mac_in(&sent[1], 3, q)]);
        let forged = take(&req, &batch.rid, &batch.shown[0], &mac);
        assert_eq!(signers[j as usize].take(public, &forged), Err(Abort::Rule), "two senders, signer {j}");
        // Their MACs hold: a key made under their shape takes the same bytes.
        let key = under(&lax, &dealt.holder(j as usize));
        let under_lax = accept(&lax, &key, &mut vec![req.nonces[q]], &forged);
        assert_eq!(under_lax.map(|v| v.len()), Ok(1));
        assert_eq!(signers[j as usize].held(), 0);
    }
    // The twin: all five helpers send, and each signer takes the attempt.
    let req = request(&dealt, &mut signers, &[0], &s, &[0, 1, 2, 3, 4], "no sender", 5);
    hand(&dealt, &batch, &mut true_senders(&dealt, &batch), &mut signers, &req);
    assert!(s.iter().all(|&j| signers[j as usize].held() == 1));
}

// Each rule of a request holds at a sender, at the coordinator and at a signer. A signer named twice would let T - 1
// corrupt holders hold all masks of a group.
#[test]
fn each_party_refuses_each_broken_rule() {
    let dealt = deal(Shape::a(3, 5, 1), "each rule");
    let public = &dealt.public;
    let batch = prepare(&dealt, "each rule", 2);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let all = [0u32, 1, 2, 3, 4];
    let good = request(&dealt, &mut signers, &[0], &[0, 1, 2], &all, "each rule", 0);
    type Break = fn(&mut Request);
    let broken: [(&str, Break); 13] = [
        ("no group", |r| r.groups.clear()),
        ("a group twice", |r| r.groups.push(0)),
        ("a group twice, apart", |r| r.groups.extend([1, 0])),
        ("a signer twice", |r| r.signers[2] = 1),
        ("a signer twice, apart", |r| r.signers[2] = 0),
        ("a signer past N", |r| r.signers[2] = 5),
        ("T - 1 signers", |r| {
            r.signers.pop();
            r.nonces.pop();
        }),
        ("T + 1 signers", |r| {
            r.signers.push(3);
            r.nonces.push([3; 64]);
        }),
        ("a higher level", |r| r.level = 2),
        ("a sender twice", |r| r.senders[4] = 3),
        ("a sender twice, apart", |r| r.senders[4] = 1),
        ("a sender past m", |r| r.senders[4] = 5),
        ("four senders", |r| r.senders.truncate(4)),
    ];
    for (what, change) in broken {
        let mut req = good.clone();
        change(&mut req);
        let (bytes, shown) = (req.encode(), shown_of(&batch, &req.groups));
        assert_eq!(senders[0].hand_off(public, &bytes), Err(Abort::Rule), "{what}, at a sender");
        assert!(!senders[0].is_spent(0), "{what}: the group stays");
        let collected = collect(public, &batch.rid, &shown, &bytes, &[]);
        assert_eq!(collected.err(), Some(Abort::Rule), "{what}, at the coordinator");
        let forged = take(&req, &batch.rid, &shown, &[0; 32]);
        assert_eq!(signers[0].take(public, &forged), Err(Abort::Rule), "{what}, at a signer");
    }
    // No message can hold another number of nonces than of signers, but a request built in memory can.
    let mut short = good.clone();
    short.nonces.pop();
    assert_eq!(rules(public, &short), Err(Abort::Rule));
    // The twin: the request as it was passes at all three.
    assert_eq!(rules(public, &good), Ok(()));
    hand(&dealt, &batch, &mut senders, &mut signers, &good);
    assert!(senders[0].is_spent(0) && signers[0].held() == 1);
}

// With 7 helpers and h = 1, four senders meet |H'| > d + h + k' - 1 but not 2|H'| > m + h. Two lists of four may have
// only the corrupt helper in common, and then one group could be handed off twice. A signer refuses four; five pass.
#[test]
fn a_signer_refuses_four_senders_of_seven() {
    let dealt = deal(apart(1), "majority");
    let batch = prepare(&dealt, "majority", 1);
    let mut signers = dealt.signers();
    // The four send under a shape with 6 helpers, in which they suffice, so that their MACs hold.
    let lax = public_with(&dealt, &dealt.public.kid(), [3, 2, 6, 1, 1, 1]);
    let req = request(&dealt, &mut signers, &[0], &[0, 1], &[0, 1, 2, 3], "majority", 0);
    let mut four: Vec<Sender> =
        (0..4).map(|a| shadow(&lax, &batch, a, dealt.helper(a).holders().to_vec())).collect();
    let sent = replies(&lax, &mut four, &req);
    let mac = xor(&sent.iter().map(|r| mac_in(r, 2, 0)).collect::<Vec<_>>());
    let forged = take(&req, &batch.rid, &batch.shown[0], &mac);
    assert_eq!(signers[0].take(&dealt.public, &forged), Err(Abort::Rule));
    let key = under(&lax, &dealt.holder(0));
    assert_eq!(accept(&lax, &key, &mut vec![req.nonces[0]], &forged).map(|v| v.len()), Ok(1));
    let five = request(&dealt, &mut signers, &[0], &[0, 1], &[0, 1, 2, 3, 4], "majority", 1);
    hand(&dealt, &batch, &mut true_senders(&dealt, &batch), &mut signers, &five);
    assert_eq!(signers[0].held(), 1);
}

// The count of senders grows with the lanes k, through d = h + k - 1, and with the level k'. With 5 helpers, h = 1 and
// k = k' = 2, four senders meet 2|H'| > m + h but not |H'| > d + h + k' - 1. A level below the helpers' is refused too.
#[test]
fn the_count_of_senders_grows_with_the_lanes_and_the_level() {
    let dealt = deal(Shape { t: 2, n: 3, m: 5, h: 1, k: 2, same: false }, "degree");
    let public = &dealt.public;
    let batch = prepare(&dealt, "degree", 1);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let good = request(&dealt, &mut signers, &[0], &[0, 1], &[0, 1, 2, 3, 4], "degree", 0);
    let (mut four, mut lower) = (good.clone(), good.clone());
    four.senders.pop();
    lower.level = 1;
    for (req, what) in [(four, "four senders"), (lower, "a lower level")] {
        assert_eq!(senders[0].hand_off(public, &req.encode()), Err(Abort::Rule), "{what}, at a sender");
        let collected = collect(public, &batch.rid, &batch.shown[0], &req.encode(), &[]);
        assert_eq!(collected.err(), Some(Abort::Rule), "{what}, at the coordinator");
        let forged = take(&req, &batch.rid, &batch.shown[0], &[0; 32]);
        assert_eq!(signers[0].take(public, &forged), Err(Abort::Rule), "{what}, at a signer");
    }
    hand(&dealt, &batch, &mut senders, &mut signers, &good);
    assert_eq!(signers[0].held(), 2);
    // With 7 helpers, k = 2 and k' = 3, the rule asks for six senders, where 2|H'| > m + h asks for five.
    let higher = public_with(&dealt, &public.kid(), [3, 2, 7, 1, 2, 3]);
    let with = |n: u32| rules(&higher, &Request { level: 3, senders: (0..n).collect(), ..good.clone() });
    assert_eq!((with(5), with(6)), (Err(Abort::Rule), Ok(())));
}

// A sender hands each group off once, wherever a request names it in its list. A refused request spends nothing.
#[test]
fn a_group_in_a_list_is_handed_off_once() {
    let dealt = deal(apart(1), "spent");
    let batch = prepare(&dealt, "spent", 5);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let mut ask =
        |groups: &[u32], n: u64| request(&dealt, &mut signers, groups, &[0, 1], &[0, 1, 2, 3, 4], "spent", n);
    let (first, fresh) = (ask(&[4, 1, 2], 0), ask(&[0, 3], 1));
    let lists: [&[u32]; 6] = [&[1], &[2], &[4], &[1, 0], &[0, 1], &[0, 1, 3]];
    let again: Vec<Request> = lists.iter().enumerate().map(|(n, g)| ask(g, 2 + n as u64)).collect();
    replies(&dealt.public, &mut senders, &first);
    for req in &again {
        let sent = senders[0].hand_off(&dealt.public, &req.encode());
        assert_eq!(sent, Err(Abort::Rule), "groups {:?}", req.groups);
    }
    // The twin: the two groups that the refused lists named beside spent ones are still fresh.
    hand(&dealt, &batch, &mut senders, &mut signers, &fresh);
    assert_eq!(signers[0].held(), 2);
}

// A sender takes outputs only at their lengths and with values below q, in each group, and only from a batch that ran
// on the key's own counts of helpers, corrupt helpers and lanes.
#[test]
fn a_sender_refuses_outputs_out_of_range() {
    let dealt = deal(apart(2), "ranges");
    let batch = prepare(&dealt, "ranges", 3);
    // The change falls on each group of three in turn, and the count is of the senders made.
    let made = |change: &dyn Fn(&mut Ready)| {
        let one = |g: &usize| {
            let mut groups: Vec<Ready> = batch.groups[0].iter().map(copy).collect();
            change(&mut groups[*g]);
            sender_of(&dealt.public, dealt.helper(0), &batch, groups).is_some()
        };
        (0..3).filter(one).count()
    };
    type Part = fn(&mut Ready) -> &mut Vec<u32>;
    let parts: [(&str, Part); 6] = [
        ("xi", |r| &mut r.xi),
        ("x", |r| &mut r.x),
        ("E", |r| &mut r.e),
        ("m", |r| &mut r.m),
        ("D of lane 0", |r| &mut r.d[0]),
        ("D of lane 1", |r| &mut r.d[1]),
    ];
    for (what, part) in parts {
        assert_eq!(made(&|r| part(r)[0] = Q), 0, "{what} at q in its first place");
        assert_eq!(made(&|r| *part(r).last_mut().unwrap() = Q), 0, "{what} at q in its last place");
        assert_eq!(made(&|r| *part(r).last_mut().unwrap() = Q - 1), 3, "{what} at q - 1");
        assert_eq!(made(&|r| part(r).push(0)), 0, "{what} with a value too many");
        assert_eq!(made(&|r| part(r).truncate(1)), 0, "{what} cut short");
    }
    assert_eq!(made(&|r| r.void.push(false)), 0, "a flag too many");
    assert_eq!(made(&|r| r.void.truncate(1)), 0, "a flag too few");
    assert_eq!(made(&|r| r.d.truncate(1)), 0, "D of one lane alone");
    assert_eq!(made(&|r| r.d.push(vec![0; N2])), 0, "D of three lanes");
    assert_eq!(made(&|_| {}), 3);
    let under = |shape: [usize; 3]| {
        let groups = batch.groups[0].iter().map(copy).collect();
        Sender::from_parts(&dealt.public, dealt.helper(0), dealt.public.kid(), batch.rid, shape, groups)
            .is_some()
    };
    for shape in [[6, 1, 2], [8, 1, 2], [7, 0, 2], [7, 2, 2], [7, 1, 1], [7, 1, 3]] {
        assert!(!under(shape), "a batch on {shape:?}");
    }
    assert!(under([7, 1, 2]));
}

// Outputs whose flags and lists of D do not fit one another have no public part.
#[test]
fn outputs_that_do_not_fit_show_nothing() {
    let dealt = deal(apart(2), "shown");
    let batch = prepare(&dealt, "shown", 1);
    let bytes = |change: &dyn Fn(&mut Ready)| {
        let mut ready = copy(&batch.groups[0][0]);
        change(&mut ready);
        shown(&ready).len()
    };
    assert_eq!(bytes(&|r| r.void.truncate(1)), 0, "a flag too few");
    assert_eq!((bytes(&|r| r.d[0].push(0)), bytes(&|r| r.d[1].push(0))), (0, 0), "a value too many");
    assert_eq!(bytes(&|r| r.void.push(false)), 0, "a flag too many");
    assert_eq!((bytes(&|r| r.d[0].clear()), bytes(&|r| r.d[1].clear())), (0, 0), "an empty list");
    assert_eq!(bytes(&|_| {}), 2 * SHOWN_LANE);
}

// The label binds the key: with the same pair keys, a hand-off under one kid is refused under another, and a sender
// takes outputs made under its own key alone and sends under its batch's kid alone.
#[test]
fn a_hand_off_under_one_key_is_refused_under_another() {
    let dealt = deal(Shape::a(3, 5, 1), "kid");
    let (batch, kid) = (prepare(&dealt, "kid", 3), dealt.public.kid());
    // A sender of a batch named by one kid, whose group g was made under another.
    let made = |named: [u8; 64], g: usize, under: [u8; 64]| {
        let mut groups: Vec<Ready> = batch.groups[0].iter().map(copy).collect();
        groups[g].kid = under;
        Sender::from_parts(&dealt.public, dealt.helper(0), named, batch.rid, [5, 2, 1], groups).is_some()
    };
    let mut senders = true_senders(&dealt, &batch);
    let req = request(&dealt, &mut dealt.signers(), &[0], &[0, 1, 2], &[0, 1, 2, 3, 4], "kid", 0);
    let others = DIGEST_PLACES.map(|at| public_with(&dealt, &near(&kid, at), [5, 3, 5, 2, 1, 1]));
    for other in &others {
        assert!(!made(other.kid(), 0, kid), "a batch under another kid");
        assert!((0..3).all(|g| !made(kid, g, other.kid())), "a group under another kid");
        assert_eq!(senders[0].hand_off(other, &req.encode()), Err(Abort::Rule));
    }
    assert!(made(kid, 0, kid) && !senders[0].is_spent(0));
    let sent = replies(&dealt.public, &mut senders, &req);
    let handed = collect(&dealt.public, &batch.rid, &batch.shown[0], &req.encode(), &sent).unwrap();
    // The same shares and pair keys, made into a key under the given public data.
    let under = |public: &Public| {
        let key = holder_under(&dealt, 0, public);
        accept(public, &key, &mut vec![req.nonces[0]], &handed.takes[0]).map(|s| s.len())
    };
    for other in &others {
        assert_eq!(under(other), Err(Abort::Echo));
    }
    assert_eq!(under(&dealt.public), Ok(1), "the twin, under the batch's kid");
}

/// Holder j's shares and pair keys, as a key under other public data of the same shape.
fn holder_under(dealt: &Dealt, j: usize, public: &Public) -> HolderKey {
    let key = dealt.holder(j);
    let (s1, sigma, k) = (key.s1().to_vec(), key.sigma().to_vec(), key.k().to_vec());
    HolderKey::from_parts(public, j, s1, sigma, k, key.holders().to_vec(), key.helpers().to_vec()).unwrap()
}

// A key serves the public data under which it was made. A signer refuses another kid, rho, t or shape in its take
// and in each round and keeps its state, so that the call under its own public data passes after each refusal. A
// sender refuses a helper's key that serves other data, and hands off under its own alone.
#[test]
fn a_key_refuses_public_data_other_than_its_own() {
    let dealt = deal(Shape::a(3, 5, 1), "pinned");
    let (batch, public) = (prepare(&dealt, "pinned", 1), &dealt.public);
    let mut others = false_under_the_kid(public);
    others.extend(DIGEST_PLACES.map(|at| public_with(&dealt, &near(&public.kid(), at), [5, 3, 5, 2, 1, 1])));
    // Public data with more helpers, on which a take would read past the signer's pair keys.
    let wide = public_with(&dealt, &near(&public.kid(), 5), [5, 3, 7, 2, 1, 1]);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let req = request(&dealt, &mut signers, &[0], &[0, 1, 2], &[0, 1, 2, 3, 4], "pinned", 0);
    for other in &others {
        assert_eq!(senders[0].hand_off(other, &req.encode()), Err(Abort::Rule));
    }
    let sent = replies(public, &mut senders, &req);
    let handed = collect(public, &batch.rid, &batch.shown[0], &req.encode(), &sent).unwrap();
    let mut far = req.clone();
    far.senders = vec![2, 3, 4, 5, 6];
    let far = take(&far, &batch.rid, &batch.shown[0], &[0; 32]);
    assert_eq!(signers[0].take(&wide, &far), Err(Abort::Rule));
    let m = formatted(b"", b"pinned").unwrap();
    let requests = [
        handed.takes[0].clone(),
        request_one(&handed.label, 0, 0, &m),
        request_two(&handed.label, 0, 0, &[0; E_VALUES]),
        request_three(&handed.label, 0, 0, &[MIDDLE; N1], &[MIDDLE; N2]),
    ];
    for (step, bytes) in requests.iter().enumerate() {
        let call = |signer: &mut Signer, public: &Public| match step {
            0 => signer.take(public, bytes).err(),
            1 => signer.round1_among(public, &[0, 1, 2], &m, bytes).err(),
            2 => signer.round2(public, bytes).err(),
            _ => signer.round3(public, bytes).err(),
        };
        for other in &others {
            assert_eq!(call(&mut signers[0], other), Some(Abort::Rule), "step {step}");
        }
        assert_eq!(call(&mut signers[0], public), None, "the twin at step {step}");
    }
    let groups = || batch.groups[0].iter().map(copy).collect();
    let helper = dealt.helper(0);
    for other in &others {
        let (mut k, mut holders, mut peers) =
            (helper.k().to_vec(), helper.holders().to_vec(), helper.peers().to_vec());
        k.resize(other.holders(), k[0].clone());
        holders.resize(other.holders(), [1; 32]);
        peers.resize(other.helpers(), [1; 32]);
        let key = HelperKey::from_parts(other, 0, k, holders, peers).unwrap();
        assert!(sender_of(public, key.copy(), &batch, groups()).is_none());
        assert!(Preparer::for_key(other, helper.copy(), [1; 32], &[2; 32], 1).is_none());
        assert!(helper.store(other, &[3; 32]).is_none() && dealt.holder(0).store(other, &[3; 32]).is_none());
    }
    assert!(Preparer::for_key(public, helper.copy(), [1; 32], &[2; 32], 1).is_some(), "the twin");
    // The bound and the lanes moved together, which keeps the degree.
    let six = deal(Shape { t: 2, n: 3, m: 6, h: 2, k: 1, same: false }, "pinned");
    let [own, moved] =
        [[3, 2, 6, 2, 1, 2], [3, 2, 6, 1, 2, 2]].map(|shape| public_with(&six, &[9; 64], shape));
    let key = under(&own, &six.holder(0));
    assert!(key.serves(&own) && !key.serves(&moved) && own.degree() == moved.degree());
    // The lanes and the level, at a shape that lets each move alone.
    let wider = deal(apart(1), "pinned");
    for shape in [[3, 2, 7, 1, 1, 2], [3, 2, 7, 1, 2, 2]] {
        let (low, high) =
            (public_with(&wider, &[9; 64], [3, 2, 7, 1, 1, shape[4]]), public_with(&wider, &[9; 64], shape));
        let key = under(&low, &wider.holder(0));
        assert!(key.serves(&low) && !key.serves(&high), "{shape:?}");
    }
    assert!(sender_of(public, helper.copy(), &batch, groups()).is_some(), "the twin");
}

// A signer drops an attempt at each stage, and a nonce, on its caller's word. What it dropped answers no more, and
// what it kept goes on. A name that it does not hold drops nothing.
#[test]
fn a_signer_drops_an_attempt_or_a_nonce() {
    let dealt = deal(Shape::a(3, 5, 1), "close");
    let (batch, public) = (prepare(&dealt, "close", 6), &dealt.public);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let mut hand = |groups: &[u32], n: u64, signers: &mut [Signer]| {
        let req = request(&dealt, signers, groups, &[0, 1, 2], &[0, 1, 2, 3, 4], "close", n);
        let sent = replies(public, &mut senders, &req);
        collect(public, &batch.rid, &shown_of(&batch, groups), &req.encode(), &sent).unwrap()
    };
    let handed = hand(&[0, 1, 2, 3], 0, &mut signers);
    let (label, m) = (handed.label, formatted(b"", b"close").unwrap());
    let signer = &mut signers[0];
    assert_eq!(signer.take(public, &handed.takes[0]), Ok(4));
    let answer = |signer: &mut Signer, g: u32, round: u32| match round {
        0 => signer.round1_among(public, &[0, 1, 2], &m, &request_one(&label, g, 0, &m)).err(),
        1 => signer.round2(public, &request_two(&label, g, 0, &[0; E_VALUES])).err(),
        _ => signer.round3(public, &request_three(&label, g, 0, &[MIDDLE; N1], &[MIDDLE; N2])).err(),
    };
    assert!(
        !signer.close(&near(&label, 0), 0, 0) && !signer.close(&label, 4, 0) && !signer.close(&label, 0, 1)
    );
    assert_eq!(signer.held(), 4);
    // Group g answers g rounds and is then dropped. Group 3, the twin, answers all three.
    for g in 0..3 {
        for round in 0..g {
            assert_eq!(answer(signer, g, round), None);
        }
        assert!(signer.close(&label, g, 0) && !signer.close(&label, g, 0));
        assert_eq!((answer(signer, g, g), signer.held()), (Some(Abort::Step), 3 - g as usize));
    }
    assert_eq!(signer.take(public, &handed.takes[0]), Err(Abort::Nonce), "a dropped attempt comes back");
    assert!((0..3).all(|round| answer(signer, 3, round).is_none()) && signer.held() == 0);
    // Two live nonces, of which the first is dropped.
    let (first, second) = (hand(&[4], 1, &mut signers), hand(&[5], 2, &mut signers));
    let signer = &mut signers[0];
    let nonce = first.request.nonces[0];
    assert!(!signer.forget_nonce(&near(&nonce, 63)));
    assert!(signer.forget_nonce(&nonce) && !signer.forget_nonce(&nonce));
    assert_eq!(signer.take(public, &first.takes[0]), Err(Abort::Nonce));
    assert_eq!(signer.take(public, &second.takes[0]), Ok(1), "the twin");
}

// A caller that kept no request drops what a coordinator left open, at each stage, by the names that the signer lists.
#[test]
fn a_signer_lists_what_it_holds() {
    let dealt = deal(Shape { t: 2, n: 3, m: 5, h: 1, k: 2, same: false }, "names");
    let (batch, public) = (prepare(&dealt, "names", 3), &dealt.public);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let mut labels = Vec::new();
    for (n, groups) in [&[2u32][..], &[0, 1]].into_iter().enumerate() {
        let req = request(&dealt, &mut signers, groups, &[0, 1], &[0, 1, 2, 3, 4], "names", n as u64);
        let sent = replies(public, &mut senders, &req);
        let handed = collect(public, &batch.rid, &shown_of(&batch, groups), &req.encode(), &sent).unwrap();
        assert_eq!(signers[0].take(public, &handed.takes[0]), Ok(2 * groups.len()));
        labels.push(handed.label);
    }
    let (signer, m) = (&mut signers[0], formatted(b"", b"names").unwrap());
    assert!(signer.round1_among(public, &[0, 1], &m, &request_one(&labels[1], 0, 1, &m)).is_ok());
    assert!(signer.round1_among(public, &[0, 1], &m, &request_one(&labels[1], 1, 0, &m)).is_ok());
    assert!(signer.round2(public, &request_two(&labels[1], 1, 0, &[0; E_VALUES])).is_ok());
    let mut names = signer.names();
    names.sort_by_key(|&(_, group, lane)| (group, lane));
    let expected = [(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (0, 2, 0), (0, 2, 1)];
    assert_eq!(names, expected.map(|(at, group, lane)| (labels[at], group, lane)));
    for (n, (label, group, lane)) in names.iter().enumerate() {
        assert!(signer.close(label, *group, *lane));
        assert_eq!((signer.held(), signer.names().len()), (5 - n, 5 - n));
    }
}

// A drop goes by name and not by place: of three attempts, and of three nonces, the one named goes at each place, and
// the other two go on.
#[test]
fn a_drop_goes_by_name() {
    let dealt = deal(Shape::a(3, 5, 1), "by name");
    let (public, m) = (&dealt.public, formatted(b"", b"by name").unwrap());
    for named in 0..3 {
        let batch = prepare(&dealt, "by name", 6);
        let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
        let mut hand = |groups: &[u32], n: u64, signers: &mut [Signer]| {
            let req = request(&dealt, signers, groups, &[0, 1, 2], &[0, 1, 2, 3, 4], "by name", n);
            let sent = replies(public, &mut senders, &req);
            collect(public, &batch.rid, &shown_of(&batch, groups), &req.encode(), &sent).unwrap()
        };
        let first = hand(&[0, 1, 2], 0, &mut signers);
        let later = [3, 4, 5].map(|g| hand(&[g], g as u64, &mut signers));
        let signer = &mut signers[0];
        assert_eq!(signer.take(public, &first.takes[0]), Ok(3));
        assert!(signer.close(&first.label, named, 0));
        assert!(signer.forget_nonce(&later[named as usize].request.nonces[0]));
        for g in 0..3 {
            let answer =
                signer.round1_among(public, &[0, 1, 2], &m, &request_one(&first.label, g, 0, &m)).err();
            assert_eq!(answer, (g == named).then_some(Abort::Step), "attempt {g}");
            let take = signer.take(public, &later[g as usize].takes[0]);
            assert_eq!(take, if g == named { Err(Abort::Nonce) } else { Ok(1) }, "nonce {g}");
        }
    }
}

// The label binds all that the senders saw: a signer refuses a void lane shown as live (its values failed a test of
// the circuit), a live lane shown as void, another D, batch, group, co-signer, nonce or order of senders. Its own nonce
// is bound too, so that an old take cannot come again under a new live nonce.
#[test]
fn a_signer_refuses_a_take_that_differs_from_what_the_senders_saw() {
    let dealt = deal(apart(2), "label");
    let mut batch = prepare(&dealt, "label", 2);
    for a in 0..7 {
        batch.groups[a][0].void[1] = true;
    }
    let seen = [shown(&batch.groups[0][0]), shown(&batch.groups[0][1])].concat();
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let req = request(&dealt, &mut signers, &[0, 1], &[0, 1], &[0, 1, 2, 3, 4], "label", 0);
    let sent = replies(&dealt.public, &mut senders, &req);
    let mac = xor(&sent.iter().map(|r| mac_in(r, 2, 0)).collect::<Vec<_>>());
    // The nonce that the take names for signer 0 is live, so that only the MAC can refuse.
    let told = |req: &Request, rid: &[u8; 64], shown: &[u8]| {
        taken(&dealt, 0, &req.nonces[0], &take(req, rid, shown, &mac))
    };
    // In each of the four lanes: the flag, both bytes of the first and of the last value of D, and a value between.
    for lane in 0..4 {
        for at in [0, 1, 2, SHOWN_LANE / 2, SHOWN_LANE - 2, SHOWN_LANE - 1] {
            let mut lie = seen.clone();
            lie[lane * SHOWN_LANE + at] ^= 1;
            assert_eq!(told(&req, &batch.rid, &lie), Err(Abort::Echo), "lane {lane}, byte {at}");
        }
        // A flag above 1, or a value of D above 1,023, is refused for its form, by the coordinator too.
        for (at, byte) in [(0, 2), (2, 4)] {
            let mut lie = seen.clone();
            lie[lane * SHOWN_LANE + at] = byte;
            let collected = collect(&dealt.public, &batch.rid, &lie, &req.encode(), &sent);
            assert_eq!(collected.err(), Some(Abort::Malformed), "lane {lane}, byte {at}");
        }
    }
    for at in DIGEST_PLACES {
        assert_eq!(told(&req, &near(&batch.rid, at), &seen), Err(Abort::Echo), "another batch");
        for q in 0..2 {
            let mut lie = req.clone();
            lie.nonces[q] = near(&req.nonces[q], at);
            assert_eq!(told(&lie, &batch.rid, &seen), Err(Abort::Echo), "another nonce of signer {q}");
        }
    }
    type Change = fn(&mut Request);
    let changes: [(&str, Change); 5] = [
        ("first group", |r| r.groups[0] = 2),
        ("last group", |r| r.groups[1] = 2),
        ("order of groups", |r| r.groups.swap(0, 1)),
        ("co-signer", |r| r.signers[1] = 2),
        ("order of senders", |r| r.senders.swap(0, 4)),
    ];
    for (what, change) in changes {
        let mut lie = req.clone();
        change(&mut lie);
        assert_eq!(told(&lie, &batch.rid, &seen), Err(Abort::Echo), "another {what}");
    }
    assert_eq!(told(&req, &batch.rid, &seen), Ok(3), "the twin holds the three live lanes");
}

// The label binds each place in the list of senders. Helper 5 takes the place of another sender in a second list. A
// signer refuses that list if helper 5 alone saw it and the other four saw the first, and takes it if all five saw it.
#[test]
fn a_signer_refuses_a_list_of_senders_that_one_sender_alone_saw() {
    let dealt = deal(apart(1), "lists");
    let batch = prepare(&dealt, "lists", 1);
    let first = request(&dealt, &mut dealt.signers(), &[0], &[0, 1], &[0, 1, 2, 3, 4], "lists", 0);
    let macs = |req: &Request| -> Vec<[u8; 32]> {
        let sent = replies(&dealt.public, &mut true_senders(&dealt, &batch), req);
        sent.iter().map(|r| mac_in(r, 2, 0)).collect()
    };
    for at in 0..5 {
        let mut second = first.clone();
        second.senders[at] = 5;
        let with = |macs: &[[u8; 32]]| {
            taken(&dealt, 0, &second.nonces[0], &take(&second, &batch.rid, &batch.shown[0], &xor(macs)))
        };
        let (all, mut mixed) = (macs(&second), macs(&first));
        mixed[at] = all[at];
        assert_eq!(with(&mixed), Err(Abort::Echo), "helper 5 at place {at}");
        assert_eq!(with(&all), Ok(1), "the twin at place {at}");
    }
}

// No single byte of the label fixes a MAC or a mask. For each byte, another batch gives a label with the same byte
// there: a signer refuses the first batch's MACs under it, and a sender's masks under the two labels agree at one
// chance place at most.
#[test]
fn no_byte_of_the_label_fixes_a_mac_or_a_mask() {
    let dealt = deal(apart(1), "label bytes");
    let mut batch = prepare(&dealt, "label bytes", 1);
    let req = request(&dealt, &mut dealt.signers(), &[0], &[0, 1], &[0, 1, 2, 3, 4], "label bytes", 0);
    let rid = |n: u64| Tape::new("label bytes, rid", n).digest();
    let alike = alike_in_one_byte(|n| label_of(&dealt.public, &rid(n), &req, &batch.shown[0]));
    batch.rid = rid(0);
    let sent = replies(&dealt.public, &mut true_senders(&dealt, &batch), &req);
    let mac = xor(&sent.iter().map(|r| mac_in(r, 2, 0)).collect::<Vec<_>>());
    let mut under = |n: u64| {
        batch.rid = rid(n);
        let mut sender = shadow(&dealt.public, &batch, 0, dealt.helper(0).holders().to_vec());
        let masks = read(&sender.hand_off(&dealt.public, &req.encode()).unwrap(), width(2));
        (taken(&dealt, 0, &req.nonces[0], &take(&req, &batch.rid, &batch.shown[0], &mac)), masks)
    };
    let (twin, masks) = under(0);
    assert_eq!((twin, agree(&masks, &under(0).1)), (Ok(1), width(2)), "the twin, under the first label");
    for (at, &n) in alike.iter().enumerate() {
        let (verdict, others) = under(n);
        assert_eq!(verdict, Err(Abort::Echo), "MACs, byte {at}");
        assert!(agree(&masks, &others) <= 1, "masks, byte {at}");
    }
}

// A signer reads every bit of the MAC, and one error in each of two bytes does not cancel.
#[test]
fn a_signer_refuses_a_mac_that_is_wrong_in_any_byte() {
    let dealt = deal(apart(1), "bytes");
    let batch = prepare(&dealt, "bytes", 1);
    let mut signers = dealt.signers();
    let req = request(&dealt, &mut signers, &[0], &[0, 1], &[0, 1, 2, 3, 4], "bytes", 0);
    let (handed, _) = hand(&dealt, &batch, &mut true_senders(&dealt, &batch), &mut signers, &req);
    let (good, key) = (&handed.takes[0], dealt.holder(0));
    let with = |errors: &[(usize, u8)]| {
        let mut take = good.clone();
        for &(b, error) in errors {
            take[good.len() - 32 + b] ^= error;
        }
        accept(&dealt.public, &key, &mut vec![req.nonces[0]], &take).map(|s| s.len())
    };
    for b in 0..32 {
        for bit in 0..8 {
            assert_eq!(with(&[(b, 1 << bit)]), Err(Abort::Echo), "byte {b}, bit {bit}");
        }
        // Two errors in the top bit would cancel in an XOR and in a sum of the bytes.
        for other in 0..b {
            assert_eq!(with(&[(b, 128), (other, 128)]), Err(Abort::Echo), "bytes {other} and {b}");
        }
    }
    assert_eq!(with(&[]), Ok(1));
}

// A take uses up the nonce that it names and no other. So a signer refuses the same take a second time (it would hold
// one attempt twice, and could answer two challenges on it), and its other nonces still serve. A nonce is live only
// if it matches in every byte.
#[test]
fn a_take_strikes_the_nonce_that_it_names() {
    let dealt = deal(apart(1), "strike");
    let batch = prepare(&dealt, "strike", 3);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let ask = |g: u32| request(&dealt, &mut signers, &[g], &[0, 1], &[0, 1, 2, 3, 4], "strike", g as u64);
    let reqs: Vec<Request> = (0..3).map(ask).collect();
    for g in [1, 2, 0] {
        let (handed, _) = hand(&dealt, &batch, &mut senders, &mut signers, &reqs[g]);
        assert_eq!(signers[0].take(&dealt.public, &handed.takes[0]), Err(Abort::Nonce), "group {g} again");
        let named = &reqs[g].nonces[0];
        for at in 0..64 {
            assert_eq!(taken(&dealt, 0, &near(named, at), &handed.takes[0]), Err(Abort::Nonce), "byte {at}");
        }
        assert_eq!(taken(&dealt, 0, named, &handed.takes[0]), Ok(1));
    }
    assert_eq!(signers[0].held(), 3);
}

// A MAC needs the pair key: a coordinator that holds the keys of all senders with a signer, one of them wrong in one
// bit, cannot make it take a hand-off. With that key right, the same steps give a take that passes.
#[test]
fn a_take_needs_the_pair_key_of_each_sender() {
    let dealt = deal(Shape::a(3, 5, 1), "mac key");
    let batch = prepare(&dealt, "mac key", 1);
    let req = request(&dealt, &mut dealt.signers(), &[0], &[0, 1, 2], &[0, 1, 2, 3, 4], "mac key", 0);
    let forged = |wrong: usize, at: usize| {
        let one = |a: usize| {
            let mut keys = dealt.helper(a).holders().to_vec();
            if a == wrong {
                keys[0] = near(&keys[0], at);
            }
            shadow(&dealt.public, &batch, a, keys)
        };
        let sent = replies(&dealt.public, &mut (0..5).map(one).collect::<Vec<_>>(), &req);
        let mac = xor(&sent.iter().map(|r| mac_in(r, 3, 0)).collect::<Vec<_>>());
        taken(&dealt, 0, &req.nonces[0], &take(&req, &batch.rid, &batch.shown[0], &mac))
    };
    for a in 0..5 {
        for at in KEY_PLACES {
            assert_eq!(forged(a, at), Err(Abort::Echo), "the key of sender {a}, wrong at byte {at}");
        }
    }
    assert_eq!(forged(5, 0), Ok(1), "no key is wrong");
}

// In setting A parties 0 and 1 are senders and signers under one pair key. Sender 0's MAC for signer 1 does not stand
// in for sender 1's MAC for signer 0, so signer 0 takes nothing that sender 1 has not sent.
#[test]
fn a_mac_does_not_serve_in_the_other_direction() {
    let dealt = deal(Shape::a(3, 5, 1), "mac direction");
    let batch = prepare(&dealt, "mac direction", 1);
    let req = request(&dealt, &mut dealt.signers(), &[0], &[0, 1, 2], &[0, 1, 2, 3, 4], "mac direction", 0);
    let sent = replies(&dealt.public, &mut true_senders(&dealt, &batch), &req);
    let mut macs: Vec<[u8; 32]> = sent.iter().map(|r| mac_in(r, 3, 0)).collect();
    let with = |macs: &[[u8; 32]]| {
        taken(&dealt, 0, &req.nonces[0], &take(&req, &batch.rid, &batch.shown[0], &xor(macs)))
    };
    assert_eq!(with(&macs), Ok(1), "the twin, with sender 1's own MAC");
    macs[1] = mac_in(&sent[0], 3, 1);
    assert_eq!(with(&macs), Err(Abort::Echo));
}

/// What helper a masks for a group: xi, x, E and m packed, and its point of each signer's tag.
fn plain_outputs(dealt: &Dealt, a: usize, ready: &Ready, signers: &[u32]) -> Vec<u32> {
    let e = pack_digits(&ready.e);
    let mut out = [&ready.xi[..], &ready.x, &e, &pack_mask(&ready.m)].concat();
    let v0 = vector(&e, &ready.xi, &ready.x);
    for &i in signers {
        inner(&dealt.helper(a).k()[i as usize], &v0).push_to(&mut out);
    }
    out
}

// A sender's message hides its points from all who lack one of its pair keys with the signers: T - 1 corrupt signers
// and the coordinator read none of them, tags included, even if they miss only one bit of that key. With all T keys
// the same steps read every point.
#[test]
fn a_senders_points_open_only_to_the_keys_of_all_signers() {
    let dealt = deal(Shape::a(3, 5, 1), "mask key");
    let batch = prepare(&dealt, "mask key", 1);
    let s = [0u32, 1, 2];
    let req = request(&dealt, &mut dealt.signers(), &[0], &s, &[0, 1, 2, 3, 4], "mask key", 0);
    let sent = replies(&dealt.public, &mut true_senders(&dealt, &batch), &req);
    // Helper 1 is a signer too, and helper 4 is not.
    for a in [1usize, 4] {
        let (masked, plain) = (read(&sent[a], width(3)), plain_outputs(&dealt, a, &batch.groups[a][0], &s));
        assert_eq!(agree(&masked, &plain), 0, "points that helper {a} sent as they are");
        let stripped = |wrong: Option<(usize, usize)>| {
            let mut keys = dealt.helper(a).holders().to_vec();
            if let Some((j, at)) = wrong {
                keys[j] = near(&keys[j], at);
            }
            let masks =
                shadow(&dealt.public, &batch, a, keys).hand_off(&dealt.public, &req.encode()).unwrap();
            agree(&minus(&masked, &read(&masks, width(3))), &plain)
        };
        for j in 0..3 {
            for at in KEY_PLACES {
                assert_eq!(stripped(Some((j, at))), 0, "helper {a}, key {j} wrong at byte {at}");
            }
        }
        assert_eq!(stripped(None), width(3));
    }
}

/// A lane's outputs in the clear, in the order of a share.
fn clear(lane: &Lane) -> Vec<u32> {
    [&lane.xi[..], &lane.x, &pack_digits(&lane.e), &pack_mask(&lane.m)].concat()
}

// Masks are fresh for each group and each label: the coordinator's shares of two attempts do not give the difference
// of their outputs, which holds the difference of two nonces. With the signers' shares each sums to its lane.
#[test]
fn masks_differ_between_groups_and_between_labels() {
    let dealt = deal(Shape::a(3, 5, 1), "fresh masks");
    let mut signers = dealt.signers();
    let (s, h) = ([0u32, 1, 2], [0u32, 1, 2, 3, 4]);
    let mut held: Vec<(Vec<u32>, Vec<u32>)> = Vec::new();
    // Groups 0 and 1 of one batch under one label, and group 0 of another batch under another.
    for (n, groups) in [vec![0u32, 1], vec![0]].into_iter().enumerate() {
        let batch = prepare(&dealt, &format!("fresh masks {n}"), groups.len());
        let req = request(&dealt, &mut signers, &groups, &s, &h, "fresh masks", n as u64);
        let (handed, each) = hand(&dealt, &batch, &mut true_senders(&dealt, &batch), &mut signers, &req);
        for p in 0..groups.len() {
            let (own, lane) = (handed.shares[p][0][..OUTPUTS].to_vec(), clear(&batch.lanes[p][0]));
            let sum = each.iter().fold(own.clone(), |sum, one| plus(&sum, &one[p].values));
            assert_eq!(sum, lane, "the shares of all parties sum to the lane");
            assert_eq!(agree(&own, &lane), 0, "the coordinator's share alone");
            held.push((own, lane));
        }
    }
    for (other, what) in [(1, "groups"), (2, "labels")] {
        let read = agree(&minus(&held[0].0, &held[other].0), &minus(&held[0].1, &held[other].1));
        assert_eq!(read, 0, "differences that two {what} open");
    }
}

// Under one pair key, the stream from a to j is neither the stream from j to a nor its negative. The difference of a
// sender's masks under two pair keys holds only its streams to the other party, so the test compares these differences.
#[test]
fn the_masks_of_a_pair_differ_by_direction() {
    let dealt = deal(Shape::a(2, 3, 1), "mask direction");
    let batch = prepare(&dealt, "mask direction", 1);
    let req = request(&dealt, &mut dealt.signers(), &[0], &[0, 1], &[0, 1, 2], "mask direction", 0);
    let (own, pair, other) = ([1u8; 32], [2u8; 32], [3u8; 32]);
    let masks = |a: usize, keys: [[u8; 32]; 3]| {
        let mut sender = shadow(&dealt.public, &batch, a, keys.to_vec());
        read(&sender.hand_off(&dealt.public, &req.encode()).unwrap(), width(2))
    };
    let from_0 = |own: [u8; 32]| minus(&masks(0, [own, pair, [0; 32]]), &masks(0, [own, other, [0; 32]]));
    let from_1 = |own: [u8; 32]| minus(&masks(1, [pair, own, [0; 32]]), &masks(1, [other, own, [0; 32]]));
    assert_eq!(agree(&from_0(own), &from_1(own)), 0, "equal streams");
    assert_eq!(zeros(&plus(&from_0(own), &from_1(own))), 0, "opposite streams");
    // The twin: the stream under a sender's own seed cancels, so that another seed leaves each difference as it is.
    assert_eq!((from_0(own), from_1(own)), (from_0([4; 32]), from_1([4; 32])));
}

/// The challenge c on a formatted message and a claimed E*, as a polynomial and as its transform.
fn challenge_of(public: &Public, d_low: &[u32], message: &[u8], e: &[u32]) -> (Poly, Poly) {
    let mu = mldsa::hash::mu_internal(&public.stock().tr, message);
    let (_, c_hat) = challenge(&mu, &w1_of(d_low, &digits_of(e)));
    let mut c = c_hat;
    intt(&mut c);
    (c, c_hat)
}

/// What the signer at place q pads in round 1: its share of E.
fn plain_one(share: &Share) -> Vec<u32> {
    share.values[AT_E..AT_E + E_VALUES].to_vec()
}

/// What it pads in round 2: its shares of xi + 8 c s1 and of x + 16 c A s1.
fn plain_two(dealt: &Dealt, share: &Share, q: usize, c: &Poly) -> Vec<u32> {
    let (j, lambda) = (share.signers[q] as usize, weight_of(&share.signers, q));
    let weighted: Vec<u32> = dealt.s1_share(j).iter().map(|v| mul(*v, lambda)).collect();
    let s: Vec<Poly> = (0..5).map(|i| poly_of(&weighted, i)).collect();
    let mut a_s = [[0u32; 256]; 6];
    dealt.public.stock().a.times(&s, &mut a_s);
    let times = |p: &Poly, by: u32| multiply(c, p).map(|v| mul(by, v));
    let first: Vec<u32> = s.iter().flat_map(|p| times(p, 8)).collect();
    let second: Vec<u32> = a_s.iter().flat_map(|p| times(p, 16)).collect();
    [plus(&share.values[AT_XI..AT_XI + N1], &first), plus(&share.values[AT_X..AT_X + N2], &second)].concat()
}

/// g_j on a chain, which the test reads from the signer's private seed.
fn seed_of(dealt: &Dealt, j: u32, chain: &[u8; 64]) -> F11 {
    draw(&dealt.holder(j as usize).holders()[j as usize], chain, j)
}

/// The difference of two vectors of F^284.
fn less(a: &[F11], b: &[F11]) -> Vec<F11> {
    a.iter().zip(b).map(|(x, y)| x.minus(*y)).collect()
}

/// What it pads in round 3 on the claim V* and the chain d_3: its share of m under G, and its part of each lock.
fn plain_three(
    dealt: &Dealt,
    share: &Share,
    q: usize,
    c_hat: &Poly,
    v: &[F11],
    chain: &[u8; 64],
) -> Vec<u32> {
    let (j, lambda) = (share.signers[q], weight_of(&share.signers, q));
    let (key, g) = (dealt.holder(j as usize), seed_of(dealt, j, chain));
    let mut out = plus(&share.values[AT_M..AT_M + M_VALUES], &unlocking(chain, j, &g));
    for (p, &i) in share.signers.iter().enumerate() {
        let term = (0..256).fold(F11::ZERO, |s, x| s.plus_scaled(key.sigma()[i as usize][x], c_hat[x]));
        let mut lock = F11::at(&share.values, AT_TAGS + 11 * p).plus(term.scale(lambda));
        if p == q {
            lock = lock.plus(g).plus(inner(key.k(), &less(&dealt.public.public_part(c_hat), v)));
        }
        lock.push_to(&mut out);
    }
    out
}

/// The pad in a message: its values less what it pads.
fn pad(message: &[u8], plain: &[u32]) -> Vec<u32> {
    minus(&read(message, plain.len()), plain)
}

/// The sum of the signers' pads.
fn total(pads: &[Vec<u32>]) -> Vec<u32> {
    pads.iter().fold(vec![0; pads[0].len()], |sum, p| plus(&sum, p))
}

/// Signers 0, 2 and 4 of a key at 3 of 5, each holding lane 0 of some groups, one hand-off for each group.
struct Three {
    dealt: Dealt,
    signers: Vec<Signer>,
    handed: Vec<(Handed, Vec<Vec<Share>>)>,
}

const S: [u32; 3] = [0, 2, 4];

fn three(label: &str, groups: u32) -> Three {
    let dealt = deal(Shape::a(3, 5, 1), label);
    let batch = prepare(&dealt, label, groups as usize);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let mut handed = Vec::new();
    for g in 0..groups {
        let req = request(&dealt, &mut signers, &[g], &S, &[0, 1, 2, 3, 4], label, g as u64);
        handed.push(hand(&dealt, &batch, &mut senders, &mut signers, &req));
    }
    Three { dealt, signers, handed }
}

// Each message of signing carries a pad of its own: none goes out bare, and no round takes the pad of another, which
// would open the difference of a signer's two messages. The pads of a round sum to zero over the signers, which also
// shows that the test reads them right.
#[test]
fn each_round_has_a_pad_of_its_own() {
    let Three { dealt, mut signers, handed } = three("pads", 1);
    let (public, (handed, held)) = (&dealt.public, &handed[0]);
    let message = formatted(b"", b"pads").unwrap();
    let (mut session, one) = Session::open(public, handed, 0, 0, &message).unwrap();
    let r1 = round(&mut signers, &S, |p| p.round1_among(public, &S, &message, &one)).unwrap();
    let e = session.sum_one(&r1).unwrap();
    let two = session.claim_one(&e).unwrap();
    let r2 = round(&mut signers, &S, |p| p.round2(public, &two)).unwrap();
    let (psi, psi2) = (vec![MIDDLE; N1], vec![MIDDLE; N2]);
    let (three, _) = session.claim_two(public, &psi, &psi2).unwrap();
    let r3 = round(&mut signers, &S, |p| p.round3(public, &three)).unwrap();
    let (c, c_hat) = challenge_of(public, &handed.d_low[0][0], &message, &e);
    let (v, chain) = (vector(&e, &psi, &psi2), session.chain());
    let pads: [Vec<Vec<u32>>; 3] = [
        (0..3).map(|q| pad(&r1[q], &plain_one(&held[q][0]))).collect(),
        (0..3).map(|q| pad(&r2[q], &plain_two(&dealt, &held[q][0], q, &c))).collect(),
        (0..3).map(|q| pad(&r3[q], &plain_three(&dealt, &held[q][0], q, &c_hat, &v, &chain))).collect(),
    ];
    for r in 0..3 {
        let sum = total(&pads[r]);
        assert_eq!(zeros(&sum), sum.len(), "the pads of round {} sum to zero", r + 1);
        for q in 0..3 {
            assert_eq!(zeros(&pads[r][q]), 0, "round {}, signer {q}: values without a pad", r + 1);
            for earlier in 0..r {
                let same = agree(&pads[r][q], &pads[earlier][q]);
                assert_eq!(same, 0, "signer {q}: round {} takes the pad of round {}", r + 1, earlier + 1);
            }
        }
    }
}

// d_1 names the attempt whole. If two signers answer round 1 on attempts that differ in lane, group or label alone,
// their pads do not cancel; on one attempt they do.
#[test]
fn round_one_opens_only_on_one_attempt() {
    let dealt = deal(apart(2), "one attempt");
    let public = &dealt.public;
    let message = formatted(b"", b"one attempt").unwrap();
    let mut signers = dealt.signers();
    // For each attempt, the pad of each of the two signers.
    let mut pads: Vec<Vec<Vec<u32>>> = Vec::new();
    for (n, groups) in [vec![0u32, 1], vec![0]].into_iter().enumerate() {
        let batch = prepare(&dealt, &format!("one attempt {n}"), groups.len());
        let req = request(&dealt, &mut signers, &groups, &[0, 1], &[0, 1, 2, 3, 4], "one attempt", n as u64);
        let (handed, held) = hand(&dealt, &batch, &mut true_senders(&dealt, &batch), &mut signers, &req);
        for at in 0..2 * groups.len() {
            let one = request_one(&handed.label, groups[at / 2], at as u32 % 2, &message);
            let r1 =
                round(&mut signers, &[0, 1], |p| p.round1_among(public, &[0, 1], &message, &one)).unwrap();
            pads.push((0..2).map(|q| pad(&r1[q], &plain_one(&held[q][at]))).collect());
        }
    }
    // Attempt 0 is lane 0 of group 0; 1 is its other lane, 2 the other group, and 4 group 0 of the other batch.
    assert_eq!(zeros(&plus(&pads[0][0], &pads[0][1])), E_VALUES, "one attempt");
    for (other, what) in [(1, "lanes"), (2, "groups"), (4, "labels")] {
        let open = zeros(&plus(&pads[0][0], &pads[other][1]));
        assert_eq!(open, 0, "values that two {what} open");
    }
}

// d_2 hashes d_1 and E*. If one signer answered round 1 on another message, or got another E*, the pads of round 2 do
// not cancel: the sum would show xi under a mix of two challenges. That holds for each byte of a value of E*, and for
// the bits above its digits, which the challenge does not read and the lock does.
#[test]
fn round_two_opens_only_on_one_message_and_one_claim() {
    // What the last signer gets: a message of 300 bytes, and a step added at a place of E*.
    let first = [7u8; 300];
    let cases: [([u8; 300], usize, u32); 9] = [
        (first, 0, 0),
        (near(&first, 0), 0, 0),
        (near(&first, 150), 0, 0),
        (near(&first, 299), 0, 0),
        (first, 0, 1),
        (first, 150, 1 << 8),
        (first, 306, 1 << 16),
        (first, 0, 1 << 20),
        (first, 307, 1 << 4),
    ];
    let Three { dealt, mut signers, handed } = three("chain", cases.len() as u32);
    let public = &dealt.public;
    for (g, (handed, held)) in handed.iter().enumerate() {
        let mut pads = Vec::new();
        for q in 0..3 {
            let (message, at, step) = cases[if q == 2 { g } else { 0 }];
            let (message, mut e) = (&formatted(b"", &message).unwrap(), vec![5u32; E_VALUES]);
            e[at] += step;
            let signer = &mut signers[S[q] as usize];
            signer
                .round1_among(public, &S, message, &request_one(&handed.label, g as u32, 0, message))
                .unwrap();
            let r2 = signer.round2(public, &request_two(&handed.label, g as u32, 0, &e)).unwrap();
            let (c, _) = challenge_of(public, &handed.d_low[0][0], message, &e);
            pads.push(pad(&r2, &plain_two(&dealt, &held[q][0], q, &c)));
        }
        assert_eq!(zeros(&total(&pads)), if g == 0 { N1 + N2 } else { 0 }, "values open in case {g}");
    }
}

// d_3 hashes psi* and psi'*: if one signer got another claim, in any byte of a value of either, the pads of round 3
// cancel nowhere, neither on m nor on a lock. On one claim they cancel everywhere, and the coordinator reads lock 0 as
// g_0 + <K_0, V(c*) - V*>.
#[test]
fn round_three_opens_only_on_one_claim() {
    // The step added for the last signer at a place of (psi*, psi'*).
    let cases =
        [(0, 0), (0, 1), (640, 1 << 8), (N1 - 1, 1 << 16), (N1, 1 << 16), (2000, 1 << 8), (N1 + N2 - 1, 1)];
    let Three { dealt, mut signers, handed } = three("one claim", cases.len() as u32);
    let public = &dealt.public;
    let message = formatted(b"", b"one claim").unwrap();
    for (g, (handed, held)) in handed.iter().enumerate() {
        let (mut session, one) = Session::open(public, handed, 0, 0, &message).unwrap();
        let r1 = round(&mut signers, &S, |p| p.round1_among(public, &S, &message, &one)).unwrap();
        let e = session.sum_one(&r1).unwrap();
        let two = session.claim_one(&e).unwrap();
        let r2 = round(&mut signers, &S, |p| p.round2(public, &two)).unwrap();
        let (true_psi, true_psi2) = session.sum_two(public, &r2).unwrap();
        let (_, c_hat) = challenge_of(public, &handed.d_low[0][0], &message, &e);
        let (mut r3, mut pads) = (Vec::new(), Vec::new());
        for q in 0..3 {
            let (at, step) = cases[if q == 2 { g } else { 0 }];
            let mut claim = vec![MIDDLE; N1 + N2];
            claim[at] += step;
            // A session of its own gives this signer's request and chain.
            let (mut own, _) = Session::open(public, handed, 0, 0, &message).unwrap();
            own.claim_one(&e).unwrap();
            let (three, _) = own.claim_two(public, &claim[..N1], &claim[N1..]).unwrap();
            r3.push(signers[S[q] as usize].round3(public, &three).unwrap());
            let v = vector(&e, &claim[..N1], &claim[N1..]);
            pads.push(pad(&r3[q], &plain_three(&dealt, &held[q][0], q, &c_hat, &v, &own.chain())));
        }
        assert_eq!(zeros(&total(&pads)), if g == 0 { M_VALUES + 33 } else { 0 }, "values open in case {g}");
        let (psi, psi2) = (vec![MIDDLE; N1], vec![MIDDLE; N2]);
        session.claim_two(public, &psi, &psi2).unwrap();
        let (_, locks) = session.locks(&r3).unwrap();
        let error = less(&vector(&e, &true_psi, &true_psi2), &vector(&e, &psi, &psi2));
        let opened = seed_of(&dealt, S[0], &session.chain()).plus(inner(&dealt.k[S[0] as usize], &error));
        assert_eq!(locks[0] == opened, g == 0, "lock 0 in case {g}");
    }
}

/// Holder j's key, with other pair keys for the holders.
fn holder_with(dealt: &Dealt, j: usize, holders: Vec<[u8; 32]>) -> HolderKey {
    let key = dealt.holder(j);
    let (s1, sigma, k) = (key.s1().to_vec(), key.sigma().to_vec(), key.k().to_vec());
    HolderKey::from_parts(&dealt.public, j, s1, sigma, k, holders, key.helpers().to_vec()).unwrap()
}

// A signer's pad needs its pair key with each co-signer: with one bit wrong in one of them, another pad comes out.
// With all of them the same steps give the signer's message.
#[test]
fn a_pad_needs_the_pair_key_of_each_co_signer() {
    let dealt = deal(Shape::a(3, 5, 1), "pad key");
    let public = &dealt.public;
    let batch = prepare(&dealt, "pad key", 1);
    let message = formatted(b"", b"pad key").unwrap();
    let mut signers = dealt.signers();
    let req = request(&dealt, &mut signers, &[0], &S, &[0, 1, 2, 3, 4], "pad key", 0);
    let (handed, _) = hand(&dealt, &batch, &mut true_senders(&dealt, &batch), &mut signers, &req);
    let one = request_one(&handed.label, 0, 0, &message);
    let sent = read(&signers[0].round1_among(public, &S, &message, &one).unwrap(), E_VALUES);
    // A second signer 0 gives out the same nonce, takes the same hand-off and holds the same share.
    let again = |wrong: Option<(usize, usize)>| {
        let mut keys = dealt.holder(0).holders().to_vec();
        if let Some((j, at)) = wrong {
            keys[j] = near(&keys[j], at);
        }
        let mut second = vec![Signer::new(holder_with(&dealt, 0, keys))];
        request(&dealt, &mut second, &[0], &[0], &[], "pad key", 0);
        second[0].take(public, &handed.takes[0]).unwrap();
        agree(&sent, &read(&second[0].round1_among(public, &S, &message, &one).unwrap(), E_VALUES))
    };
    for j in [2, 4] {
        for at in KEY_PLACES {
            assert_eq!(again(Some((j, at))), 0, "the key of co-signer {j}, wrong at byte {at}");
        }
    }
    assert_eq!(again(None), E_VALUES);
    assert_eq!(again(Some((1, 0))), E_VALUES, "a holder outside S has no part in the pad");
}

// No single byte of the chain fixes a pad. For each byte, another message gives a d_1 with the same byte there, and a
// copy of the signer that answers round 1 on it sends values that agree nowhere with those of the first message.
#[test]
fn no_byte_of_the_chain_fixes_a_pad() {
    let dealt = deal(apart(1), "chain bytes");
    let batch = prepare(&dealt, "chain bytes", 1);
    let mut signers = dealt.signers();
    let req = request(&dealt, &mut signers, &[0], &[0, 1], &[0, 1, 2, 3, 4], "chain bytes", 0);
    let (handed, _) = hand(&dealt, &batch, &mut true_senders(&dealt, &batch), &mut signers, &req);
    let message = |n: u64| formatted(b"", &n.to_le_bytes()).unwrap();
    // A copy of signer 0 gives out the same nonce, takes the same hand-off and holds the same share.
    let sent = |n: u64| {
        let mut copy = vec![Signer::new(dealt.holder(0))];
        request(&dealt, &mut copy, &[0], &[0], &[], "chain bytes", 0);
        copy[0].take(&dealt.public, &handed.takes[0]).unwrap();
        let one = request_one(&handed.label, 0, 0, &message(n));
        read(&copy[0].round1_among(&dealt.public, &[0, 1], &message(n), &one).unwrap(), E_VALUES)
    };
    let first = sent(0);
    assert_eq!(agree(&first, &sent(0)), E_VALUES, "the twin, on the first message");
    for (at, &n) in alike_in_one_byte(|n| first_link(&handed.label, 0, 0, &message(n))).iter().enumerate() {
        assert_eq!(agree(&first, &sent(n)), 0, "byte {at}");
    }
}

// The pad G on a signer's share of m changes with the chain, the signer and each byte of the seed g. So a guess at g
// can be tried against one signer in one attempt only.
#[test]
fn the_pad_on_the_mask_reads_the_attempt_the_signer_and_the_seed() {
    let mut tape = Tape::new("unlocking", 0);
    let (chain, g) = (tape.digest(), tape.ext());
    let hide = unlocking(&chain, 1, &g);
    assert_eq!(hide, unlocking(&chain, 1, &g));
    for at in DIGEST_PLACES {
        assert_eq!(agree(&hide, &unlocking(&near(&chain, at), 1, &g)), 0, "another attempt");
    }
    for signer in [0, 2, 257] {
        assert_eq!(agree(&hide, &unlocking(&chain, signer, &g)), 0, "signer {signer}");
    }
    for at in 0..11 {
        for bit in [0, 8, 16] {
            let mut other = g;
            other.0[at] ^= 1 << bit;
            assert_eq!(agree(&hide, &unlocking(&chain, 1, &other)), 0, "another seed, place {at}, bit {bit}");
        }
    }
}

// The seed g of a lock and the digests of the chain read their inputs whole: one bit changed at either end of a key or
// a digest, in a higher byte of a number or in any byte of a long message gives another value.
#[test]
fn the_seed_of_a_lock_and_the_chain_read_their_inputs_whole() {
    let mut tape = Tape::new("whole inputs", 0);
    let (private, chain) = (tape.bytes(), tape.digest());
    let (g, d1, next) =
        (draw(&private, &chain, 1), first_link(&chain, 1, 1, b"ab"), next_link(&chain, &[1, 2]));
    for (at, place) in KEY_PLACES.into_iter().zip(DIGEST_PLACES) {
        assert_eq!(agree(&g.0, &draw(&near(&private, at), &chain, 1).0), 0, "byte {at} of the private seed");
        assert_eq!(agree(&g.0, &draw(&private, &near(&chain, place), 1).0), 0, "byte {place} of the chain");
        assert_ne!(d1, first_link(&near(&chain, place), 1, 1, b"ab"), "byte {place} of the label");
        assert_ne!(next, next_link(&near(&chain, place), &[1, 2]), "byte {place} of the last link");
    }
    for other in [0, 257] {
        assert_eq!(agree(&g.0, &draw(&private, &chain, other).0), 0, "signer {other}");
        assert_ne!(d1, first_link(&chain, other, 1, b"ab"), "group {other}");
        assert_ne!(d1, first_link(&chain, 1, other, b"ab"), "lane {other}");
    }
    let long = [7u8; 300];
    for at in 0..long.len() {
        let (one, other) = (first_link(&chain, 1, 1, &long), first_link(&chain, 1, 1, &near(&long, at)));
        assert_ne!(one, other, "byte {at} of the message");
    }
    let again = (draw(&private, &chain, 1), first_link(&chain, 1, 1, b"ab"), next_link(&chain, &[1, 2]));
    assert_eq!(again, (g, d1, next));
}

// A request names an attempt by label, group and lane, and in each round a signer answers only on an attempt that it
// holds under all three. A failed test ends the attempt: no second claim is tried on it.
#[test]
fn a_round_names_a_held_attempt_and_a_failed_test_ends_it() {
    let Three { dealt, mut signers, handed } = three("names", 1);
    let (public, label) = (&dealt.public, handed[0].0.label);
    let message = formatted(b"", b"names").unwrap();
    let mut others = vec![(label, 1, 0), (label, 0, 1)];
    others.extend((0..64).map(|at| (near(&label, at), 0, 0)));
    let signer = &mut signers[0];
    for (n, (name, group, lane)) in others.iter().enumerate() {
        let one = request_one(name, *group, *lane, &message);
        assert_eq!(signer.round1_among(public, &S, &message, &one), Err(Abort::Step), "round 1, name {n}");
    }
    signer.round1_among(public, &S, &message, &request_one(&label, 0, 0, &message)).unwrap();
    for (n, (name, group, lane)) in others.iter().enumerate() {
        let two = request_two(name, *group, *lane, &[0; E_VALUES]);
        assert_eq!(signer.round2(public, &two), Err(Abort::Step), "round 2, name {n}");
    }
    signer.round2(public, &request_two(&label, 0, 0, &[0; E_VALUES])).unwrap();
    for (n, (name, group, lane)) in others.iter().enumerate() {
        let three = request_three(name, *group, *lane, &[MIDDLE; N1], &[MIDDLE; N2]);
        assert_eq!(signer.round3(public, &three), Err(Abort::Step), "round 3, name {n}");
    }
    let fails = request_three(&label, 0, 0, &[0; N1], &[MIDDLE; N2]);
    let passes = request_three(&label, 0, 0, &[MIDDLE; N1], &[MIDDLE; N2]);
    assert_eq!(signer.round3(public, &fails), Err(Abort::Failed));
    assert_eq!(signer.round3(public, &passes), Err(Abort::Step));
    assert_eq!(signer.held(), 0);
    // The twin: another signer that gets the passing claim first answers it.
    let signer = &mut signers[2];
    signer.round1_among(public, &S, &message, &request_one(&label, 0, 0, &message)).unwrap();
    signer.round2(public, &request_two(&label, 0, 0, &[0; E_VALUES])).unwrap();
    assert!(signer.round3(public, &passes).is_ok());
}

// A signer runs the public test on the claims and on its own D, w1 and c t0. In each case two signers of one attempt
// get claims that differ by one step in one value: one fails at a bound, and the other passes.
#[test]
fn a_signer_tests_the_claims_against_its_own_values() {
    let Three { dealt, mut signers, handed } = three("clauses", 5);
    let public = &dealt.public;
    let (message, e) = (formatted(b"", b"clauses").unwrap(), [0x35a7c; E_VALUES]);
    for (g, (handed, _)) in handed.iter().enumerate() {
        let d = &handed.d_low[0][0];
        let w1 = w1_of(d, &digits_of(&e));
        let ct0 = public.ct0(&challenge_of(public, d, &message, &e).1);
        // The claims (psi*, psi'*) with all values in the middle, and the place and value at which they fail.
        let mut claim = vec![MIDDLE; N1 + N2];
        let (at, fails, passes) = match g {
            // psi is at least 8 beta.
            0 => (N1 - 1, 8 * 196 - 1, 8 * 196),
            // psi' is at least o + 16 beta, where the offset o comes from D. At a large o this bound is the higher.
            1 => {
                let c = (0..N2).rfind(|&c| offset(d[c]) > 200).unwrap();
                let least = (offset(d[c]) + 16 * 196) as u32;
                (N1 + c, least - 1, least)
            }
            // psi' + w1 is at least 3,280, so that the low part keeps its bound. At a small o this bound is the higher.
            // The place is one where neither D nor E* alone gives w1.
            2 => {
                let (of_d, of_e) = (w1_of(d, &[0; N2]), w1_of(&[0; N2], &digits_of(&e)));
                let c = (0..N2)
                    .rfind(|&c| offset(d[c]) < 100 && ![0, of_d[c], of_e[c]].contains(&w1[c]))
                    .unwrap();
                (N1 + c, 3279 - w1[c], 3280 - w1[c])
            }
            // At most 55 places may need a hint. With u = floor((psi' + w1) / 16), a place may need one if
            // u + 9 + c t0 > 2 gamma2. Here 55 places may, and a 56th lies at that bound.
            3 => {
                let least = |c: usize| 16 * (2 * 261888 - 8 - ct0[c]) as u32 - w1[c];
                let places: Vec<usize> = (0..N2).filter(|&c| ct0[c] > 1000).take(56).collect();
                places.iter().for_each(|&c| claim[N1 + c] = least(c));
                (N1 + places[55], least(places[55]), least(places[55]) - 1)
            }
            // The same at the other end, where a place may need a hint if u - 8 + c t0 <= 0.
            _ => {
                let most = |c: usize| 16 * (8 - ct0[c]) as u32 + 15 - w1[c];
                let places: Vec<usize> = (0..N2).filter(|&c| ct0[c] < -1000).take(56).collect();
                places.iter().for_each(|&c| claim[N1 + c] = most(c));
                (N1 + places[55], most(places[55]), most(places[55]) + 1)
            }
        };
        let (label, group) = (&handed.label, g as u32);
        // The two signers change from case to case, so that each both fails and passes.
        let (one, other) = (S[g % 3] as usize, S[(g + 1) % 3] as usize);
        for (j, value, verdict) in [(one, fails, Some(Abort::Failed)), (other, passes, None)] {
            claim[at] = value;
            signers[j].round1_among(public, &S, &message, &request_one(label, group, 0, &message)).unwrap();
            signers[j].round2(public, &request_two(label, group, 0, &e)).unwrap();
            let sent = signers[j].round3(public, &request_three(label, group, 0, &claim[..N1], &claim[N1..]));
            assert_eq!(sent.err(), verdict, "case {g}, signer {j}");
        }
    }
}

// A signer compares the message that the coordinator names with its caller's, byte for byte, here on 300 bytes.
#[test]
fn a_signer_refuses_a_request_that_names_another_message() {
    let Three { dealt, mut signers, handed } = three("message", 1);
    let (public, label) = (&dealt.public, handed[0].0.label);
    let approved = [0u8; 300];
    let mut others: Vec<Vec<u8>> = (0..approved.len()).map(|at| near(&approved, at).to_vec()).collect();
    others.extend([vec![0; 299], vec![0; 301], Vec::new()]);
    for (n, named) in others.iter().enumerate() {
        let sent = signers[0].round1_among(public, &S, &approved, &request_one(&label, 0, 0, named));
        assert_eq!(sent, Err(Abort::Message), "message {n}");
    }
    assert!(signers[0].round1_among(public, &S, &approved, &request_one(&label, 0, 0, &approved)).is_ok());
}

// The coordinator's side refuses a step before the claim that it needs, a claim of another length, and one reply too
// few or too many.
#[test]
fn the_coordinator_refuses_early_steps_and_other_counts() {
    let dealt = deal(apart(1), "order");
    let public = &dealt.public;
    let batch = prepare(&dealt, "order", 1);
    let mut signers = dealt.signers();
    let req = request(&dealt, &mut signers, &[0], &[0, 1], &[0, 1, 2, 3, 4], "order", 0);
    let sent = replies(public, &mut true_senders(&dealt, &batch), &req);
    let off = |r: &[Vec<u8>]| [r[1..].to_vec(), [r, &r[..1]].concat()];
    let collected = |r: &[Vec<u8>]| collect(public, &batch.rid, &batch.shown[0], &req.encode(), r);
    for other in off(&sent) {
        assert_eq!(collected(&other).err(), Some(Abort::Malformed), "{} senders' messages", other.len());
    }
    let handed = collected(&sent).unwrap();
    for q in 0..2 {
        signers[q].take(public, &handed.takes[q]).unwrap();
    }
    let message = formatted(b"", b"order").unwrap();
    let (mut session, one) = Session::open(public, &handed, 0, 0, &message).unwrap();
    let r1 = round(&mut signers, &[0, 1], |p| p.round1_among(public, &[0, 1], &message, &one)).unwrap();
    let (psi, psi2) = (vec![MIDDLE; N1 + 1], vec![MIDDLE; N2 + 1]);
    assert_eq!(session.claim_two(public, &psi[..N1], &psi2[..N2]).err(), Some(Abort::Step), "psi* before E*");
    for other in off(&r1) {
        assert_eq!(session.sum_one(&other).err(), Some(Abort::Malformed), "{} replies", other.len());
    }
    let e = session.sum_one(&r1).unwrap();
    for other in [e[1..].to_vec(), [&e[..], &[0]].concat()] {
        assert_eq!(session.claim_one(&other).err(), Some(Abort::Malformed), "E* of {} values", other.len());
    }
    let two = session.claim_one(&e).unwrap();
    let r2 = round(&mut signers, &[0, 1], |p| p.round2(public, &two)).unwrap();
    assert!(session.sum_two(public, &r2).is_ok());
    // A second session on the same attempt stays one step behind, and gets the same replies.
    let (mut behind, _) = Session::open(public, &handed, 0, 0, &message).unwrap();
    assert_eq!(behind.sum_two(public, &r2).err(), Some(Abort::Step), "the sums of round 2 before E*");
    behind.claim_one(&e).unwrap();
    for (a, b) in [(N1 - 1, N2), (N1 + 1, N2), (N1, N2 - 1), (N1, N2 + 1)] {
        let claimed = session.claim_two(public, &psi[..a], &psi2[..b]);
        assert_eq!(claimed.err(), Some(Abort::Step), "claims of {a} and {b} values");
    }
    let (three, _) = session.claim_two(public, &psi[..N1], &psi2[..N2]).unwrap();
    let r3 = round(&mut signers, &[0, 1], |p| p.round3(public, &three)).unwrap();
    assert!(session.locks(&r3).is_ok());
    assert_eq!(behind.locks(&r3).err(), Some(Abort::Step), "the locks before psi*");
}

// Each request has one form: a byte after its end is refused at a sender and in each round, and the request as it was
// then passes.
#[test]
fn a_request_with_a_byte_after_its_end_is_refused() {
    let dealt = deal(apart(1), "ends");
    let public = &dealt.public;
    let batch = prepare(&dealt, "ends", 1);
    let (mut senders, mut signers) = (true_senders(&dealt, &batch), dealt.signers());
    let longer = |bytes: &[u8]| [bytes, &[0]].concat();
    let req = request(&dealt, &mut signers, &[0], &[0, 1], &[0, 1, 2, 3, 4], "ends", 0);
    assert_eq!(senders[0].hand_off(public, &longer(&req.encode())), Err(Abort::Malformed));
    let label = hand(&dealt, &batch, &mut senders, &mut signers, &req).0.label;
    let (message, signer) = (formatted(b"", b"ends").unwrap(), &mut signers[0]);
    let one = request_one(&label, 0, 0, &message);
    assert_eq!(signer.round1_among(public, &[0, 1], &message, &longer(&one)), Err(Abort::Malformed));
    assert!(signer.round1_among(public, &[0, 1], &message, &one).is_ok());
    let two = request_two(&label, 0, 0, &[0; E_VALUES]);
    assert_eq!(signer.round2(public, &longer(&two)), Err(Abort::Malformed));
    assert!(signer.round2(public, &two).is_ok());
    let three = request_three(&label, 0, 0, &[MIDDLE; N1], &[MIDDLE; N2]);
    assert_eq!(signer.round3(public, &longer(&three)), Err(Abort::Malformed));
    assert!(signer.round3(public, &three).is_ok());
}

// A nonce hashes the signer's private seed and the caller's seed, each whole, so that neither alone foretells it. It
// hashes no pair key, which another holder knows, and it hashes the holder's number.
#[test]
fn a_nonce_reads_the_private_seed_and_the_fresh_seed() {
    let dealt = deal(apart(1), "nonce");
    for me in 0..3 {
        // The first nonce of a holder, whose private seed lies at its own place among its keys.
        let nonce = |wrong: Option<(usize, usize)>, seed: &[u8; 32]| {
            let mut keys = dealt.holder(me).holders().to_vec();
            if let Some((j, at)) = wrong {
                keys[j] = near(&keys[j], at);
            }
            Signer::new(holder_with(&dealt, me, keys)).nonce(seed).unwrap()
        };
        let (seed, first) = ([1; 32], nonce(None, &[1; 32]));
        for at in KEY_PLACES {
            assert_ne!(first, nonce(Some((me, at)), &seed), "holder {me}, byte {at} of the private seed");
            assert_ne!(first, nonce(None, &near(&seed, at)), "holder {me}, byte {at} of the fresh seed");
            let others = [1, 2].map(|step| nonce(Some(((me + step) % 3, at)), &seed));
            assert_eq!([first; 2], others, "holder {me}, byte {at} of a pair key");
        }
    }
    let on_one_seed =
        |me: usize| Signer::new(holder_with(&dealt, me, vec![[2; 32]; 3])).nonce(&[1; 32]).unwrap();
    assert_ne!(on_one_seed(0), on_one_seed(2), "two holders on the same seeds");
    assert_eq!(on_one_seed(2), on_one_seed(2));
}

// A context of 256 bytes has no length byte: it would read as an empty context before another message.
#[test]
fn a_context_above_255_bytes_is_refused() {
    assert_eq!(formatted(&[1; 256], b"m"), None);
    assert_eq!(formatted(&[1; 255], b"m").map(|m| (m[0], m[1], m.len())), Some((0, 255, 258)));
}

/// The parts of a holder's key, as HolderKey::new takes them.
struct Parts {
    me: usize,
    s1: Vec<u32>,
    sigma: Vec<Vec<F11>>,
    k: Vec<F11>,
    holders: Vec<[u8; 32]>,
    helpers: Vec<[u8; 32]>,
}

// A holder's key is made only at its lengths and with values below q, so that no later call reads past a list or
// computes on a value outside the field.
#[test]
fn a_holders_key_out_of_range_is_refused() {
    let dealt = deal(apart(1), "holder key");
    let made = |change: &dyn Fn(&mut Parts)| {
        let key = dealt.holder(2);
        let (s1, sigma, k) = (key.s1().to_vec(), key.sigma().to_vec(), key.k().to_vec());
        let (holders, helpers) = (key.holders().to_vec(), key.helpers().to_vec());
        let mut p = Parts { me: 2, s1, sigma, k, holders, helpers };
        change(&mut p);
        HolderKey::from_parts(&dealt.public, p.me, p.s1, p.sigma, p.k, p.holders, p.helpers).is_some()
    };
    assert!(!made(&|p| p.me = 3), "holder 3 of 3");
    assert!(!made(&|p| p.s1.truncate(N1 - 1)), "s1 short");
    assert!(!made(&|p| p.s1.push(0)), "s1 long");
    assert!(!made(&|p| p.s1[0] = Q) && !made(&|p| p.s1[N1 - 1] = Q), "s1 at q");
    assert!(!made(&|p| p.k.truncate(V_LEN - 1)), "K short");
    assert!(!made(&|p| p.k.push(F11::ZERO)), "K long");
    assert!(!made(&|p| p.k[0].0[0] = Q) && !made(&|p| p.k[V_LEN - 1].0[10] = Q), "K at q");
    assert!(!made(&|p| p.sigma.truncate(2)), "sigma of two holders");
    assert!(!made(&|p| p.sigma.push(vec![F11::ZERO; 256])), "sigma of four holders");
    for i in 0..3 {
        assert!(!made(&|p| p.sigma[i].truncate(255)), "sigma {i} short");
        assert!(!made(&|p| p.sigma[i].push(F11::ZERO)), "sigma {i} long");
        assert!(!made(&|p| p.sigma[i][0].0[0] = Q), "sigma {i} at q in its first place");
        assert!(!made(&|p| p.sigma[i][255].0[10] = Q), "sigma {i} at q in its last place");
    }
    assert!(!made(&|p| p.holders.truncate(2)), "keys of two holders");
    assert!(!made(&|p| p.holders.push([0; 32])), "keys of four holders");
    assert!(!made(&|p| p.helpers.truncate(6)), "keys of six helpers");
    assert!(!made(&|p| p.helpers.push([0; 32])), "keys of eight helpers");
    assert!(made(&|_| {}));
    assert!(made(&|p| {
        p.s1[N1 - 1] = Q - 1;
        p.k[V_LEN - 1].0[10] = Q - 1;
        p.sigma[2][255].0[10] = Q - 1;
    }));
}

// The same for a helper's key.
#[test]
fn a_helpers_key_out_of_range_is_refused() {
    let dealt = deal(apart(1), "helper key");
    type Keys = Vec<[u8; 32]>;
    type Change<'a> = dyn Fn(&mut Vec<Vec<F11>>, &mut Keys, &mut Keys) + 'a;
    let made = |me: usize, change: &Change| {
        let key = dealt.helper(6);
        let (mut k, mut holders, mut peers) =
            (key.k().to_vec(), key.holders().to_vec(), key.peers().to_vec());
        change(&mut k, &mut holders, &mut peers);
        HelperKey::from_parts(&dealt.public, me, k, holders, peers).is_some()
    };
    assert!(!made(7, &|_, _, _| {}), "helper 7 of 7");
    assert!(!made(6, &|k, _, _| k.truncate(2)), "points for two holders");
    assert!(!made(6, &|k, _, _| k.push(vec![F11::ZERO; V_LEN])), "points for four holders");
    for i in 0..3 {
        assert!(!made(6, &|k, _, _| k[i].truncate(V_LEN - 1)), "points for holder {i} short");
        assert!(!made(6, &|k, _, _| k[i].push(F11::ZERO)), "points for holder {i} long");
        assert!(!made(6, &|k, _, _| k[i][V_LEN - 1].0[10] = Q), "a point for holder {i} at q");
    }
    assert!(!made(6, &|_, holders, _| holders.truncate(2)), "keys of two holders");
    assert!(!made(6, &|_, holders, _| holders.push([0; 32])), "keys of four holders");
    assert!(!made(6, &|_, _, peers| peers.truncate(6)), "keys of six helpers");
    assert!(!made(6, &|_, _, peers| peers.push([0; 32])), "keys of eight helpers");
    assert!(made(6, &|_, _, _| {}));
    assert!(made(6, &|k, _, _| k[2][V_LEN - 1].0[10] = Q - 1));
}

// The public data takes only shapes that the proof covers. Each refusal differs in one count from a shape that passes.
// The shape is holders, threshold, helpers, corrupt helpers, lanes and level.
#[test]
fn public_data_out_of_range_is_refused() {
    let t = vec![Q - 1; N2];
    let made = |t: &[u32], shape: [usize; 6]| Public::new(&[1; 32], t, &[2; 64], shape).is_some();
    let pairs = [
        ([3, 0, 7, 1, 1, 1], [3, 1, 7, 1, 1, 1], "no signer"),
        ([3, 4, 7, 1, 1, 1], [3, 3, 7, 1, 1, 1], "T above N"),
        ([1025, 2, 7, 1, 1, 1], [1024, 2, 7, 1, 1, 1], "holders"),
        ([3, 2, 129, 1, 1, 1], [3, 2, 128, 1, 1, 1], "helpers"),
        ([3, 2, 7, 1, 1, 6], [3, 2, 7, 1, 1, 5], "a level that no hand-off meets"),
        ([7, 3, 7, 2, 2, 3], [7, 3, 7, 2, 2, 2], "the same with two lanes"),
        ([3, 2, 7, 1, 1, usize::MAX], [3, 2, 7, 1, 1, 1], "a level whose sum wraps"),
        ([3, 2, 7, 1, 0, 1], [3, 2, 7, 1, 1, 1], "no lane"),
        ([3, 2, 9, 1, 3, 3], [3, 2, 9, 1, 2, 3], "lanes above h + 1"),
        ([3, 2, 6, 2, 2, 2], [3, 2, 7, 2, 2, 2], "too few helpers for products"),
        ([3, 2, 7, 1, 2, 1], [3, 2, 7, 1, 2, 2], "a level below the lanes"),
        ([3, 2, 7, usize::MAX / 2 + 1, 1, 1], [3, 2, 7, 3, 1, 1], "a count whose double wraps to zero"),
    ];
    for (refused, passes, what) in pairs {
        assert!(!made(&t, refused), "{what}");
        assert!(made(&t, passes), "the twin of {what}");
    }
    let shape = [3, 2, 7, 1, 1, 1];
    assert!(!made(&t[1..], shape), "t short");
    assert!(!made(&[&t[..], &[0]].concat(), shape), "t long");
    assert!(!made(&[&[Q], &t[1..]].concat(), shape), "t at q in its first place");
    assert!(!made(&[&t[1..], &[Q]].concat(), shape), "t at q in its last place");
}
