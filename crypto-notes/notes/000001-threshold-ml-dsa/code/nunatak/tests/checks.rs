//! Checks of the engine that a test must reach on their own: each test makes one input for the check under test and
//! asserts its abort, beside a twin that passes. Some inputs fail a second check too, as two bad plans do.
#[path = "common/handing.rs"]
mod handing;
#[path = "common/links.rs"]
mod links;

use harness::seed::Seeds;
use mldsa::{Matrix, Set};
use nunatak::engine::{self, Keys, Lie, OldNonce, Plan, Signer};
use nunatak::hash::{self, Key, Sid};
use nunatak::params::LEVELS;
use nunatak::{Abort, Roles};

/// A party's key material for the engine, with random pair keys and zero pieces.
struct Party {
    number: usize,
    pair: [Key; 3],
    s1: [Vec<u32>; 3],
    s2: [Vec<u32>; 3],
    a: Matrix,
    tr: [u8; 64],
}

impl Party {
    fn keys(&self) -> Keys<'_> {
        Keys { party: self.number, pair: &self.pair, s1: &self.s1, s2: &self.s2, a: &self.a, tr: &self.tr }
    }
}

fn parties(seeds: Seeds) -> Vec<Party> {
    let keys: [Key; 3] = [seeds.get("pair", 0, 0), seeds.get("pair", 1, 0), seeds.get("pair", 2, 0)];
    let rho: [u8; 32] = seeds.get("rho", 0, 0);
    let tr: [u8; 64] = seeds.get("tr", 0, 0);
    (0..3)
        .map(|i| {
            let mut pair = keys;
            pair[i] = [0; 32];
            Party {
                number: i,
                pair,
                s1: [vec![0; 1280], vec![0; 1280], vec![0; 1280]],
                s2: [vec![0; 1536], vec![0; 1536], vec![0; 1536]],
                a: mldsa::sample::expand_a(Set::MlDsa65, &rho),
                tr,
            }
        })
        .collect()
}

fn plan() -> Plan {
    Plan { roles: Roles::new(1, 2, 0).unwrap(), fresh: 1, old: Vec::new(), attempts: vec![0, 0] }
}

/// A request with both signers' tags, as E1 sends it to the dealer.
fn tagged(all: &[Party], plan: &Plan, rq: &[u8]) -> Vec<u8> {
    let (roles, sid) = (plan.roles, hash::sid(rq));
    let one = engine::request_tag(&all[roles.first].pair[roles.a()], &sid, true);
    let two = engine::request_tag(&all[roles.second].pair[roles.b()], &sid, false);
    [rq, &one[..], &two[..]].concat()
}

/// XORs bytes with the pad of a key, a name, a label and a number, as the engine pads.
fn xor(key: &Key, sid: &Sid, label: &[u8], number: u32, bytes: &mut [u8]) {
    let mut p = vec![0u8; bytes.len()];
    hash::stream(key, sid, label, number).squeeze(&mut p);
    for i in 0..bytes.len() {
        bytes[i] ^= p[i];
    }
}

/// The signers' exchange as the engine frames it. Each plain body ends with its MAC under the exchange key, over the
/// transcript and the body, and the whole is padded under the name of the transcript so far. The transcript opens
/// with the chain of digests from the dealer, and then holds each body. A signer holds the common key, so it can
/// frame a changed body under a good MAC.
struct Frame {
    common: Key,
    sid: Sid,
    transcript: Vec<u8>,
    counts: [u32; 2],
}

impl Frame {
    /// The frame of a batch, whose transcript opens with the chain of digests in E1's part from the dealer.
    fn new(common: Key, sid: Sid, ka: &Key, part: &[u8]) -> Frame {
        let mut plain = part[..part.len() - 32].to_vec();
        xor(ka, &sid, b"nunatak/dealer", 0, &mut plain);
        plain.truncate(64 * (LEVELS + 1));
        Frame { common, sid, transcript: plain, counts: [0, 0] }
    }

    /// Takes the pad and the MAC off a body that E1 (first) or E2 sent, and lets change alter the plain body. A
    /// changed body is framed again under a good MAC; an unchanged one goes on as it was sent.
    fn redo(&mut self, first: bool, body: &mut Vec<u8>, change: impl FnOnce(&mut Vec<u8>)) {
        let side = if first { "first" } else { "second" };
        let pad = format!("nunatak/pad-{side}");
        let (name, who) = (hash::pad_name(&self.sid, &self.transcript), !first as usize);
        let mut plain = body.clone();
        xor(&self.common, &name, pad.as_bytes(), self.counts[who], &mut plain);
        plain.truncate(plain.len() - 32);
        let sent = plain.clone();
        change(&mut plain);
        if plain != sent {
            let mut key = [0u8; 32];
            hash::stream(&self.common, &self.sid, b"nunatak/exchange-mac", 0).squeeze(&mut key);
            let data = [&self.transcript[..], &plain[..]].concat();
            let mac = hash::mac(&key, format!("nunatak/body-{side}").as_bytes(), &data);
            *body = [&plain[..], &mac[..]].concat();
            xor(&self.common, &name, pad.as_bytes(), self.counts[who], body);
        }
        self.counts[who] += 1;
        self.transcript.extend_from_slice(&plain);
    }
}

/// What a run of one batch gives: the first abort with the number of the exchange message it answered (0 is E1's
/// first body), or the two signers' states at the end.
type Run = Result<(Box<Signer>, Box<Signer>), (usize, Abort)>;

/// One batch between E1 and E2 on the dealer's honest reply, or on a lying one. change(k, body) may change the
/// plain body of exchange message k, without its MAC, which then goes under a good MAC as a corrupt signer would
/// send it; E1 sends the even messages and E2 the odd ones.
fn run(all: &[Party], lie: Lie, change: impl FnMut(usize, &mut Vec<u8>)) -> Run {
    run_to(all, lie, change, usize::MAX)
}

/// As run, but it stops with both states once message stop has been read.
fn run_to(all: &[Party], lie: Lie, mut change: impl FnMut(usize, &mut Vec<u8>), stop: usize) -> Run {
    let plan = plan();
    let (e1, e2, d) = (plan.roles.first, plan.roles.second, plan.roles.dealer);
    let (n1, n2) = ([1u8; 32], [2u8; 32]);
    let rq = engine::request(&all[e1].tr, &plan, &n1, &n2);
    let sid = hash::sid(&rq);
    let common = all[e1].pair[plan.roles.c()];
    let (one, two) =
        engine::dealer_lying(&all[d].keys(), &tagged(all, &plan, &rq), &lie).map_err(|e| (usize::MAX, e))?;
    let (mut s1, message) =
        engine::open_first(&all[e1].keys(), &rq, Vec::new(), &one, &two).map_err(|e| (usize::MAX - 1, e))?;
    let length = u32::from_le_bytes(message[..4].try_into().unwrap()) as usize;
    let (head, first) = message.split_at(4 + length);
    let mut body = first.to_vec();
    let mut frame = Frame::new(common, sid, &all[e1].pair[plan.roles.a()], &one);
    let mut redo = |k: usize, body: &mut Vec<u8>| frame.redo(k.is_multiple_of(2), body, |b| change(k, b));
    redo(0, &mut body);
    let (mut s2, reply) =
        engine::open_second(&all[e2].keys(), plan, &n1, &n2, Vec::new(), &[head, &body].concat())
            .map_err(|e| (0, e))?;
    let mut reply = reply;
    let mut k = 1;
    loop {
        if k > stop {
            return Ok((s1, s2));
        }
        redo(k, &mut reply);
        let next = s1.exchange(&reply).map_err(|e| (k, e))?;
        k += 1;
        let Some(mut next) = next else { break };
        redo(k, &mut next);
        if !s1.awaits_reply() {
            match s2.exchange(&next) {
                Ok(_) => break,
                Err(e) => return Err((k, e)),
            }
        }
        reply = s2.exchange(&next).map_err(|e| (k, e))?.ok_or((k, Abort::Order))?;
        k += 1;
    }
    Ok((s1, s2))
}

#[test]
fn an_honest_run_finishes_and_prepares_both_signers() {
    let all = parties(Seeds::Fixed("checks"));
    let (s1, s2) = run(&all, Lie::default(), |_, _| {}).unwrap();
    assert!(s1.prepared().is_ok() && s2.prepared().is_ok());
}

#[test]
fn plans_that_name_no_attempt_too_many_an_unused_nonce_or_a_missing_one_are_refused() {
    let roles = Roles::new(2, 0, 1).unwrap();
    let good = Plan { roles, fresh: 2, old: Vec::new(), attempts: vec![0, 1, 1] };
    assert_eq!(Plan::decode(&good.encode(), 0).map(|p| p.0), Some(good.clone()));
    let bad = [
        Plan { attempts: Vec::new(), ..good.clone() },
        Plan { fresh: 0, attempts: Vec::new(), ..good.clone() },
        Plan { attempts: vec![0; engine::MOST + 1], fresh: 1, ..good.clone() },
        Plan { fresh: engine::MOST + 1, attempts: (0..engine::MOST + 1).collect(), ..good.clone() },
        Plan { attempts: vec![1, 1], ..good.clone() },
        Plan { attempts: vec![0, 1, 2], ..good.clone() },
    ];
    for plan in bad {
        assert_eq!(Plan::decode(&plan.encode(), 0), None, "{plan:?}");
    }
    let old = OldNonce { sid: [3; 64], number: 7 };
    let named = Plan { roles, fresh: 0, old: vec![old], attempts: vec![0] };
    assert!(Plan::decode(&named.encode(), 0).is_some());
}

#[test]
fn a_request_under_another_key_with_another_label_or_a_trailing_byte_is_refused() {
    let tr = [9u8; 64];
    let rq = engine::request(&tr, &plan(), &[1; 32], &[2; 32]);
    assert!(engine::read_request(&tr, &rq).is_some());
    assert!(engine::read_request(&[8u8; 64], &rq).is_none());
    let mut label = rq.clone();
    label[3] ^= 1;
    assert!(engine::read_request(&tr, &label).is_none());
    assert!(engine::read_request(&tr, &[&rq[..], &[0]].concat()).is_none());
    let m0 = engine::begin(&plan(), &[1; 32]);
    assert!(engine::read_begin(&m0).is_ok());
    assert_eq!(engine::read_begin(&[&m0[..], &[0]].concat()).err(), Some(Abort::Malformed));
}

#[test]
fn each_role_is_refused_to_a_party_that_does_not_hold_it() {
    let all = parties(Seeds::Fixed("checks-roles"));
    let plan = plan();
    let (e1, e2, d) = (plan.roles.first, plan.roles.second, plan.roles.dealer);
    let rq = engine::request(&all[e1].tr, &plan, &[1; 32], &[2; 32]);
    assert_eq!(engine::dealer(&all[e1].keys(), &tagged(&all, &plan, &rq)).err(), Some(Abort::Order));
    let (one, two) = engine::dealer(&all[d].keys(), &tagged(&all, &plan, &rq)).unwrap();
    assert_eq!(engine::open_first(&all[e2].keys(), &rq, Vec::new(), &one, &two).err(), Some(Abort::Order));
    let (_, message) = engine::open_first(&all[e1].keys(), &rq, Vec::new(), &one, &two).unwrap();
    let got = engine::open_second(&all[e1].keys(), plan.clone(), &[1; 32], &[2; 32], Vec::new(), &message);
    assert_eq!(got.err(), Some(Abort::Order));
    assert!(engine::open_second(&all[e2].keys(), plan, &[1; 32], &[2; 32], Vec::new(), &message).is_ok());
}

/// This early state has no commitment side yet, which refuses too. The test on a state that has this side but
/// has not ended reaches the check alone.
#[test]
fn a_state_that_has_not_finished_prepares_nothing() {
    let all = parties(Seeds::Fixed("checks-early"));
    let plan = plan();
    let rq = engine::request(&all[plan.roles.first].tr, &plan, &[1; 32], &[2; 32]);
    let (one, two) = engine::dealer(&all[plan.roles.dealer].keys(), &tagged(&all, &plan, &rq)).unwrap();
    let (s1, _) = engine::open_first(&all[plan.roles.first].keys(), &rq, Vec::new(), &one, &two).unwrap();
    assert_eq!(s1.prepared().err(), Some(Abort::Order));
}

/// A change to one field of an exchange body: what it is, the message it changes, the change and the abort due.
type Case = (&'static str, usize, Box<dyn Fn(&mut Vec<u8>)>, Abort);

#[test]
fn each_field_of_an_exchange_body_is_checked_where_it_is_read() {
    let all = parties(Seeds::Fixed("checks-fields"));
    // E1's first body opens with the flag 1, the last coin of the dealer's proof (32 bytes) and its final values.
    let cases: Vec<Case> = vec![
        (
            "flag",
            0,
            Box::new(|b: &mut Vec<u8>| {
                b[0] = 0;
                b.drain(1..97);
            }),
            Abort::Malformed,
        ),
        ("last coin", 0, Box::new(|b: &mut Vec<u8>| b[5] ^= 1), Abort::Proof),
        ("E1's final value", 0, Box::new(|b: &mut Vec<u8>| b[40] ^= 1), Abort::Proof),
        ("E2's final value", 1, Box::new(|b: &mut Vec<u8>| b[40] ^= 1), Abort::Proof),
        ("a trailing byte", 0, Box::new(|b: &mut Vec<u8>| b.push(0)), Abort::Malformed),
        ("an end byte of 2", 1, Box::new(|b: &mut Vec<u8>| *b.last_mut().unwrap() = 2), Abort::Malformed),
        ("a count past the end of the body", 1, Box::new(|b: &mut Vec<u8>| b[97] = 200), Abort::Malformed),
        (
            "a coin before the openings",
            1,
            Box::new(|b: &mut Vec<u8>| {
                let at = b.len() - 3;
                b[at] = 1;
                b.splice(at + 1..at + 1, [0u8; 64]);
            }),
            Abort::Order,
        ),
        (
            "a level before its coin",
            1,
            Box::new(|b: &mut Vec<u8>| {
                let at = b.len() - 2;
                b[at] = 1;
            }),
            Abort::Order,
        ),
    ];
    for (what, at, change, want) in cases {
        let got = run(&all, Lie::default(), |k, b| {
            if k == at {
                change(b)
            }
        });
        assert_eq!(got.err().map(|e| e.1), Some(want), "{what}");
    }
}

#[test]
fn a_dealer_that_lies_is_refused_at_the_first_check_that_reads_the_lie() {
    let all = parties(Seeds::Fixed("checks-lies"));
    // A false final value of E1's proof reaches E2 with the dealer's part and stops at the end of that proof.
    let got = run(&all, Lie { first_final: true, ..Lie::default() }, |_, _| {}).err();
    assert!(matches!(got, Some((k, Abort::Proof)) if k > 0 && k < usize::MAX - 1), "{got:?}");
    // A false dealt bit changes E1's final values of the dealer's proof, which E2 refuses on reading E1's first
    // body. False digests open E1's transcript, which the MACs bind, so E2 refuses that body at its MAC.
    let lies = [
        (Lie { dealt: Some(3), ..Lie::default() }, Abort::Proof),
        (Lie { digest: Some(70), ..Lie::default() }, Abort::Mac),
    ];
    for (lie, abort) in lies {
        assert_eq!(run(&all, lie, |_, _| {}).err(), Some((0, abort)), "{lie:?}");
    }
}

#[test]
fn a_second_swap_in_a_later_body_is_malformed() {
    let all = parties(Seeds::Fixed("checks-swap"));
    let swap = std::cell::RefCell::new(Vec::new());
    let got = run(&all, Lie::default(), |k, b| {
        if k == 0 {
            *swap.borrow_mut() = b[1..97].to_vec();
        }
        if k == 2 {
            b[0] = 1;
            b.splice(1..1, swap.borrow().iter().copied());
        }
    });
    assert_eq!(got.err(), Some((2, Abort::Malformed)));
}

/// A stock secret key for s (1280 values of s1, then 1536 of s2), with pk and t0 that fit it, under a fixed rho.
fn secret_key(s: &[i32]) -> Vec<u8> {
    use mldsa::encode::{SecretParts, pk_encode, sk_encode};
    use mldsa::ring::{add, from_signed};
    use mldsa::{MAX_K, MAX_L};
    let set = Set::MlDsa65;
    let rho = [5u8; 32];
    let mut s1 = [[0; 256]; MAX_L];
    let mut s2 = [[0; 256]; MAX_K];
    for c in 0..1280 {
        s1[c / 256][c % 256] = from_signed(s[c]);
    }
    for c in 0..1536 {
        s2[c / 256][c % 256] = from_signed(s[1280 + c]);
    }
    let mut t = [[0; 256]; MAX_K];
    mldsa::sample::expand_a(set, &rho).times(&s1, &mut t);
    let (mut t1, mut t0) = ([[0; 256]; MAX_K], [[0; 256]; MAX_K]);
    for i in 0..1536 {
        let (high, low) = mldsa::round::power2round(add(t[i / 256][i % 256], s2[i / 256][i % 256]));
        t1[i / 256][i % 256] = high;
        t0[i / 256][i % 256] = from_signed(low);
    }
    let mut pk = vec![0; set.pk_len()];
    pk_encode(set, &rho, &t1, &mut pk);
    let parts = SecretParts { rho, key: [7; 32], tr: mldsa::hash::tr(&pk), s1, s2, t0 };
    let mut sk = vec![0; set.sk_len()];
    sk_encode(set, &parts, &mut sk);
    sk
}

#[test]
fn a_whole_secret_key_with_a_coefficient_outside_minus_four_to_four_is_refused_at_the_split() {
    let mut s = vec![0i32; 1280 + 1536];
    s[0] = 4;
    assert!(nunatak::keygen::split(&secret_key(&s), &[1; 32], &[vec![1], vec![2], vec![3]]).is_ok());
    // -5 encodes in four bits and decodes as itself, and pk, tr and t0 fit it, so only the range refuses it.
    s[0] = -5;
    assert_eq!(
        nunatak::keygen::split(&secret_key(&s), &[1; 32], &[vec![1], vec![2], vec![3]]).err(),
        Some(Abort::Malformed)
    );
}

#[test]
fn import_refuses_a_dealt_value_of_q_or_more() {
    use nunatak::keygen::{self, Listed, S2_LEN};
    let mut s = vec![0i32; 1280 + 1536];
    s[3] = 2;
    let dealt = keygen::split(&secret_key(&s), &[1; 32], &[vec![1], vec![2], vec![3]]).unwrap();
    assert!(Listed::import(0, &dealt[0], &[vec![1], vec![2], vec![3]], &[2; 32], &[9; 32], 0).is_ok());
    // A value of the first piece that party 0 holds, small enough that it plus q still fits 23 bits, raised by q.
    let at = nunatak::params::PK_LEN + S2_LEN * 23 / 8;
    let get = |b: &[u8], i: usize| -> u32 {
        let (byte, bit) = (at + 23 * i / 8, 23 * i % 8);
        let w = u32::from_le_bytes([b[byte], b[byte + 1], b[byte + 2], b[byte + 3]]);
        (w >> bit) & ((1 << 23) - 1)
    };
    let i = (0..keygen::COEFFS).find(|&i| get(&dealt[0], i) < (1 << 23) - 8380417).expect("a small value");
    let mut raised = dealt[0].clone();
    let (byte, bit) = (at + 23 * i / 8, 23 * i % 8);
    let mut w = u32::from_le_bytes([raised[byte], raised[byte + 1], raised[byte + 2], raised[byte + 3]]);
    w += 8380417 << bit;
    raised[byte..byte + 4].copy_from_slice(&w.to_le_bytes());
    assert_eq!(get(&raised, i), get(&dealt[0], i) + 8380417);
    let raised = handing::closed(0, &raised);
    assert_eq!(
        Listed::import(0, &raised, &[vec![1], vec![2], vec![3]], &[2; 32], &[9; 32], 0).err(),
        Some(Abort::Malformed)
    );
}

#[test]
fn the_coordinator_relays_three_replies_and_no_other_number() {
    use nunatak::keygen::{self, Job};
    let replies: Vec<Vec<u8>> = (0..3).map(|from| vec![0; keygen::outbound(Job::Import, 0, from)]).collect();
    assert!(keygen::relay(Job::Import, 0, &replies).is_ok());
    let mut four = replies.clone();
    four.push(Vec::new());
    assert_eq!(keygen::relay(Job::Import, 0, &four).err(), Some(Abort::Malformed));
}

#[test]
fn a_state_that_has_its_commitment_side_but_has_not_ended_prepares_nothing() {
    let all = parties(Seeds::Fixed("checks-prepared"));
    for stop in [24, 30, 34] {
        let (s1, s2) = run_to(&all, Lie::default(), |_, _| {}, stop).unwrap();
        assert!(!s1.finished() && !s2.finished(), "message {stop}");
        assert_eq!(s1.prepared().err(), Some(Abort::Order), "message {stop}");
        assert_eq!(s2.prepared().err(), Some(Abort::Order), "message {stop}");
    }
}

/// The four rounds of an import, and the inputs of the last delivery.
fn import_rounds(dealt: &[zeroize::Zeroizing<Vec<u8>>; 3]) -> (Vec<links::Caller>, Vec<Vec<u8>>) {
    use nunatak::keygen::{Job, Listed};
    let on = links::Links::unsigned(Seeds::Fixed("checks"));
    let start = |i: usize| Listed::import(i, &dealt[i], &on.keys, &[i as u8; 32], &[9; 32], 0).unwrap();
    let mut states = links::Caller::all(&on, Job::Import, (0..3).map(start).collect());
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..4 {
        let mut replies = Vec::new();
        let mut next = Vec::new();
        for (i, state) in states.into_iter().enumerate() {
            let (state, reply) = state.round(&inputs[i]).unwrap();
            next.push(state);
            replies.push(reply);
        }
        inputs = links::relay(Job::Import, step, &replies).unwrap();
        states = next;
    }
    (states, inputs)
}

#[test]
fn an_import_takes_its_rounds_in_order() {
    use nunatak::keygen::{self, Listed};
    let mut s = vec![0i32; 1280 + 1536];
    s[9] = -3;
    let dealt = keygen::split(&secret_key(&s), &[1; 32], &[vec![1], vec![2], vec![3]]).unwrap();
    // Round 1 before round 0, and a round after the last, are out of order.
    let early = Listed::import(0, &dealt[0], &[vec![1], vec![2], vec![3]], &[0; 32], &[9; 32], 0).unwrap();
    assert_eq!(early.bind(&[]).err(), Some(Abort::Order));
    let (states, inputs) = import_rounds(&dealt);
    let mut states = states.into_iter();
    let first = states.next().unwrap();
    let (late, _) = import_rounds(&dealt);
    assert_eq!(late.into_iter().next().unwrap().round(&inputs[0]).err(), Some(Abort::Order));
    assert!(first.finish(&inputs[0]).is_ok());
}

/// Party 2 encapsulates to parties 0 and 1. A key with a value of q or more is refused at either place, beside a twin.
#[test]
fn round_1_refuses_a_false_encapsulation_key_at_each_place() {
    use nunatak::keygen::{self, Job, Listed};
    let (roles, keys) = (Roles::new(2, 0, 1).unwrap(), [vec![1], vec![2], vec![3]]);
    let start =
        |i: usize| Listed::new(i, roles, &keys, &[i as u8; 32], &[9; 32], 0).unwrap().round(&[]).unwrap();
    for (at, want) in [
        (None, None),
        (Some((0, 32 + 1568)), Some(Abort::Malformed)),
        (Some((1, 32)), Some(Abort::Malformed)),
    ] {
        let mut hello = [start(0).1, start(1).1, start(2).1];
        if let Some((from, at)) = at {
            hello[from][at..at + 2].fill(0xff);
        }
        let heard = keygen::relay(Job::Generate(roles), 0, &hello).unwrap().remove(2);
        assert_eq!(start(2).0.bind(&heard).err(), want);
    }
}

/// An attempt on a nonce that the plan lacks is refused wherever it stands, beside a twin.
#[test]
fn a_plan_with_an_attempt_on_no_nonce_is_not_valid() {
    let roles = Roles::new(2, 0, 1).unwrap();
    let plan = |attempts: Vec<usize>| Plan { roles, fresh: 1, old: Vec::new(), attempts };
    assert!(plan(vec![0, 0]).valid() && !plan(vec![1, 0]).valid() && !plan(vec![0, 1]).valid());
}
