//! Secrets do not stay in freed memory. An allocator moves each block that grows and searches each block that is
//! freed for marks, 32 bytes of a secret each. A dealing, its output, a signing, a refused session and the end of the
//! parties free no block that holds one, and the controls show that a copy left behind is found. The marks cover stored
//! keys, pieces, salts, each plain message of a session, and the values that a party reads from one, with their sums.
//! The adder's working planes are found by their look. The stack is not searched here. The refused sessions need a
//! party that lies, so they run under the feature cheat alone.
mod common;
mod freed;

use common::{Approves, CALM, ENDS_NONCE, FAILS, SIGNS, STAMP, World, four_triples};
use freed::{FREED, Marks};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::{add, mul};
#[cfg(feature = "cheat")]
use nunatak_stateless::Abort;
use nunatak_stateless::adder::{Adder, Role, plan_of, slice};
use nunatak_stateless::coordinator::Coordinator;
use nunatak_stateless::keys::{self, Keys};
use nunatak_stateless::link::{Kind, Request, Session, decrypt, formatted, pack};
use nunatak_stateless::oracle::{self, RULES, derive, item_mask};
use nunatak_stateless::params::{MASK_LOW, Q};
#[cfg(feature = "cheat")]
use nunatak_stateless::party::Lie;
use nunatak_stateless::party::Party;
use nunatak_stateless::pieces::{Masks, Nonce, commit_piece, commit_xi, index, shift, times_a};
use nunatak_stateless::{reference, sign, tags};
use std::cell::RefCell;
use std::hint::black_box;
use std::rc::Rc;
use std::sync::atomic::Ordering::SeqCst;
use zeroize::Zeroize;

/// Marks on the stored secrets and on the lasting keys of tags.
fn mark_keys(marks: &mut Marks, keys: &[Keys; 4]) {
    for j in 0..4 {
        let holder = &keys[(j + 1) % 4];
        let stored: Vec<u8> = holder.pieces[j].iter().flat_map(|x| x.to_le_bytes()[..3].to_vec()).collect();
        marks.bytes(format!("piece {j}, stored"), &stored);
        marks.u32s(format!("piece {j}, s1"), &holder.pieces[j]);
        marks.u32s(format!("piece {j}, s2"), &holder.pieces[j][1280..]);
        marks.bytes(format!("seed {j}"), &holder.seeds[j]);
        marks.bytes(format!("cookie key {j}"), &keys[j].cookie[..]);
        for l in j + 1..4 {
            marks.bytes(format!("pair key {j} {l}"), &keys[j].pair[l]);
        }
    }
    for (prover, verifier) in [(1, 2), (2, 1)] {
        let (chi, masks) = oracle::lasting(&keys[0].seeds[prover], &keys[0].kd, RULES, verifier);
        marks.u32s(format!("chi of seed {prover}"), &chi);
        marks.u32s(format!("lasting masks of seed {prover}"), &masks[0]);
        marks.u32s(
            format!("key tags of party {prover}"),
            &keys[prover].key_tags[verifier as usize]
                [nunatak_stateless::keys::givers(prover, verifier as usize)[0]][0],
        );
    }
}

/// Marks on the stock key that the dealer makes and splits: its encoding, s1, s2 and A s1.
fn mark_stock_key(marks: &mut Marks, keys: &Keys, stock: &[u8; 32]) {
    let set = mldsa::Set::MlDsa65;
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, stock, &mut pk, &mut sk));
    let parts = mldsa::encode::sk_decode(set, &sk);
    let s1 = parts.s1[..5].concat();
    marks.bytes("the stock key's K".into(), &sk[32..64]);
    marks.bytes("s1, encoded".into(), &sk[128..160]);
    marks.u32s("s1".into(), &s1);
    marks.u32s("s2".into(), &parts.s2[0]);
    marks.u32s("A s1".into(), &times_a(&keys.public.a, &s1));
}

/// x + f y mod q on the first values.
fn with(x: &[u32], f: u32, y: &[u32]) -> Vec<u32> {
    (0..x.len().min(16)).map(|i| add(x[i], mul(f, y[i]))).collect()
}

/// The first session of a signing by the triple [0, 1, 2].
fn first_session(message: &[u8]) -> Session {
    Session { kind: Kind::Nonces, plan: 1, roles: [0, 1, 2], message: message.to_vec(), items: vec![(0, 0)] }
}

/// A message that attempt 0 of nonce 0 signs, so that the first two sessions compute what the marks hold.
fn short_message(keys: &[Keys; 4]) -> Vec<u8> {
    let passes = |m: &Vec<u8>| reference::verdict_in_clear(keys, &formatted(b"", m).unwrap(), 0, 0);
    (0..200).map(|i| format!("wipe {i}").into_bytes()).find(|m| passes(m) == Some((true, true))).unwrap()
}

/// Marks on what the triple [0, 1, 2] computes for the nonce and the attempt that sign a message.
fn mark_signing(marks: &mut Marks, keys: &[Keys; 4], message: &[u8]) {
    let (signature, nu, a) = reference::sign_in_clear(keys, message).unwrap();
    assert_eq!((nu, a), (0, 0));
    let (kd, mu) = (keys[0].kd, sign::mu(&keys[0].tr(), message));
    let c = mldsa::sample::challenge(mldsa::Set::MlDsa65, &signature[..48]);
    // The sums over the three pieces that each evaluator holds, psi' with the shift.
    let g = reference::rounding_in_clear(keys, message, nu).unwrap();
    let shifted = commit_xi(&shift(&keys[0].public.a, &g));
    let mut own = [vec![0; 16], vec![0; 16]];
    let mut own2 = [shifted.clone(), shifted];
    for j in 0..4 {
        let holder = &keys[(j + 1) % 4];
        let nonce = Nonce::expand(&holder.seeds[j], &kd, &mu, nu);
        let masks = Masks::expand(&holder.seeds[j], &kd, &mu, nu, a);
        let x: Vec<u64> = (0..1280).map(|i| nonce.x(i)).collect();
        let x2 = commit_piece(&holder.public.a, &nonce, &masks);
        let (xi, xi2) = (nonce.xi(), commit_xi(&x2));
        let (cs1, cs2) = sign::times_c(&c, &holder.pieces[j]);
        let i17: Vec<u32> = x.iter().map(|&v| index(v, 17)).collect();
        let i15: Vec<u32> = x2.iter().map(|&v| index(v, 15)).collect();
        let mask: Vec<u32> = masks.mask.iter().map(|&v| v as u32).collect();
        marks.u32s(format!("Y {j}"), &nonce.y);
        marks.u64s(format!("X {j}"), &x);
        marks.u64s(format!("X' {j}"), &x2);
        marks.u32s(format!("xi {j}"), &xi);
        marks.u32s(format!("xi {j}, polynomial 3"), &xi[768..]);
        marks.u32s(format!("xi' {j}"), &xi2);
        marks.u32s(format!("xi' {j}, polynomial 3"), &xi2[768..]);
        marks.u32s(format!("c s1 {j}"), &cs1);
        marks.u32s(format!("c s2 {j}"), &cs2);
        marks.u32s(format!("I_17 {j}"), &i17);
        marks.u32s(format!("I_15 {j}"), &i15);
        marks.u32s(format!("m {j}"), &mask);
        marks.u64s(format!("plane 9 of I_17 {j}"), &slice(&i17, 20)[9]);
        marks.u64s(format!("plane 0 of I_17 {j}"), &slice(&i17, 20)[0]);
        for e in [1, 2] {
            if j != e {
                own[e - 1] = with(&own[e - 1], 1, &with(&xi, 8, &cs1));
                own2[e - 1] = with(&own2[e - 1], 1, &with(&xi2, Q - 16, &cs2));
            }
        }
        // The pieces of the evaluators are shown to them in steps 6 to 8; those of D and of the fourth party never are.
        if j == 0 || j == 3 {
            marks.u32s(format!("psi {j}"), &with(&xi, 8, &cs1));
            marks.u32s(format!("psi' {j}"), &with(&xi2, Q - 16, &cs2));
        }
        // D's tag on the first polynomial of xi' of piece j, for the evaluator that shows it.
        if j == 1 || j == 2 {
            let seed = &keys[0].seeds[3 - j];
            let item = [0u32.to_le_bytes(), nu.to_le_bytes(), a.to_le_bytes()].concat();
            let chi = tags::lasting(seed, &kd, RULES, j).0;
            let k = item_mask(seed, &kd, &mu, &item, 5, j as u32);
            let tag = tags::poly_tag(&chi, 5, &xi2[..256]);
            marks.u32s(format!("mask of a tag for {j}"), &k);
            marks.u32s(format!("tag for {j}"), &with(&tag, 1, &k));
            // The same values as they stand in plain messages.
            let next = tags::poly_tag(&chi, 6, &xi2[256..512]);
            let both =
                [with(&tag, 1, &k), with(&next, 1, &item_mask(seed, &kd, &mu, &item, 6, j as u32))].concat();
            for (name, values, bits) in [
                ("tags for", both, 24),
                ("psi", with(&xi, 8, &cs1), 23),
                ("psi'", with(&xi2, Q - 16, &cs2), 23),
            ] {
                let mut packed = Vec::new();
                pack(&values, bits, &mut packed);
                marks.bytes(format!("plain {name} {j}"), &packed);
            }
        }
    }
    for e in [1, 2] {
        marks.u32s(format!("own psi of party {e}"), &own[e - 1]);
        marks.u32s(format!("own psi' of party {e}"), &own2[e - 1]);
    }
}

/// Marks on the values that the evaluators 1 and 2 show each other on an attempt, polynomial by polynomial, and on
/// the whole psi and psi'.
fn mark_shown(marks: &mut Marks, keys: &[Keys; 4], message: &[u8], nu: u32, a: u32) {
    let (kd, mu, matrix) = (keys[0].kd, sign::mu(&keys[0].tr(), message), &keys[0].public.a);
    let shifted = shift(matrix, &reference::rounding_in_clear(keys, message, nu).unwrap());
    let seed = |j: usize| &keys[(j + 1) % 4].seeds[j];
    let nonces = [0, 1, 2, 3].map(|j| Nonce::expand(seed(j), &kd, &mu, nu));
    let masks = [0, 1, 2, 3].map(|j| Masks::expand(seed(j), &kd, &mu, nu, a));
    let x2 = [0, 1, 2, 3].map(|j| commit_piece(matrix, &nonces[j], &masks[j]));
    let sum = |i: usize| x2.iter().map(|x| index(x[i], 15)).sum::<u32>() + index(shifted[i], 15) + 2;
    let w1: Vec<u8> = (0..1536).map(|i| (sum(i) >> 15 & 15) as u8).collect();
    let c = sign::challenge(&mu, &w1).1;
    let mut whole = [vec![0; 1280], commit_xi(&shifted)].concat();
    let mut polys = |name: String, values: &[u32]| {
        for p in 0..11 {
            marks.u32s(format!("{name} on ({nu}, {a}), polynomial {p}"), &values[256 * p..]);
        }
    };
    for j in 0..4 {
        let (cs1, cs2) = sign::times_c(&c, &keys[(j + 1) % 4].pieces[j]);
        let high = nonces[j].xi().into_iter().zip(cs1).map(|(x, y)| add(x, mul(8, y)));
        let low = commit_xi(&x2[j]).into_iter().zip(cs2).map(|(x, y)| add(x, mul(Q - 16, y)));
        let shown: Vec<u32> = high.chain(low).collect();
        whole = whole.iter().zip(&shown).map(|(&x, &y)| add(x, y)).collect();
        polys(format!("psi and psi' {j}"), &shown);
    }
    polys("the whole psi and psi'".into(), &whole);
    let dithers: Vec<u32> = nonces[1].dither.iter().map(|&u| u as u32).collect();
    let released: Vec<u32> = masks[1].mask.iter().map(|&m| (m - MASK_LOW) as u32).collect();
    marks.u32s(format!("released dithers on ({nu}, {a})"), &dithers);
    marks.u32s(format!("released masks on ({nu}, {a})"), &released);
}

/// Signs once, and sets marks on the salts of each session and along each plain message.
fn mark_messages(marks: &mut Marks, world: &mut World, keys: &[Keys; 4], message: &[u8]) {
    let seen = Rc::new(RefCell::new(Vec::new()));
    let (mut meter, log) = (Meter::new(4), seen.clone());
    meter.tamper(move |hop, m| {
        if !hop.from_party {
            log.borrow_mut().push((hop.party, m.clone()));
        }
        Some(m)
    });
    world.sign(&mut meter, b"", message, CALM, &[[0, 1, 2]]).unwrap();
    let mu = sign::mu(&keys[0].tr(), &formatted(b"", message).unwrap());
    let mut views = Vec::new();
    for (n, (to, bytes)) in seen.borrow().iter().enumerate() {
        match Request::decode(bytes).unwrap() {
            Request::Start(session, _) => {
                let first = session.first_view(&keys[0].kd, &mu);
                marks.bytes(format!("salt {n}"), &derive(&keys[1].pair[2], b"proof-salt", &first));
                marks.bytes(format!("D's salt {n}"), &derive(&keys[0].seeds[1], b"proof-salt", &first));
                views.push(first);
            }
            Request::Next(view, delivery) => {
                for (from, sent) in delivery.inbox.iter().enumerate() {
                    let Some(sent) = sent else { continue };
                    let open = |v| decrypt(&keys[*to].pair[from], v, from, *to, sent).ok();
                    let plain = views.iter().rev().find_map(open).unwrap();
                    let step = if plain.len() < 1024 { 32 } else { 128 };
                    for at in (0..plain.len().saturating_sub(31)).step_by(step) {
                        marks.bytes(format!("request {n}, from {from}, at {at}"), &plain[at..]);
                    }
                }
                views.push(view);
            }
            Request::Replay(..) => panic!("no replay is due"),
        }
    }
}

/// The three adders of a plan through all rounds and to their end. The caller wipes each message that it carries.
fn add_up(which: usize, values: &[Vec<u32>; 3]) {
    let plan = plan_of(which);
    let planes = |k: usize, held: bool| if held { slice(&values[k], plan.width()) } else { Vec::new() };
    let new = |role, [a, b, r]: [bool; 3]| {
        Adder::new(which, role, 8, [7; 32], [9; 32], planes(0, a), planes(1, b), planes(2, r))
    };
    let mut d = new(Role::Dealer, [true, true, false]);
    let mut e1 = new(Role::First, [true, false, true]);
    let mut e2 = new(Role::Second, [false, true, true]);
    d.deal_round(&[0; 64]);
    e1.deal_round(&[0; 64]);
    e2.receive(d.dealt());
    e2.deal_round(&[0; 64]);
    for e in 1..=plan.exchanges() {
        let view = [e as u8; 64];
        let mut sent = [d.open(e, &view), e1.open(e, &view), e2.open(e, &view)];
        d.deal_products(e);
        e1.deal_products(e);
        e2.receive(d.dealt());
        e2.deal_products(e);
        assert!(d.hear(e, &[]) && e1.hear(e, &sent[2]) && e2.hear(e, &sent[1]));
        sent.zeroize();
    }
    let mut top = [d.top(&[9; 64]), e1.top(&[9; 64]), e2.top(&[9; 64])];
    assert!(e1.hear_top(&top[2]) && e2.hear_top(&top[1]));
    let mut eta = [d.eta_of(0), d.eta_of(1), e1.eta_halves(), e2.eta_halves()];
    assert!(eta[0] == eta[2] && eta[1] == eta[3] && e1.output(&eta[1]) == e2.output(&eta[0]));
    top.zeroize();
    eta.zeroize();
}

// One test, since the marks are shared.
#[test]
fn no_freed_block_holds_a_secret() {
    let mut world = World::generate(Seeds::Run(61));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    let mut marks = Marks::new();
    mark_keys(&mut marks, &keys);
    // The controls: a copy that is dropped, and a vector that grows and is wiped at its last size alone.
    let (_, found) = marks.during(|| drop(black_box(keys[0].pieces[2].clone())));
    assert_eq!(found, ["piece 2, s1", "piece 2, s2"]);
    let (_, found) = marks.during(|| {
        let mut grown = keys[0].seeds[3].to_vec();
        grown.extend_from_slice(black_box(&[0; 100]));
        grown.zeroize();
    });
    assert_eq!(found, ["seed 3"]);

    // The dealing of the same key again, with its output kept.
    let seed: [u8; 32] = Seeds::Run(61).get("key", 0, 0);
    marks.bytes("the dealer's seed".into(), &derive(&seed, b"dealer", &[]));
    marks.bytes("the stock seed".into(), &derive(&seed, b"stock-key", &[]));
    mark_stock_key(&mut marks, &keys[0], &derive(&seed, b"stock-key", &[]));
    let (dealt, found) = marks.during(|| keys::generate(&seed).unwrap());
    assert_eq!(dealt.1.to_vec(), world.stored);
    assert!(found.is_empty(), "the dealing: {found:?}");
    // Encoded keys, which the caller drops with no wipe, beside a plain copy as the control.
    let (_, found) = marks.during(|| drop(black_box(dealt.1[0].to_vec())));
    assert!(found.contains(&"seed 3") && found.contains(&"cookie key 0"), "{found:?}");
    let (_, found) = marks.during(|| drop(black_box((dealt, keys[1].encode()))));
    assert!(found.is_empty(), "encoded keys: {found:?}");

    // A signing. Each party drops its session as its part ends, so that nothing is left to forget.
    let message = short_message(&keys);
    let approved = formatted(b"", &message).unwrap();
    mark_signing(&mut marks, &keys, &approved);
    let mut meter = Meter::new(4);
    let (signed, found) =
        marks.during(|| world.sign(&mut meter, b"", &message, CALM, &four_triples()).unwrap());
    assert_eq!(signed.1.failed_triples, 0);
    assert!(found.is_empty(), "a signing: {found:?}");
    let freed = FREED.load(SeqCst);
    marks.during(|| world.forget_all());
    assert_eq!(FREED.load(SeqCst), freed);
    // The control: a party in the middle of a session has something to forget, and wipes it.
    let start = Request::Start(first_session(&approved), Vec::new()).encode(&STAMP);
    assert!(world.parties[1].answer_on(&start, &approved).is_ok());
    let (_, found) = marks.during(|| world.forget_all());
    assert!(FREED.load(SeqCst) > freed);
    assert!(found.is_empty(), "a session dropped: {found:?}");

    // A coordinator on the heap wipes the fresh bytes of its stamps when it ends.
    let fresh: [u8; 32] = Seeds::Run(61).get("stamps", 0, 99);
    marks.bytes("the fresh bytes of stamps".into(), &fresh);
    let c = Coordinator::new(&world.pk, world.kd, b"", &message, &fresh, 1, 1, 0, 2, four_triples()).unwrap();
    let (_, found) = marks.during(|| drop(black_box(Box::new(c))));
    assert!(found.is_empty(), "a coordinator: {found:?}");

    // Sessions that an honest evaluator refuses, at the verdicts on the proofs and in steps 7, 8 and 9, each followed
    // by the end of all four parties.
    world.passes = Some(1);
    #[cfg(feature = "cheat")]
    for (liar, kind, role, round, to, at, reason) in [
        (2, Kind::Nonces, Role::Second, 1, 1, 3, Abort::Proof),
        (2, Kind::Attempts, Role::Second, 7, 1, 100, Abort::Tag),
        (1, Kind::Attempts, Role::First, 8, 2, 5300, Abort::Tag),
        (2, Kind::Attempts, Role::Second, 9, 1, 100, Abort::Tag),
    ] {
        world.parties = world.stored.iter().map(|keys| Party::decode(keys).unwrap()).collect();
        world.parties[liar].cheat(Lie::Flip { kind, role, round, to, at, bit: 0 });
        let (signed, found) = marks.during(|| {
            let signed = world.sign(&mut meter, b"", &message, CALM, &[[0, 1, 2]]).is_ok();
            drop(std::mem::take(&mut world.parties));
            signed
        });
        assert!(!signed);
        assert_eq!(world.refusals, [(to, reason)], "round {round}");
        assert!(found.is_empty(), "a refusal after round {round}: {found:?}");
    }

    // The end of four parties that nobody asked to lie.
    world.parties = world.stored.iter().map(|keys| Party::decode(keys).unwrap()).collect();
    let (_, found) = marks.during(|| drop(std::mem::take(&mut world.parties)));
    assert!(found.is_empty(), "the end of the parties: {found:?}");

    // The adder on each plan, after a control.
    let values = [1, 2, 3].map(|k| {
        let mut stream = oracle::prf(&[k; 32], b"values", &[]);
        let mut values = vec![0; 512];
        nunatak::draw::uniform(&mut stream, &mut values);
        values
    });
    assert_eq!(marks.drawn(|| drop(black_box(slice(&values[0], 1)))), 1);
    for which in 0..4 {
        assert_eq!(marks.drawn(|| add_up(which, &values)), 0, "plan {which}");
    }

    // A signing on which an attempt fails, a nonce fails and the next one signs.
    let message = world.message_with("wipe", &[(0, 0, FAILS), (0, 1, ENDS_NONCE), (1, 0, SIGNS)]);
    let approved = formatted(b"", &message).unwrap();
    let mut marks = Marks::new();
    world.parties = world.stored.iter().map(|keys| Party::decode(keys).unwrap()).collect();
    mark_messages(&mut marks, &mut world, &keys, &message);
    for (nu, a) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        mark_shown(&mut marks, &keys, &approved, nu, a);
    }
    let (_, found) = marks.during(|| world.sign(&mut meter, b"", &message, CALM, &[[0, 1, 2]]).unwrap());
    assert!(found.is_empty(), "a longer signing: {} marks, {:?}", found.len(), &found[..found.len().min(60)]);

    #[cfg(feature = "cheat")]
    refusals(&mut world, &marks, &message);
}

/// Refusals on the longer signing: messages cut short or too long, a value out of range, false tags and false claims.
#[cfg(feature = "cheat")]
fn refusals(world: &mut World, marks: &Marks, message: &[u8]) {
    let mut meter = Meter::new(4);
    let (n, t) = (Kind::Nonces, Kind::Attempts);
    let more = |kind, role, round, to| Lie::Append { kind, role, round, to, with: vec![0; 8] };
    let short = |kind, role, round, to| Lie::Replace { kind, role, round, to, with: vec![0; 40] };
    let flip = |kind, role, round, to, at| Lie::Flip { kind, role, round, to, at, bit: 0 };
    let write =
        |role, round, to, at, with: &[u8]| Lie::Write { kind: t, role, round, to, at, with: with.to_vec() };
    for (liar, lie, to, reason) in [
        (0, more(n, Role::Dealer, 1, 2), 2, Abort::Malformed),
        (2, more(n, Role::Second, 2, 1), 1, Abort::Malformed),
        (1, more(n, Role::First, 4, 2), 2, Abort::Malformed),
        (1, more(n, Role::First, 4, 0), 0, Abort::Malformed),
        (2, more(n, Role::Second, 4, 0), 0, Abort::Malformed),
        (0, more(n, Role::Dealer, 4, 2), 2, Abort::Malformed),
        (0, short(n, Role::Dealer, 4, 2), 2, Abort::Malformed),
        (2, short(t, Role::Second, 7, 1), 1, Abort::Malformed),
        (2, flip(n, Role::Second, 6, 1, 400), 1, Abort::Tag),
        (2, write(Role::Second, 7, 1, 4000, &[255; 8]), 1, Abort::Malformed),
        (1, flip(t, Role::First, 8, 2, 600), 2, Abort::Tag),
        (1, flip(t, Role::First, 8, 2, 5309), 2, Abort::Tag),
        (1, more(t, Role::First, 8, 2), 2, Abort::Malformed),
        (2, flip(t, Role::Second, 9, 1, 600), 1, Abort::Tag),
        (2, Lie::FalseRelease, 1, Abort::Claim),
        (2, Lie::FalseRefusal, 1, Abort::Claim),
        (1, Lie::FalsePass, 2, Abort::Claim),
    ] {
        world.parties = world.stored.iter().map(|keys| Party::decode(keys).unwrap()).collect();
        world.parties[liar].cheat(lie.clone());
        let (signed, found) = marks.during(|| {
            let signed = world.sign(&mut meter, b"", message, CALM, &[[0, 1, 2]]).is_ok();
            drop(std::mem::take(&mut world.parties));
            signed
        });
        assert!(!signed);
        assert_eq!(world.refusals, [(to, reason)], "{lie:?}");
        assert!(found.is_empty(), "{lie:?}: {} marks, {:?}", found.len(), &found[..found.len().min(60)]);
    }
}
