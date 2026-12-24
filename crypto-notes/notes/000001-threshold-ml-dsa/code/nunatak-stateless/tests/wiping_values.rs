//! More working values that do not stay in freed memory (tests/freed), beside those of tests/wiping.rs: dithers and
//! small masks, the lanes and unsent halves of the adder, the claims of a proof in key generation, partial sums of an
//! evaluator, its pair on the other's proof and the bytes of its key tags, the values of reference.rs, and what a
//! party holds when it refuses in the middle of a message.
mod common;
mod freed;

use common::{CALM, ENDS_NONCE, FAILS, SIGNS, Schedule, World};
use freed::Marks;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::{add, from_signed, mul, sub};
use nunatak_stateless::adder::{Adder, Rel, Role, plan_of, slice};
use nunatak_stateless::bytes::Code;
use nunatak_stateless::engine::{self, Product, Window};
use nunatak_stateless::extension::Fq16;
use nunatak_stateless::keygen::seeds::{Complaint, Item};
use nunatak_stateless::keys::{self, Keys};
use nunatak_stateless::link::{Reply, Request, decrypt, formatted, next_view, pack};
use nunatak_stateless::oracle::{RULES, coin_stream, item_mask, prf, view};
use nunatak_stateless::params::Q;
use nunatak_stateless::party::Party;
use nunatak_stateless::pieces::{Masks, Nonce, commit_piece, commit_xi, index, shift, times_a};
use nunatak_stateless::{Abort, check, reference, sign, tags};
use std::cell::RefCell;
use std::hint::black_box;
use std::rc::Rc;
use zeroize::Zeroize;

/// n values below q.
fn drawn(k: u8, n: usize) -> Vec<u32> {
    let mut values = vec![0; n];
    nunatak::draw::uniform(&mut prf(&[k; 32], b"values", &[]), &mut values);
    values
}

/// x + f y mod q.
fn with(x: &[u32], f: u32, y: &[u32]) -> Vec<u32> {
    x.iter().zip(y).map(|(&x, &y)| add(x, mul(f, y))).collect()
}

fn words(x: &[i32]) -> Vec<u32> {
    x.iter().map(|&v| v as u32).collect()
}

/// A value leaves no mark when it drops, and a plain copy of each marked part does.
fn drops<T>(value: T, parts: impl Fn(&T) -> Vec<Vec<u8>>) {
    let (mut marks, parts) = (Marks::new(), parts(&value));
    for (k, part) in parts.iter().enumerate() {
        marks.bytes(format!("part {k}"), part);
    }
    let (_, found) = marks.during(|| drop(black_box(value)));
    assert!(found.is_empty(), "{}: {found:?}", std::any::type_name::<T>());
    let count = parts.len();
    assert_eq!(marks.during(|| drop(black_box(parts))).1.len(), count, "the control");
}

/// Values that a caller of the modules can hold or ask for.
fn single_calls(keys: &[Keys; 4]) {
    let bytes = |x: &[i32]| x.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<u8>>();
    let piece = || {
        (Nonce::expand(&[1; 32], &[2; 64], &[3; 64], 0), Masks::expand(&[1; 32], &[2; 64], &[3; 64], 0, 0))
    };
    drops(piece().0, |n| vec![n.dither.clone()]);
    drops(piece().1, |m| vec![bytes(&m.mask2), m.dither2.clone()]);
    let plane = |k| slice(&drawn(k, 512), 1).remove(0);
    let rel = Rel { products: vec![1], factors: vec![plane(1)], linear: vec![plane(2)] };
    drops(check::lanes(&rel, 8), |l| vec![l.factors.clone(), l.linear.clone()]);
    let item = Item { to: 0, key_hash: [0; 64], ct: Vec::new(), masked: Vec::new() };
    let seed = std::array::from_fn(|i| i as u8 + 1);
    let complaint = Complaint { by: 0, accused: 1, header: None, forward: None, item, seed };
    drops(Box::new(complaint), |c| vec![c.seed.to_vec()]);

    // The dealer's adder ends with halves that it has not sent.
    let (mut marks, width) = (Marks::new(), plan_of(0).width());
    let (a, b) = (slice(&drawn(3, 512), width), slice(&drawn(4, 512), width));
    let mut dealer = Adder::new(0, Role::Dealer, 8, [7; 32], [9; 32], a, b, Vec::new());
    dealer.deal_round(&[0; 64]);
    assert_eq!(marks.drawn(|| drop(dealer)), 0, "halves that were not sent");

    // A proof on one product halves its claims (x, 0) and (y, 0) once, at the first challenge r.
    let window = [Window { segment: 0, lo: 0, hi: 1, parties: [0, 1, 2] }];
    let product = [Product { x: drawn(5, 1), y: drawn(6, 1), mask: drawn(7, 1), zero: drawn(8, 1) }];
    let gamma = Fq16::from_values(&drawn(9, 16));
    let prove = || engine::prove(&[[1; 32]; 4], 0, &[2; 64], &gamma, &window, &product);
    let (proof, mut start) = (prove(), Code::new().fixed(&[2; 64]).number(0));
    proof.nu.put(&mut start.bytes);
    let mut level = Code::new().fixed(&view(b"proof-start", &start.bytes));
    proof.rounds[..2].iter().for_each(|x| x.put(&mut level.bytes));
    let rest = Fq16::ONE.sub(&Fq16::draw(&mut coin_stream(&view(b"proof-level", &level.bytes))));
    let weight = gamma.scale(engine::lagrange(&[0, 1, 2], 0, 0));
    marks.u32s("the first factor".into(), &weight.scale(product[0].x[0]).mul(&rest).0);
    marks.u32s("the second factor".into(), &rest.scale(product[0].y[0]).0);
    let (_, found) = marks.during(prove);
    assert!(found.is_empty(), "claims: {found:?}");

    let (nonce, masks) = piece();
    let v: Vec<u32> = (0..1280).map(|i| sub(nonce.y[i], from_signed(masks.mask[i]))).collect();
    marks.u32s("Y - m".into(), &v);
    marks.u32s("A (Y - m)".into(), &times_a(&keys[0].public.a, &v));
    let (_, found) = marks.during(|| commit_piece(&keys[0].public.a, &nonce, &masks).zeroize());
    assert!(found.is_empty(), "a piece of a commitment: {found:?}");

    // A response whose last division is not exact.
    let mut psi: Vec<u32> = drawn(10, 1280).iter().map(|x| x & !7).collect();
    let respond = |psi: &[u32]| sign::response(psi, &[0; 1280], &[0; 5120], &[0; 5120]);
    marks.u32s("z".into(), &words(&respond(&psi).unwrap()));
    psi[1279] += 1;
    let (refused, found) = marks.during(|| respond(&psi));
    assert!(refused.is_none() && found.is_empty(), "a response: {found:?}");

    // A stock key whose tr is false.
    let set = mldsa::Set::MlDsa65;
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &[11; 32], &mut pk, &mut sk));
    marks.u32s("s1".into(), &mldsa::encode::sk_decode(set, &sk).s1[0]);
    sk[64] ^= 1;
    let (refused, found) = marks.during(|| keys::import(&sk, &[12; 32]).is_err());
    assert!(refused && found.is_empty(), "an import: {found:?}");
}

/// Marks on what the parties of the triple [0, 1, 2] and the definition in the clear form on attempt (nu, a).
fn mark_attempt(marks: &mut Marks, keys: &[Keys; 4], message: &[u8], nu: u32, a: u32) {
    let (kd, mu, matrix) = (keys[0].kd, sign::mu(&keys[0].tr(), message), &keys[0].public.a);
    let shifted = shift(matrix, &reference::rounding_in_clear(keys, message, nu).unwrap());
    let holder = |j: usize| &keys[(j + 1) % 4];
    let nonces = [0, 1, 2, 3].map(|j| Nonce::expand(&holder(j).seeds[j], &kd, &mu, nu));
    let masks = [0, 1, 2, 3].map(|j| Masks::expand(&holder(j).seeds[j], &kd, &mu, nu, a));
    let x2 = [0, 1, 2, 3].map(|j| commit_piece(matrix, &nonces[j], &masks[j]));
    let sum = |i: usize| x2.iter().map(|x| index(x[i], 15)).sum::<u32>() + index(shifted[i], 15) + 2;
    let w1: Vec<u8> = (0..1536).map(|i| (sum(i) >> 15 & 15) as u8).collect();
    let c = sign::challenge(&mu, &w1).1;
    let cs = [0, 1, 2, 3].map(|j| sign::times_c(&c, &holder(j).pieces[j]));
    let psi = [0, 1, 2, 3].map(|j| with(&nonces[j].xi(), 8, &cs[j].0));
    let psi2 = [0, 1, 2, 3].map(|j| with(&commit_xi(&x2[j]), Q - 16, &cs[j].1));
    let name = |what: &str| format!("{what} on ({nu}, {a})");

    // The values r, which the dealer must not learn.
    let r = |i: usize| (index(nonces[0].x(i), 17) + index(nonces[3].x(i), 17) + 1) % (1 << 20);
    let r2 = |i: usize| (index(x2[0][i], 15) + index(x2[3][i], 15) + index(shifted[i], 15) + 2) % (1 << 19);
    marks.u32s(name("r"), &(0..8).map(r).collect::<Vec<u32>>());
    marks.u32s(name("r'"), &(0..8).map(r2).collect::<Vec<u32>>());
    // The sums of an evaluator after each piece, and the whole sums, polynomial by polynomial.
    for lacks in [1, 2, 4] {
        let (mut own, mut own2) = (vec![0; 1280], commit_xi(&shifted));
        for j in (0..4).filter(|&j| j != lacks) {
            (own, own2) = (with(&own, 1, &psi[j]), with(&own2, 1, &psi2[j]));
            marks.u32s(name(&format!("psi' to piece {j}, without {lacks}")), &own2);
        }
        for (p, part) in own.chunks(256).chain(own2.chunks(256)).enumerate() {
            marks.u32s(name(&format!("polynomial {p} without {lacks}")), part);
        }
    }
    let all = |part: &dyn Fn(usize) -> Vec<u32>| (1..4).fold(part(0), |sum, j| with(&sum, 1, &part(j)));
    marks.u32s(name("xi"), &all(&|j| nonces[j].xi()));
    marks.u32s(name("xi'"), &with(&all(&|j| commit_xi(&x2[j])), 1, &commit_xi(&shifted)));
    marks.u32s(name("c s1"), &all(&|j| cs[j].0.clone()));
    marks.u32s(name("c s2"), &all(&|j| cs[j].1.clone()));
    marks.u32s(name("s"), &all(&|j| holder(j).pieces[j].clone()));
    for j in 0..4 {
        marks.bytes(name(&format!("u {j}")), &nonces[j].dither);
        marks.u32s(
            name(&format!("u {j}, in words")),
            &nonces[j].dither[..8].iter().map(|&u| u as u32).collect::<Vec<u32>>(),
        );
        marks.u32s(name(&format!("m {j}")), &words(&masks[j].mask));
        marks.u32s(name(&format!("xi {j}")), &nonces[j].xi());
        marks.u64s(name(&format!("X' {j}")), &x2[j]);
    }
    for j in [1, 2] {
        // D's first tag on piece j, and the polynomials of psi_j as they stand in a plain message.
        let seed = &keys[0].seeds[3 - j];
        let item = [0u32.to_le_bytes(), nu.to_le_bytes(), a.to_le_bytes()].concat();
        let tag = tags::poly_tag(&tags::lasting(seed, &kd, RULES, j).0, 5, &commit_xi(&x2[j])[..256]);
        marks.u32s(
            name(&format!("tag on {j}")),
            &with(&tag, 1, &item_mask(seed, &kd, &mu, &item, 5, j as u32)),
        );
        for (p, part) in psi[j].chunks(256).enumerate() {
            let mut packed = Vec::new();
            pack(&part[..16], 23, &mut packed);
            marks.bytes(name(&format!("plain psi {j}, polynomial {p}")), &packed);
        }
    }
}

/// D's plain message to E1 in round 4 of the first session.
fn dealers_message(world: &mut World, keys: &[Keys; 4], message: &[u8]) -> Vec<u8> {
    let seen = Rc::new(RefCell::new(Vec::new()));
    let (mut meter, log) = (Meter::new(4), seen.clone());
    meter.tamper(move |hop, m| {
        if !hop.from_party && hop.party == 1 {
            log.borrow_mut().push(Request::decode(&m).unwrap());
        }
        Some(m)
    });
    world.sign(&mut meter, b"", message, CALM, &[[0, 1, 2]]).unwrap();
    let mu = sign::mu(&keys[0].tr(), &formatted(b"", message).unwrap());
    let mut view = [0; 64];
    for (round, request) in seen.borrow().iter().enumerate() {
        match request {
            Request::Start(session, _) => view = session.first_view(&keys[0].kd, &mu),
            Request::Next(_, d) if round < 5 => view = next_view(&view, &d.slots),
            Request::Next(_, d) => {
                return decrypt(&keys[1].pair[0], &view, 0, 1, d.inbox[0].as_ref().unwrap()).unwrap();
            }
            Request::Replay(..) => panic!("no replay is due"),
        }
    }
    panic!("a session of six rounds")
}

/// A signing on new parties that ends in this refusal, followed by the end of the parties, frees no mark.
fn refused(
    world: &mut World,
    meter: &mut Meter,
    marks: &Marks,
    message: &[u8],
    s: Schedule,
    end: (usize, Abort),
) {
    let (signed, found) = marks.during(|| {
        let signed = world.sign(meter, b"", message, s, &[[0, 1, 2]]).is_ok();
        drop(std::mem::take(&mut world.parties));
        signed
    });
    assert!(!signed && world.refusals == [end], "{end:?}: {:?}", world.refusals);
    assert!(found.is_empty(), "{end:?}: {found:?}");
    world.parties = world.stored.iter().map(|keys| Party::decode(keys).unwrap()).collect();
}

// One test, since the marks are shared.
#[test]
fn no_freed_block_holds_a_working_value() {
    let mut world = World::generate(Seeds::Run(61));
    let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
    single_calls(&keys);

    // A signing on which an attempt fails, a nonce fails and the next one signs.
    let message = world.message_with("wipe", &[(0, 0, FAILS), (0, 1, ENDS_NONCE), (1, 0, SIGNS)]);
    let approved = formatted(b"", &message).unwrap();
    let mut marks = Marks::new();
    for (nu, a) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        mark_attempt(&mut marks, &keys, &approved, nu, a);
    }
    marks.bytes("D's message".into(), &dealers_message(&mut world, &keys, &message));
    let (_, found) = marks.during(|| reference::sign_in_clear(&keys, &approved).unwrap());
    assert!(found.is_empty(), "in the clear: {found:?}");
    let (_, found) =
        marks.during(|| world.sign(&mut Meter::new(4), b"", &message, CALM, &[[0, 1, 2]]).unwrap());
    assert!(found.is_empty(), "a signing: {found:?}");

    // E1 opens D's message, and then finds a false MAC on E2's.
    world.passes = Some(1);
    let mut meter = Meter::new(4);
    meter.tamper(|hop, m| {
        if !(hop.from_party && hop.party == 2 && hop.step == 4) {
            return Some(m);
        }
        let mut reply = Reply::decode(&m).unwrap();
        *reply.out[1].as_mut().unwrap().last_mut().unwrap() ^= 1;
        Some(reply.encode())
    });
    refused(&mut world, &mut meter, &marks, &message, CALM, (1, Abort::Link));
    #[cfg(feature = "cheat")]
    lies(&mut world, &marks, &message);
    #[cfg(feature = "cheat")]
    pairs(&mut world, &message);
    held_sets(&mut world, &message);
}

/// Under named pair keys an evaluator hashes the bytes of its set of key tags.
fn held_sets(world: &mut World, message: &[u8]) {
    let mut marks = Marks::new();
    for i in 0..4 {
        let mut keys = Keys::decode(&world.stored[i]).unwrap();
        keys.names = std::array::from_fn(|j| if j == i { [0; 64] } else { [1 << i | 1 << j; 64] });
        if i == 1 || i == 2 {
            let mut bytes = Vec::new();
            keys.key_tags[3 - i][0].iter().for_each(|t| tags::encode(t, &mut bytes));
            for at in [0, 64, 1024, bytes.len() - 32] {
                marks.bytes(format!("the set of {i} at {at}"), &bytes[at..]);
            }
        }
        world.parties[i] = Party::decode(&keys.encode()).unwrap();
    }
    let (signed, found) = marks.during(|| world.sign(&mut Meter::new(4), b"", message, CALM, &[[0, 1, 2]]));
    assert!(signed.is_ok() && found.is_empty(), "a set: {found:?}");
}

/// An evaluator's pair on the other's proof, read in one signing and sought in a second one.
#[cfg(feature = "cheat")]
fn pairs(world: &mut World, message: &[u8]) {
    use nunatak_stateless::coordinator::Status;
    let approved = formatted(b"", message).unwrap();
    let mut c = common::coordinator(&world.pk, world.kd, &approved, 1, 1, 0, 2, vec![[0, 1, 2]]).unwrap();
    let (mut marks, mut seen) = (Marks::new(), vec![[0; 64]]);
    while *c.status() == Status::Going {
        for (party, request) in c.requests() {
            let reply = world.parties[party].answer(&request, b"", message);
            if let Some(pair) = world.parties[party].held_pair()
                && !seen.contains(&pair)
            {
                marks.bytes(format!("v' {}", seen.len()), &pair[..32]);
                marks.bytes(format!("z' {}", seen.len()), &pair[32..]);
                seen.push(pair);
            }
            c.take(party, &request, reply);
        }
    }
    let (signed, found) = marks.during(|| world.sign(&mut Meter::new(4), b"", message, CALM, &[[0, 1, 2]]));
    assert!(seen.len() > 4 && signed.is_ok() && found.is_empty(), "a pair: {found:?}");
}

/// Refusals after a true first part of a message: D's second tag is out of range, the second entry of step 6 is false
/// or more bytes follow it, the entry of step 7 on the second nonce is false, and a released mask is out of range.
#[cfg(feature = "cheat")]
fn lies(world: &mut World, marks: &Marks, message: &[u8]) {
    use nunatak_stateless::{link::Kind::Attempts as kind, party::Lie};
    let two = Schedule { nonces: 2, ..CALM };
    let flip = |role, round, to, at| Lie::Flip { kind, role, round, to, at, bit: 0 };
    let write = |role, round, to, at| Lie::Write { kind, role, round, to, at, with: vec![255; 3] };
    let more = Lie::Append { kind, role: Role::Second, round: 7, to: 1, with: vec![0; 8] };
    for (liar, lie, s, end) in [
        (0, write(Role::Dealer, 4, 1, check::COINS_LEN + 32 + tags::TAG_BYTES), CALM, (1, Abort::Malformed)),
        (2, flip(Role::Second, 7, 1, 5000), CALM, (1, Abort::Tag)),
        (2, more, CALM, (1, Abort::Malformed)),
        (1, flip(Role::First, 8, 2, 13_200), two, (2, Abort::Tag)),
        (2, write(Role::Second, 9, 1, 4200), CALM, (1, Abort::Malformed)),
    ] {
        world.parties[liar].cheat(lie);
        refused(world, &mut Meter::new(4), marks, message, s, end);
    }
}
