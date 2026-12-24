//! The stack below a finished step of a party holds no packed key, seed, share or nonce, no opening or pad not yet
//! shown, and no padded image or response.
#![allow(unsafe_code)]
mod common;

use common::{World, terms};
use harness::seed::{Seeds, fixed};
use mldsa::ring::{challenge_times, lifted, ntt};
use nilas::challenge::{Challenge, key_hash, message_hash};
use nilas::commit::{
    DRAW_NONCE, DRAW_SHARE, NONCE, SHARE, SPIN, TURN, open_sum_bits, pad_bits, pad_mod_q, spins, turns,
};
use nilas::coordinator::Opening;
use nilas::draw::{self, Weights};
use nilas::hash::g;
use nilas::party::Offer;
use nilas::suite::SET;
use nilas::vector::{
    K, L, ShortK, ShortL, add_rotated, add_rotated_bits, dec_vector, enc_vector, get_response, get_vector,
    image, rotate_short,
};
use std::collections::HashSet;
use std::hint::black_box;

/// A sought value with all bits flipped, so that the search leaves no copy of it.
type Value = [u8; 16];
const DEPTH: usize = 1 << 20;

#[inline(never)]
fn paint(byte: u8) {
    black_box(&mut [byte; DEPTH + 8192]);
}

#[inline(never)]
fn run<T>(step: impl FnOnce() -> T) -> T {
    step()
}

/// The frames of the allocator and of `snap` fall on the room, and not on those of the step.
#[inline(never)]
fn below<T>(step: impl FnOnce() -> T) -> T {
    let room = [0u8; 4096];
    let out = run(step);
    black_box(&room);
    out
}

#[inline(never)]
fn boxed<T>(step: impl FnOnce() -> T) -> Box<T> {
    Box::new(below(step))
}

#[inline(never)]
fn snap(into: &mut [u8]) {
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    for (i, x) in into.iter_mut().enumerate() {
        *x = unsafe { ((top - DEPTH + i) as *const u8).read_volatile() };
    }
}

/// Runs a step on a painted stack. It gives the result and the dead stack.
#[inline(never)]
fn watch<T>(step: impl FnOnce() -> T) -> (T, Vec<u8>) {
    let mut stack = vec![0; DEPTH];
    paint(0xaa);
    let out = boxed(step);
    snap(&mut stack);
    assert_eq!(stack[0], 0xaa, "the step went below the search");
    (*out, stack)
}

fn holds(stack: &[u8], sought: &[Value]) -> bool {
    let sought: HashSet<_> = sought.iter().filter(|&&s| s != [255; 16]).collect();
    stack.windows(16).any(|w| sought.contains(&black_box(std::array::from_fn(|i| !w[i]))))
}

/// A step that leaves none of these values.
#[track_caller]
fn clean<T>(sought: &[Value], step: impl FnOnce() -> T) -> T {
    let (out, stack) = watch(step);
    assert!(!holds(&stack, sought));
    out
}

/// The same for a step with a wipe, which must reach 128 KiB down and below all frames of the step. The step also
/// leaves no part of its reply from place at on.
#[track_caller]
fn cleared<T>(sought: &[Value], at: usize, step: impl FnOnce() -> (T, Vec<u8>)) -> (T, Vec<u8>) {
    let (out, stack) = watch(step);
    let end = stack.iter().position(|&x| x != 0xaa).unwrap();
    assert!(DEPTH - end >= 128 << 10, "the wipe is too short");
    assert!(stack[end + 64..DEPTH - (28 << 10)].iter().all(|&x| x == 0), "the step went below its wipe");
    assert!(!holds(&stack, &[sought, &bytes(&out.1[at..])].concat()));
    out
}

/// Each four values in a row.
#[inline(never)]
fn words(v: &[[u32; 256]]) -> Vec<Value> {
    let four = |w: &[u32]| std::array::from_fn(|i| !w[i / 4].to_le_bytes()[i % 4]);
    v.iter().flat_map(|p| p.windows(4).map(four)).collect()
}

/// Pieces that begin at each fourth byte.
#[inline(never)]
fn bytes(bytes: &[u8]) -> Vec<Value> {
    bytes.windows(16).step_by(4).map(|w| std::array::from_fn(|i| !w[i])).collect()
}

/// Each polynomial as it is drawn, modulo q and as a transform.
fn forms(v: &[[i32; 256]]) -> Vec<Value> {
    let three = |p: &[i32; 256]| {
        let mut hat = lifted(p);
        ntt(&mut hat);
        words(&[p.map(|x| x as u32), lifted(p), hat])
    };
    v.iter().flat_map(three).collect()
}

/// The two parts that a stream gives from place at, with the pieces of the stream.
fn drawn(label: &[u8], input: &[u8], at: usize, u: [&Weights; 2]) -> (Vec<u8>, ShortL, ShortK, Vec<Value>) {
    let first = draw::length(u[0], L);
    let stream = g(label, input, at + first + draw::length(u[1], K));
    let (mut x1, mut x2) = ([[0; 256]; L], [[0; 256]; K]);
    draw::vector(&stream, at, u[0], &mut x1, L);
    draw::vector(&stream, at + first, u[1], &mut x2, K);
    let seen = [bytes(&stream), forms(&x1), forms(&x2)].concat();
    (stream, x1, x2, seen)
}

#[test]
fn no_step_leaves_a_secret_on_the_stack() {
    std::thread::Builder::new().stack_size(4 * DEPTH).spawn(steps).unwrap().join().unwrap();
}

fn steps() {
    // The vectors on the stack have fixed sizes, so one threshold stands for all.
    let world = World::new(SET, 2, 3, Seeds::Fixed("stack"));
    let (group, row, lid) = (&world.group, world.group.row(), &world.group.list().hash);
    let (seed, lasting): ([u8; 64], [u8; 64]) = (fixed("seed", 0), fixed("lasting", 0));
    let input = [&seed[..], &lasting, lid, &[1]].concat();
    let (share, s1, s2, drew) = drawn(&DRAW_SHARE, &input, 112, [&row.s1, &row.s2]);
    let (t, pad) = (image(&group.basis().a, &s1, &s2), pad_mod_q(&SHARE, lid, 1, &share[..48]).1);
    let mut body = pad;
    add_rotated(&mut body, &t, 0);
    let sought = [drew, bytes(&seed), bytes(&lasting), words(&t), words(&pad), words(&body)].concat();

    let (offer, own) = cleared(&sought, 64, || Offer::new(group, 1, &seed, &lasting).unwrap());
    assert_eq!(get_vector(&own, 64, 23), body, "the values sought are those of the run");
    let (other, sent) = Offer::new(group, 2, &[2; 64], &[0; 64]).unwrap();
    let (opening, request) = Opening::new(group, &[1, 2], &[own, sent], &[0; 32], &terms()).unwrap();
    let (kid, terms) = (*opening.kid(), terms());
    let turned = s1.map(|p| rotate_short(&p, turns(&TURN, &kid, 2)[0]));
    let sought = [sought, forms(&turned)].concat();
    let (opened, own) = cleared(&sought, 0, || offer.open(group, &request, &terms).unwrap());
    let (other, sent) = other.open(group, &request, &terms).unwrap();
    let (key, request) = opening.finish(group, &[own, sent]).unwrap();

    // The opening has left, so it, the pad and the public share are no longer secret.
    let kept = [forms(&s1), forms(&turned), bytes(&share[48..])].concat();
    let (mut signer, statement) = clean(&kept, || opened.finish(group, &request).unwrap());
    let mut other = other.finish(group, &request).unwrap().0;
    let (rnd, secret): ([u8; 32], _) =
        (fixed("rnd", 0), nilas::ext::keygen(SET, &world.seeds.get("identity", 0, 0)).unwrap().1);
    let signing = [bytes(&rnd), bytes(&secret[32..64]), bytes(&secret[128..])].concat();
    clean(&signing, || statement.vouch(group, &world.identities[0], &rnd).unwrap());

    let input = [&seed[..], &share[48..112], &kid, &[0; 4]].concat();
    let (stream, y1, y2, drew) = drawn(&DRAW_NONCE, &input, 48, [&row.y1, &row.y2]);
    let w = image(&group.basis().a, &y1, &y2);
    let (rounded, pad) = (enc_vector(&w, row.w_bits), pad_bits(&NONCE, &kid, 1, &stream[..48], row.w_bits).1);
    let mut body = pad;
    add_rotated_bits(&mut body, &rounded, 0, row.w_bits);
    let kept = [kept, forms(&y1)].concat();
    let images = [words(&w), words(&rounded), words(&pad), words(&body)].concat();
    let sought = [&kept[..], &drew, &bytes(&seed), &images].concat();
    let (nonce, own) = cleared(&sought, 64, || signer.commit(group, &seed).unwrap());
    assert_eq!(get_vector(&own, 64, row.w_bits), body, "the values sought are those of the run");
    let (second, sent) = other.commit(group, &seed).unwrap();
    let (session, reveal) = key.reveal(group, &[own, sent], &[0; 32], b"", b"m").unwrap();
    let (bound, own) = clean(&sought, || signer.reveal(group, nonce, &reveal, b"", b"m").unwrap());
    let sent = other.reveal(group, second, &reveal, b"", b"m").unwrap().1;
    let request = session.answer(group, &key, &[own, sent]).unwrap().1;

    let mu = message_hash(&key_hash(key.public_key()), b"", b"m").unwrap();
    let (digests, sum) = (&reveal[32..160], get_vector(&reveal, 160, row.w_bits));
    let spun = spins(&SPIN, &kid, &mu, &[0; 32], digests);
    let opened = open_sum_bits(&NONCE, &kid, &[1, 2], digests, &request, &spun, &sum, row.w_bits).unwrap();
    let c = Challenge::new(&dec_vector(&opened, row.w_bits), &group.basis().column, row.radius, &mu).c;
    let (cs, spun) = (turned.map(|p| challenge_times(&c, &p)), y1.map(|p| rotate_short(&p, spun[0])));
    let z: ShortL = std::array::from_fn(|i| std::array::from_fn(|j| cs[i][j] + spun[i][j]));
    let sought = [kept, forms(&cs), forms(&spun), forms(&z)].concat();
    let response = cleared(&sought, 0, || ((), signer.answer(group, bound, &request).unwrap())).1;
    assert_eq!(get_response(&response, row.z_bits), z, "the values sought are those of the run");

    // The control: a plain copy of a small part is found.
    let part: [i32; 8] = std::array::from_fn(|j| cs[L - 1][200 + j]);
    assert!(holds(&watch(|| black_box(&mut { part }).len()).1, &sought));
}
