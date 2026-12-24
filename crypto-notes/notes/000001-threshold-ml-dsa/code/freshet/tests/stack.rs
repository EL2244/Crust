//! What the calls on secrets leave on the stack. After each call the test reads the stack of its own thread through
//! /proc/self/mem.
#![cfg(target_os = "linux")]
mod common;
mod support;

use common::*;
use freshet::prepare::coordinator::{Checking, lives, relay};
use freshet::prepare::label;
use freshet::prepare::party::hello;
use freshet::stored;
use harness::seed::Seeds;
use std::cell::RefCell;
use std::collections::HashSet;
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use support::{group, kem_seed, shape};

/// Bytes of stack that the test reads, more than any call uses.
const DEPTH: usize = 1 << 20;

/// An address just below the frame of the caller.
#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    black_box(&raw const x) as usize
}

/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn call(f: &mut dyn FnMut()) {
    let room = [0u8; 1024];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// Fills the stack below the caller with a byte other than zero.
#[inline(never)]
fn fill() {
    black_box(&mut [0xa5u8; DEPTH + 4096]);
}

/// What f leaves on a filled stack, from the deepest byte that it wrote.
#[inline(never)]
fn left(f: &mut dyn FnMut()) -> Vec<u8> {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    fill();
    call(f);
    memory.read_exact_at(&mut stack, (here() - DEPTH) as u64).unwrap();
    let unused = stack.iter().take_while(|&&b| b == 0xa5).count();
    stack.split_off(unused)
}

/// The number of written bytes other than zero.
fn written(stack: &[u8]) -> usize {
    stack.iter().filter(|&&b| b != 0 && b != 0xa5).count()
}

/// Whether 12 bytes of the secrets, from a multiple of 12 on, lie on the stack.
fn holds(stack: &[u8], secrets: &[u8]) -> bool {
    let parts = secrets.as_chunks::<12>().0.iter().filter(|part| **part != [0; 12]);
    let parts: HashSet<_> = parts.collect();
    stack.array_windows::<12>().any(|w| parts.contains(w))
}

/// One step at each party, with what it leaves on the stack and the size of its first frames, which hold the room and
/// up to three copies of state and result.
fn each<P, T>(
    seen: &RefCell<Vec<(&'static str, Vec<u8>, usize)>>,
    name: &'static str,
    states: Vec<P>,
    step: impl Fn(usize, P) -> T,
) -> Vec<T> {
    let run = |(i, state): (usize, P)| {
        let (mut state, mut out) = (Some(state), None);
        let stack = left(&mut || out = state.take().map(|state| step(i + 1, state)));
        seen.borrow_mut().push((name, stack, 1536 + 3 * (size_of::<P>() + size_of::<T>())));
        out.unwrap()
    };
    states.into_iter().enumerate().map(run).collect()
}

fn words(values: &[u32]) -> Vec<u8> {
    values[..values.len() / 3 * 3].iter().flat_map(|x| x.to_ne_bytes()).collect()
}

fn session(n: usize) {
    let c = committee(n, Seeds::Fixed("stack"));
    let (g, shape, all, seen) = (&group(&c), &shape(2, 1, 1, 1), c.all(), &RefCell::new(Vec::new()));
    let seeds: Vec<Vec<[u8; 64]>> =
        all.iter().map(|&i| (0..10).map(|round| c.seeds.get("prepare", i, round)).collect()).collect();
    let lasting: Vec<[u8; 32]> = all.iter().map(|&i| c.seeds.get("lasting", i, 0)).collect();
    let (seed, lasting) = (|round: usize, i: usize| &seeds[i - 1][round], |i: usize| &lasting[i - 1]);
    let (p, hellos): (Vec<_>, Vec<_>) =
        each(seen, "hello", all.clone(), |i, _| hello(g, i, seed(1, i), lasting(i)).unwrap())
            .into_iter()
            .unzip();
    let listed = lives(g, &hellos);
    let sid = label::session(&g.name(), &listed, &shape.encode());
    let p = each(seen, "join", p, |i, p| p.join(g, shape, &listed, seed(2, i), lasting(i)).unwrap());
    let joins: Vec<_> = (1..).zip(&p).map(|(i, p)| [&p.1[..], &c.sign(i, &p.2)].concat()).collect();
    let (mut checking, requests) = Checking::new(g, shape, &listed, &joins).unwrap();
    let p = each(seen, "draw", p, |i, p| p.0.draw(g, &requests[i - 1], seed(3, i), lasting(i)).unwrap());
    let mut secrets = Vec::new();
    for (i, drawn) in (1..).zip(&p) {
        let once = label::once_seed(seed(1, i), lasting(i), g.name()[32..].try_into().unwrap(), i as u8);
        let rows = drawn.dealing.low.iter().map(|row| words(row));
        secrets.extend([&seeds[i - 1].concat()[..636], &lasting(i)[..24], &once[..24]].concat());
        secrets.extend(rows.flatten());
        for l in 1..=n {
            let points = drawn.dealing.points(g, i, l);
            secrets.extend(
                [words(&points.low), words(&points.high), kem_seed(&c, &sid, l, i)[..60].to_vec()].concat(),
            );
        }
    }
    let (p, deals): (Vec<_>, Vec<_>) = each(seen, "seal", p, |_, p| p.seal(g).unwrap()).into_iter().unzip();
    for (i, deal) in (1..).zip(&deals) {
        assert!(checking.take(g, i, &deal.front, &deal.back));
        for l in (1..=n).filter(|&l| l != i) {
            let key = kem::decapsulate(
                kem::Set::MlKem1024,
                &kem_seed(&c, &sid, l, i),
                &deal.parcels[l - 1][..1568],
            );
            let (key, i, l) = (key.unwrap(), i as u8, l as u8);
            let (link, sieve) = (label::link(&sid, i, l, &key), label::sieve(&sid, i, l, &key));
            secrets.extend([&key[..24], &link[66..90], &sieve[66..90]].concat());
        }
    }
    let mut p = p;
    for (i, deal) in (1..).zip(&deals) {
        let take = |l: usize, p: &mut freshet::prepare::party::Dealt| {
            p.take(g, i, &deal.front, &deal.parcels[l - 1])
        };
        each(seen, "take", p.iter_mut().collect(), take);
    }
    let p = each(seen, "check", p, |_, p| p.check());
    let (counted, request) = checking.count(g, &[4; 32]).unwrap();
    let dealers = counted.dealers().to_vec();
    let (p, echoes): (Vec<_>, Vec<_>) =
        each(seen, "echo", p, |_, p| p.0.echo(g, &request).unwrap()).into_iter().unzip();
    let tags = relay(g, &echoes);
    let p = each(seen, "spares", p, |i, p| p.spares(g, &tags[i - 1]).unwrap());
    each(seen, "show", p.iter().collect(), |_, p| p.0.show(g, &dealers).unwrap());
    let judging = counted.spares(g, &Vec::from_iter(p.iter().map(|p| p.1.clone())), &[6; 64]).unwrap();
    let examined = (0..n).map(|j| judging.examine(g, j)).collect();
    let (planned, request) = judging.plan(g, examined, &[7; 64]).unwrap();
    let columns: Vec<Vec<_>> = (0..n).map(|l| p.iter().map(|p| p.2[l].clone()).collect()).collect();
    let (p, echoes): (Vec<_>, Vec<_>) =
        each(seen, "plan", p, |_, p| p.0.echo(g, &request).unwrap()).into_iter().unzip();
    let tags = relay(g, &echoes);
    let (p, shares): (Vec<_>, Vec<_>) =
        each(seen, "open", p, |i, p| p.open(g, &tags[i - 1]).unwrap()).into_iter().unzip();
    let tabling = planned.open(g, &shares, &[8; 64]).ok().unwrap();
    let entries: Vec<_> = (0..tabling.nonces(g)).map(|v| tabling.entry(g, v, 1)).collect();
    let (table, request) = tabling.close(g, &entries).unwrap();
    let vouch = |i: usize, p: freshet::prepare::party::Opened| {
        p.vouch(g, &request, &columns[i - 1], seed(9, i), lasting(i)).unwrap()
    };
    let done = each(seen, "vouch", p, vouch);
    let kept = each(seen, "store", done.iter().collect(), |_, done| stored::seal(done));
    let mut held = each(seen, "load", all.clone(), |i, _| stored::load(&table, i, &kept[i - 1]).unwrap());
    let torn = |i: usize| [&kept[i - 1][..70], &[!kept[i - 1][70]], &kept[i - 1][71..]].concat();
    let torn: Vec<_> = all.iter().map(|&i| torn(i)).collect();
    each(seen, "load torn", all.clone(), |i, _| assert!(stored::load(&table, i, &torn[i - 1]).is_err()));
    for bytes in &kept {
        let shares = &bytes[97..97 + c.setting.share_len() * shape.keys()];
        let values = range_keys::wire::get_values(shares, g.width() * shape.keys()).unwrap();
        secrets.extend([&bytes[65..65 + (bytes.len() - 65) / 12 * 12], &words(&values)].concat());
    }
    let m = message(FIRST, b"block");
    let votes = each(seen, "notarize", held.iter_mut().collect(), |_, h| h.notarize(&table, &m).unwrap());
    let mut rows = freshet::Rows::new(&c.setting, &table.tab, &m);
    (1..).zip(&votes).for_each(|(i, vote)| rows.add(&c.setting, i, vote).unwrap());
    let (head, who) = rows.open(&c.setting, &all).unwrap();
    let body = |i: usize| freshet::notarization::statement(&table.tab, &votes[i - 1][..32], &m);
    let opened = open(&c, &m, &[head, c.list(&who, body)].concat());
    each(seen, "finalize", held.iter_mut().collect(), |_, h| h.finalize(&table, &m, &opened).unwrap());

    for (name, stack, first) in seen.take() {
        assert!(!holds(&stack, &secrets), "{name}");
        // Below the first frames lie zeros and the few bytes of the wipes' own calls. Three calls also verify
        // signatures or expand public keys, which leaves public values further down.
        let below = &stack[..stack.len().saturating_sub(first)];
        let near = match name {
            "draw" => 98304,
            "take" | "vouch" => 12288,
            _ => below.len(),
        };
        let far = below.len().saturating_sub(near);
        assert!(written(&below[far..]) <= 128, "{name}");
    }
    // The controls: with no wipe a key stays, and one verification leaves more than these counts allow.
    let key = left(&mut || _ = black_box(kem_seed(&c, &sid, 2, 1)));
    let signed = left(&mut || _ = black_box(c.members.verify(1, &m, &[0; freshet::SIG_LEN])));
    assert!(holds(&key, &secrets) && written(&signed[..signed.len() - 1536]) > 128);
}

#[test]
fn the_calls_on_secrets_overwrite_the_stack_below_them() {
    for n in [4, 13] {
        std::thread::Builder::new().stack_size(4 * DEPTH).spawn(move || session(n)).unwrap().join().unwrap();
    }
}
