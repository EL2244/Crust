//! What the short calls of a party leave on the stack: begin, join, approve, abandon and discard clear their frames,
//! and begin and join leave no copy of the caller's seed.
#![allow(unsafe_code)]
mod common;

use common::World;
use harness::Meter;
use harness::seed::Seeds;
use nunatak::Roles;
use std::hint::black_box;

const MARK: u8 = 0xA5;
/// The bytes of stack that are read, more than these calls use.
const DEPTH: usize = 256 << 10;

#[inline(never)]
fn fill() {
    black_box(&mut [MARK; 2 * DEPTH]);
}

/// Runs a call below some room, which the read of the stack takes for its own frames.
#[inline(never)]
fn below<T>(call: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn inner<T>(call: impl FnOnce() -> T) -> T {
        call()
    }
    let room = black_box([0u8; 1024]);
    let out = inner(call);
    black_box(&room);
    out
}

/// The dead frames below the caller, from the lowest byte up.
#[inline(never)]
fn dead(stack: &mut [u8]) {
    let here = 0u8;
    let top = black_box(&raw const here);
    for i in 0..DEPTH {
        // The mark has touched these addresses, and nothing lives there now.
        stack[i] = unsafe { top.wrapping_sub(DEPTH - i).read_volatile() };
    }
}

/// The value of a call on a stack filled with the mark, and what lies there after it.
fn after<T>(call: impl FnOnce() -> T) -> (T, Vec<u8>) {
    let mut stack = vec![0; DEPTH];
    fill();
    let out = below(call);
    dead(&mut stack);
    (out, stack)
}

/// Whether the call's lowest bytes are those of a wipe: above its return addresses, 1 KiB of zeros.
fn cleared(stack: &[u8]) -> bool {
    let low = stack.iter().position(|&b| b != MARK).unwrap();
    stack[low + 64..low + 64 + 1024].iter().all(|&b| b == 0)
}

fn holds(stack: &[u8], value: &[u8]) -> bool {
    stack.windows(16).any(|w| value.windows(16).any(|v| v == w))
}

fn run() {
    let r = Roles::new(2, 0, 1).unwrap();
    let mut world = World::import(Seeds::Fixed("wipe-stack"));
    world.batch(&mut Meter::new(3), r, 4).unwrap();
    let p = &mut world.parties;

    let seeds: Box<[[u8; 32]; 2]> = Box::new([0, 1].map(|i| Seeds::Fixed("wipe-stack").get("fresh", i, 0)));
    let plan = p[0].plan(r, 2);
    let (m0, stack) = after(|| p[0].begin(plan, &seeds[0], 10).unwrap());
    assert!(cleared(&stack) && !holds(&stack, &seeds[0]), "begin");
    let (n2, stack) = after(|| p[1].join(r, &m0, &seeds[1], 10).unwrap());
    assert!(cleared(&stack) && !holds(&stack, &seeds[1]), "join");

    // Both signers hold a session and a batch in work.
    let (mut approval, stack) = after(|| p[1].approve(r, b"", b"stack").unwrap());
    assert!(cleared(&stack), "approve");
    let start = p[0].sign(r, b"", b"stack", 2).unwrap();
    p[1].cosign(&mut approval, &start).unwrap();
    let rq = p[0].ask(&n2).unwrap();
    let reply = p[2].deal(r, &rq).unwrap();
    let body = p[0].dealt(&reply).unwrap();
    p[1].exchange(&body).unwrap();
    assert!(cleared(&after(|| p[0].abandon()).1), "abandon");
    assert!(cleared(&after(|| p[1].discard(r)).1), "discard");

    // The controls: a call with no wipe, and a seed that is copied to a frame.
    assert!(!cleared(&after(|| black_box(&mut [7u8; 4096]).fill(7)).1));
    assert!(holds(&after(|| black_box(&mut seeds[0].clone()).len()).1, &seeds[0]));
}

#[test]
fn short_calls_leave_nothing_on_the_stack() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}
