//! The memory that the state of a party takes after each round of key generation on the default shape, in MB: the
//! state itself and the heap that it holds. All parties are honest, and a line gives the largest of them.
//! Run: cargo run --release -p range-keys --example memory [-- N ...]
#![allow(unsafe_code)]
#[path = "../tests/common/mod.rs"]
mod common;
use harness::seed::Seeds;
use range_keys::coordinator::{Opened, lives, relay};
use range_keys::keygen::hello;
use range_keys::{Abort, Shape};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};

/// The bytes taken from the allocator and not yet freed, over all threads.
static LIVE: AtomicIsize = AtomicIsize::new(0);

struct Count;

// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        LIVE.fetch_add(layout.size() as isize, Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as isize, Relaxed);
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// One round, party by party on this thread. A call takes the old state and gives the new one with a reply, so the
/// change of the count, less the reply, is the change of what the party holds.
fn round<P, Q>(
    name: &str,
    heap: &mut [isize],
    states: Vec<P>,
    call: impl Fn(usize, P) -> Result<(Q, Vec<u8>), Abort>,
) -> (Vec<Q>, Vec<Vec<u8>>) {
    let (mut next, mut replies) = (Vec::with_capacity(heap.len()), Vec::with_capacity(heap.len()));
    for (i, state) in states.into_iter().enumerate() {
        let before = LIVE.load(Relaxed);
        let (state, reply) = call(i, state).expect("an honest round");
        heap[i] += LIVE.load(Relaxed) - before - reply.capacity() as isize;
        next.push(state);
        replies.push(reply);
    }
    println!("  {name:8} {:5.1}", (heap.iter().max().unwrap() + size_of::<Q>() as isize) as f64 / 1e6);
    (next, replies)
}

fn session(n: usize) {
    let c = common::committee(n, Seeds::Run(0));
    let (g, seeds, terms, heap) = (&c.group, c.seeds, common::terms(), &mut vec![0; n]);
    let shape = Shape::standard(g);
    let (lasting, rnd) = (|i| seeds.get::<32>("lasting", i, 0), |i, k| seeds.get::<32>("rnd", i, k));
    println!("N = {n}");
    let (p, m) =
        round("hello", heap, vec![(); n], |i, _| hello(g, i + 1, &seeds.get("hello", i, 0), &lasting(i)));
    let lives = lives(g, &m);
    let (p, m) = round("join", heap, p, |i, p| {
        p.join(g, &c.identities[i], shape, &terms, &lives, &seeds.get("join", i, 0), &lasting(i), &rnd(i, 0))
    });
    let (opened, asked) = Opened::new(g, shape, &terms, &lives, &m).unwrap();
    let (p, m) = round("deal", heap, p, |i, p| {
        p.deal(g, &asked[i], &seeds.get("deal", i, 0), &lasting(i), &rnd(i, 1))
    });
    let (checking, asked) = opened.check(g, m).unwrap();
    let (p, m) = round("check", heap, p, |i, p| p.check(g, &asked[i]));
    let (counted, asked) = checking.count(g, &m, &[], &seeds.get("salt", 0, 0)).unwrap();
    let (p, m) = round("echo", heap, p, |_, p| p.echo(g, &asked));
    let tags = relay(g, &m);
    let (p, m) = round("spares", heap, p, |i, p| p.spares(g, &tags[i]));
    let (planned, asked) = counted.plan(g, &m, &seeds.get("coordinator", 0, 0)).unwrap();
    let (p, m) = round("echo", heap, p, |_, p| p.echo(g, &asked));
    let tags = relay(g, &m);
    let (p, m) = round("open", heap, p, |i, p| p.open(g, &tags[i]));
    let (key, asked) = planned.open(g, &m, &seeds.get("coordinator", 0, 1)).unwrap();
    let (signers, m) = round("vouch", heap, p, |i, p| p.vouch(g, &c.identities[i], &asked, &rnd(i, 2)));
    key.card(g, &m).unwrap();
    println!("  a signer holds {} nonces", signers[0].nonces());
    // The running count must equal what the drop of a signer frees.
    for (signer, held) in signers.into_iter().zip(heap) {
        let before = LIVE.load(Relaxed);
        drop(signer);
        assert_eq!(before - LIVE.load(Relaxed), *held);
    }
}

fn main() {
    let named: Vec<usize> = std::env::args().filter_map(|word| word.parse().ok()).collect();
    if named.is_empty() { vec![25] } else { named }.into_iter().for_each(session);
}
