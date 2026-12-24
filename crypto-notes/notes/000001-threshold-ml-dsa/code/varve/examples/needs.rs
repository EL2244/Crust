//! The stack that the calls of the crate use, and the heap that one member holds for each row.
//! Run it in the three builds:
//!   cargo run --release -p varve --example needs
//!   cargo run -p varve --example needs -- stack
//!   cargo run --config profile.dev.opt-level=0 -p varve --example needs -- stack
#![allow(unsafe_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
#[path = "../../common/ct/tests/support/left.rs"]
mod left;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering::SeqCst};
use varve::{Identity, Member, Plan, Step, Table, certified};

static LIVE: AtomicIsize = AtomicIsize::new(0);
static PEAK: AtomicIsize = AtomicIsize::new(0);

/// Counts the bytes that are allocated and not yet freed, and their largest number.
struct Counter;
// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Counter {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let size = layout.size() as isize;
        PEAK.fetch_max(LIVE.fetch_add(size, SeqCst) + size, SeqCst);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as isize, SeqCst);
        unsafe { System.dealloc(block, layout) }
    }
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let more = size as isize - layout.size() as isize;
        PEAK.fetch_max(LIVE.fetch_add(more, SeqCst) + more, SeqCst);
        unsafe { System.realloc(block, layout, size) }
    }
}
#[global_allocator]
static COUNTER: Counter = Counter;

/// The value of a call and the depth of stack that it wrote.
fn deep<T: Send>(call: impl FnOnce() -> T + Send) -> (T, usize) {
    let (mut call, mut value) = (Some(call), None);
    let depth = left::left(|| value = Some(call.take().unwrap()())).depth;
    (value.unwrap(), depth)
}

/// One session, one call at a time. For each step that party 1 posts: the most bytes that it holds in the call, its
/// post included, and the bytes that it keeps after it. Then the deepest call of any party.
fn run(world: &World, late: &[u16], faults: &mut dyn Faults) -> (Vec<(Step, isize, isize)>, usize) {
    let (setup, n, mut meter) = (&world.setup, world.setup.n, Meter::new(world.setup.n));
    let (mut members, mut most, mut kept, mut steps) = (Vec::new(), 0, 0, Vec::new());
    for i in 0..n {
        let me = &world.identities[i];
        let (member, depth) = deep(|| Member::at(setup, me, i as u16 + 1, &world.fresh[i]).unwrap());
        most = most.max(depth);
        members.push(member);
    }
    let active: Vec<usize> = (0..n).filter(|&i| !late.contains(&(i as u16 + 1))).collect();
    let mut messages = vec![Vec::new(); active.len()];
    while members[0].posted().0 != Some(Step::Show) {
        let mut posts = Vec::new();
        for (&i, incoming) in active.iter().zip(&messages) {
            let member = &mut members[i];
            let ((post, peak, more), depth) = deep(|| {
                let before = LIVE.load(SeqCst);
                PEAK.store(before, SeqCst);
                let post = member.round(setup, &world.identities[i], incoming).unwrap();
                let more = LIVE.load(SeqCst) - before - post.capacity() as isize;
                (post, PEAK.load(SeqCst) - before, more)
            });
            most = most.max(depth);
            if i == 0 {
                steps.push((member.posted().0.unwrap(), kept + peak, kept + more));
                kept += more;
            }
            posts.push((i, member.posted().1, post));
        }
        messages = relay(&mut meter, world, faults, posts, &active);
    }
    world.lists.lock().unwrap().extend(members[0].joins().map(<[u8]>::to_vec));
    let (done, depth) = deep(|| members[0].finish(setup, &messages[0]).unwrap());
    most = most.max(depth);
    let (root, bytes) = (done.table.root(), done.table.to_bytes());
    let depth = deep(|| {
        assert!(certified(setup, &root, &done.proof));
        let table = Table::from_bytes(setup, &root, &bytes).unwrap();
        let (head, row) = (&table.head, &table.rows[0]);
        let voters: Vec<u16> = (1..=n as u16).rev().take(setup.t).rev().collect();
        let field = |&j: &u16| world.voter(j, &table).unwrap().field(setup, head, row, 1).unwrap();
        let fields: Vec<_> = voters.iter().map(field).collect();
        assert!(voters.iter().zip(&fields).all(|(&j, x)| row.check(setup, head, 1, j, x).is_some()));
        row.open_seed(setup, head, 1, &voters, &fields).unwrap();
        world.of(1).sign(b"vote", b"notarize", &[1; 32]).unwrap();
    });
    (steps, most.max(depth.1))
}

fn plan(views: usize, keyed: bool) -> Plan {
    Plan { views, spare: 0, first: 1, every: 1, count: if keyed { views } else { 0 }, timely: false }
}

fn main() {
    // Party 7 is late, and party 2 gives party 6 a false point.
    let world = World::new(7, plan(8, true), Seeds::Fixed("needs"));
    let mut faults = With::edit(&[2], Step::Deal, |draft| {
        redeal(&world, &[1, 2, 3, 4, 5, 6], draft, |parts| bump(&mut parts[5][varve::ext::CAPSULE..], 0))
    });
    let made = deep(|| Identity::new(&[1; 32], &[2; 64]).is_some()).1;
    let depth = run(&world, &[7], &mut faults).1.max(made);
    println!("{}: the deepest call writes {} KiB of stack", std::env::consts::ARCH, depth.div_ceil(1024));
    assert!(depth <= if cfg!(debug_assertions) { 800 << 10 } else { 520 << 10 });
    if std::env::args().any(|word| word == "stack") {
        return;
    }
    // What 256 more rows add, so that the fixed parts of a session cancel.
    println!("bytes for each row at party 1, in units of N: step (most in the call, kept after it)");
    for (n, keyed, missing) in
        [(10, false, 0), (25, false, 0), (37, false, 0), (25, true, 0), (25, false, 1), (25, false, 8)]
    {
        let late: Vec<u16> = (0..missing).map(|k| n as u16 - k).collect();
        let steps =
            |views| run(&World::new(n, plan(views, keyed), Seeds::Fixed("needs")), &late, &mut Calm).0;
        let unit = |less: isize, more: isize| (more - less) as f64 / (256 * n) as f64;
        let cells: Vec<_> = (steps(256).into_iter().zip(steps(512)))
            .map(|(a, b)| format!("{:?} ({:.0}, {:.0})", a.0, unit(a.1, b.1), unit(a.2, b.2)))
            .collect();
        let kind = if keyed { "keyed" } else { "plain" };
        println!("N = {n}, {kind} rows, {missing} missing: {}", cells.join(", "));
    }
}
