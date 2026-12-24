//! A late read of the blocks that an honest member has freed. The allocator moves each block that grows. It keeps the
//! small blocks that steps of party 1 free in a list and clears none. It hands the last one of a size to the next plain
//! request of such a step, and new memory to a request for zeros or for growth. The list is read after the batch.
//! If growth took blocks from the list too, no key would stay.
#![allow(unsafe_code)]
use attacks_gyre::algebra::{inverse, key_from_nonce};
use attacks_gyre::desk::{Batch, Shown, Side, in_clear};
use attacks_gyre::field::{is_non_residue, roots};
use attacks_gyre::hash::{Digest, Seed, digest, pads};
use attacks_gyre::message::OF_GROUP;
use attacks_gyre::outcome::{dropped, line, under};
use attacks_gyre::poly::weights;
use attacks_gyre::switch::Switch;
use attacks_gyre::wire::put_parties;
use attacks_gyre::world::World;
use attacks_gyre::{Kind, Sharing};
use mldsa::ring::{add, mul, sub};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

thread_local! {
    static WATCHED: Cell<bool> = const { Cell::new(false) };
    static FREE: RefCell<Vec<(usize, usize)>> = const { RefCell::new(Vec::new()) };
}

struct Lists;

/// The bytes of a small block, rounded up to a multiple of 16.
fn small(layout: Layout) -> Option<usize> {
    (layout.size() <= 1024 && layout.align() <= 16).then(|| layout.size().next_multiple_of(16))
}

/// Runs the call on the list of free blocks of party 1, if a step of that party is under way.
fn listed<T>(call: impl FnOnce(&mut Vec<(usize, usize)>) -> T) -> Option<T> {
    (WATCHED.try_with(|w| w.replace(false)) == Ok(true)).then(|| {
        let out = FREE.with_borrow_mut(call);
        WATCHED.set(true);
        out
    })
}

unsafe impl GlobalAlloc for Lists {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let last = |size| listed(|free| Some(free.remove(free.iter().rposition(|block| block.1 == size)?).0));
        match small(layout).and_then(last).flatten() {
            Some(address) => address as *mut u8,
            None => unsafe { self.alloc_zeroed(layout) },
        }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(rounded(layout)) }
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if small(layout).and_then(|size| listed(|free| free.push((p as usize, size)))).is_none() {
            unsafe { System.dealloc(p, rounded(layout)) }
        }
    }

    unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the new layout keeps the alignment, and both blocks are live while the bytes move.
        let q = unsafe { self.alloc_zeroed(Layout::from_size_align_unchecked(size, layout.align())) };
        if !q.is_null() {
            unsafe { std::ptr::copy_nonoverlapping(p, q, layout.size().min(size)) };
            unsafe { self.dealloc(p, layout) };
        }
        q
    }
}

/// The layout under which the system holds a block.
fn rounded(layout: Layout) -> Layout {
    small(layout).map_or(layout, |size| Layout::from_size_align(size, 16).unwrap())
}

/// What the free blocks of party 1 hold now.
fn read() -> Vec<Vec<u8>> {
    // SAFETY: a listed block is never given back to the system. Unset bytes are read too, outside Rust's rules.
    let bytes =
        |(p, size): (usize, usize)| unsafe { std::slice::from_raw_parts(p as *const u8, size) }.to_vec();
    FREE.take().into_iter().map(bytes).collect()
}

#[global_allocator]
static ALLOCATOR: Lists = Lists;

/// What the adversary holds at the end: the messages, what the corrupt parties held, and the freed blocks.
struct Held {
    world: World,
    sharing: Sharing,
    side: Side,
    shown: Shown,
    corrupt: Vec<Corrupt>,
    view: Digest,
    part: Vec<u32>,
    freed: Vec<Vec<u8>>,
}

struct Corrupt {
    party: u32,
    pad: Seed,
    tape: Vec<u32>,
}

/// One batch of all n parties, of which the last f are corrupt, and one response. Then all processes end, party 1
/// erases its share and its seeds, and its freed blocks are read.
fn late_read(t: usize, n: usize, f: usize) -> Held {
    let bad: Vec<_> = (n - f + 1..=n).map(|party| party as u32).collect();
    let (mut world, record, sharing) = World::keyed(t, n, f, &bad, "freed");
    world.watch(&record, 1, "read of freed blocks", |on| WATCHED.set(on));
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let mut processes = world.join_all(&record, &task);
    let batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    let group: Vec<_> = (1..=f as u32 + 1).chain(bad.clone()).collect();
    let mut side = Side::test(&mut world, &batch, &batch.shape.listed, &group, processes);
    let (view, part, mut corrupt) = (side.view, side.parts().remove(0).1, Vec::new());
    for party in bad {
        let member = world.inside(side.process(party));
        let tape = member.work.as_ref().unwrap().attempts[0].tape.0.clone();
        corrupt.push(Corrupt { party, pad: member.links.pad[0], tape });
    }
    side.lock(&mut world);
    let shown = side.sign(&mut world, b"", b"approved").unwrap();
    side.processes.clear();
    world.discard(&record, 1);
    Held { world, sharing, side, shown, corrupt, view, part, freed: read() }
}

fn keys(block: &[u8]) -> impl Iterator<Item = Seed> {
    block.as_chunks().0.iter().copied()
}

/// With the pad keys of its group, the first part of party 1 shows the squares of its points. The f corrupt points
/// and the opened square fix each sign.
fn keys_of_pads(t: usize, n: usize, f: usize) -> String {
    let held = late_read(t, n, f);
    let group: Vec<_> = (1..=f as u32 + 1).chain(held.corrupt.iter().map(|c| c.party)).collect();
    let (mut name, size) = (held.view.to_vec(), held.part.len());
    put_parties(&mut name, &group);
    let (name, scale) = (digest(OF_GROUP, &name), inverse(weights(&group, 0)[0]));
    let squares = |block: &[u8], count: usize| -> Vec<u32> {
        let honest = (2..).zip(keys(block).skip(1).take(f));
        let mut out = held.part[..count].to_vec();
        for (other, key) in honest.chain(held.corrupt.iter().map(|c| (c.party, c.pad))) {
            for (from, to, b) in (0..n).map(|b| (b * size / n, count.min((b + 1) * size / n), b as u32 + 1)) {
                let pad =
                    pads(&key, &held.side.batch.shape.session, 1, other, &name, b, to.saturating_sub(from));
                (from..to).for_each(|v| out[v] = sub(out[v], pad.0[v - from]));
            }
        }
        out.iter().map(|&v| mul(v, scale)).collect()
    };
    let fits =
        |block: &&Vec<u8>| block.len() >= 32 * (f + 1) && !squares(block, 40).into_iter().any(is_non_residue);
    let Some(block) = held.freed.iter().find(fits) else { return held.world.outcome("no key in the blocks") };
    let (count, opened) = (attacks_gyre::circuit::M_BITS, &held.side.sums[0]);
    let points: Vec<_> = [1].into_iter().chain(held.corrupt.iter().map(|c| c.party)).collect();
    let (root, w) = (roots(&squares(block, count), count), weights(&points, 0));
    let value = |i: usize| {
        let known = held.corrupt.iter().zip(&w[1..]).fold(0, |sum, (c, &w)| add(sum, mul(w, c.tape[i])));
        let plus = add(known, mul(w[0], root[i]));
        if mul(plus, plus) == opened[i] { plus } else { sub(known, mul(w[0], root[i])) }
    };
    let xi = in_clear(&held.side.batch.task, &(0..count).map(value).collect::<Vec<_>>(), &held.side.sums).xi;
    held.world
        .judge(&held.sharing.key, &key_from_nonce(&held.shown.responses, &xi.0, &held.shown.challenges[0].c))
}

#[test]
fn buffers_that_grow_leave_keys_from_five_members_on() {
    for (t, n, f) in [(4, 5, 1), (5, 7, 2)] {
        let name = format!("room-pairs, {t} of {n}");
        dropped("freed", &name, &[Switch::RoomPairs], "forgery", || keys_of_pads(t, n, f));
    }
    let four = under(&[(Switch::RoomPairs, 1)], || keys_of_pads(3, 4, 1));
    line("freed", "room-pairs, 3 of 4", &format!("dropped: {four}"));
}
