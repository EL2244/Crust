//! An allocator that books each block to an owner, whichever thread frees it.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};

/// Who holds a block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    /// The driver, outside all calls of parties and of the coordinator.
    Driver,
    /// The coordinator.
    Coordinator,
    /// Public tables, of which the parties of one process share one copy.
    Tables,
    /// The party with this number on the meter, up to 252.
    Party(usize),
}

impl Owner {
    fn number(self) -> u8 {
        match self {
            Owner::Driver => 0,
            Owner::Coordinator => 1,
            Owner::Tables => 2,
            Owner::Party(i) => u8::try_from(3 + i).expect("at most 253 parties"),
        }
    }
}

/// The bytes held now, their peak, their peak at the ends of calls, and those held at the start.
#[repr(align(64))]
struct Count([AtomicIsize; 4]);

static COUNTS: [Count; 256] = [const { Count([const { AtomicIsize::new(0) }; 4]) }; 256];

thread_local! {
    static OWNER: Cell<u8> = const { Cell::new(0) };
}

fn book(owner: u8, bytes: isize) {
    let count = &COUNTS[owner as usize].0;
    let now = count[0].fetch_add(bytes, Relaxed) + bytes;
    if bytes >= 0 {
        count[1].fetch_max(now, Relaxed);
    }
}

fn current() -> u8 {
    OWNER.try_with(Cell::get).unwrap_or(0)
}

/// The room before a block, whose last byte names the owner, and the layout with this room.
fn wider(layout: Layout, size: usize) -> Option<(usize, Layout)> {
    let room = layout.align().max(8);
    Some((room, Layout::from_size_align(size.checked_add(room)?, layout.align()).ok()?))
}

/// Names the owner before a block that the system has just given, and books it.
unsafe fn stamp(start: *mut u8, room: usize, owner: u8, bytes: isize) -> *mut u8 {
    if start.is_null() {
        return start;
    }
    book(owner, bytes);
    unsafe {
        start.add(room - 1).write(owner);
        start.add(room)
    }
}

struct Booked;

// SAFETY: each block lies inside a block of the system's allocator, at a multiple of its alignment from the start, and
// each later call finds this start and the wider layout from the same layout.
unsafe impl GlobalAlloc for Booked {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some((room, all)) = wider(layout, layout.size()) else { return std::ptr::null_mut() };
        unsafe { stamp(System.alloc(all), room, current(), layout.size() as isize) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let Some((room, all)) = wider(layout, layout.size()) else { return std::ptr::null_mut() };
        unsafe { stamp(System.alloc_zeroed(all), room, current(), layout.size() as isize) }
    }

    /// A block that grows or shrinks in a call passes to the owner of this call.
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let (Some((room, old)), Some((_, new))) = (wider(layout, layout.size()), wider(layout, size)) else {
            return std::ptr::null_mut();
        };
        let (from, by) = (unsafe { block.sub(1).read() }, current());
        let start = unsafe { System.realloc(block.sub(room), old, new.size()) };
        if !start.is_null() {
            book(from, -(layout.size() as isize));
        }
        unsafe { stamp(start, room, if by == 0 { from } else { by }, size as isize) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let Some((room, all)) = wider(layout, layout.size()) else { return };
        book(unsafe { block.sub(1).read() }, -(layout.size() as isize));
        unsafe { System.dealloc(block.sub(room), all) }
    }
}

#[global_allocator]
static BOOKED: Booked = Booked;

/// Runs a call of this owner, which holds the message that it reads, of so many bytes, until the call ends.
pub fn call<T>(owner: Owner, reads: usize, work: impl FnOnce() -> T) -> T {
    let (me, outer) = (owner.number(), current());
    book(me, reads as isize);
    OWNER.set(me);
    let out = work();
    OWNER.set(outer);
    book(me, -(reads as isize));
    out
}

/// Passes a message to another owner, at whom it counts toward the peak from its next call on.
pub fn give(message: &mut Vec<u8>, to: Owner) {
    if message.capacity() > 0 {
        // SAFETY: a vector with room points to the start of a block of the allocator above, and is lent to this call alone.
        let from = unsafe { message.as_mut_ptr().sub(1).replace(to.number()) };
        book(from, -(message.capacity() as isize));
        COUNTS[to.number() as usize].0[0].fetch_add(message.capacity() as isize, Relaxed);
    }
}

/// Notes what an owner holds at the end of a call.
pub fn rest(owner: Owner) {
    let count = &COUNTS[owner.number() as usize].0;
    count[2].fetch_max(count[0].load(Relaxed), Relaxed);
}

/// Sets all peaks to what is held now.
pub fn start() {
    for Count(count) in &COUNTS {
        let now = count[0].load(Relaxed);
        count[1..].iter().for_each(|x| x.store(now, Relaxed));
    }
}

/// Bytes of one owner.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Heap {
    /// Held now.
    pub now: isize,
    /// The most since [start].
    pub peak: isize,
    /// The most between calls since [start].
    pub between: isize,
    /// Held at [start].
    pub before: isize,
}

/// The bytes of this owner.
pub fn of(owner: Owner) -> Heap {
    let [now, peak, between, before] = COUNTS[owner.number() as usize].0.each_ref().map(|x| x.load(Relaxed));
    Heap { now, peak, between, before }
}

/// For each figure the greatest among these parties.
pub fn fullest(parties: impl IntoIterator<Item = usize>) -> Heap {
    parties.into_iter().map(|i| of(Owner::Party(i))).fold(Heap::default(), |a, b| Heap {
        now: a.now.max(b.now),
        peak: a.peak.max(b.peak),
        between: a.between.max(b.between),
        before: a.before.max(b.before),
    })
}

impl std::fmt::Display for Heap {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let [peak, before, between, now] = [self.peak, self.before, self.between, self.now].map(mb);
        write!(f, "peak {peak:.1} MB (before {before:.1}, between calls {between:.1}, at the end {now:.1})")
    }
}

/// Bytes in MB.
pub fn mb(bytes: isize) -> f64 {
    bytes as f64 / 1e6
}
