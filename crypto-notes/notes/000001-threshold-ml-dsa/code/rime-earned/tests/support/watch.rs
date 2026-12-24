//! An allocator that copies nonzero freed blocks, a read of dead frames, and the search for secrets.
#![allow(dead_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static LARGEST: Cell<usize> = const { Cell::new(0) };
    static FREED: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// On a thread that asks, notes the largest request and copies nonzero freed blocks. A growing block moves.
struct Copies;
#[allow(unsafe_code)]
// SAFETY: calls pass their layout to System. Unset bytes of a block are read too, outside Rust's rules.
unsafe impl GlobalAlloc for Copies {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if ON.try_with(Cell::get) == Ok(true) {
            LARGEST.set(LARGEST.get().max(layout.size()));
        }
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            // After a panic the watch is still on when the thread ends, and the list may be gone.
            let bytes = if bytes.iter().any(|&b| b != 0) { bytes } else { &[] };
            if FREED.try_with(|freed| freed.borrow_mut().extend_from_slice(bytes)).is_ok() {
                ON.set(true);
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}
#[global_allocator]
static COPIES: Copies = Copies;

/// Runs a call, and gives its result, its largest request and the freed blocks that hold a nonzero byte.
pub fn watched<T>(call: impl FnOnce() -> T) -> (T, usize, Vec<u8>) {
    LARGEST.set(0);
    ON.set(true);
    let result = call();
    ON.set(false);
    (result, LARGEST.get(), FREED.take())
}
/// Bytes of stack that are read, more than any call uses.
const DEPTH: usize = 2 << 20;
#[inline(never)]
fn clear() {
    black_box(&mut [0u8; DEPTH + 4096]);
}
/// Calls f below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn below<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let room = [0u8; 4096];
    let x = black_box(f)();
    (x, black_box(&room).as_ptr() as usize)
}
/// Runs a call after `clear`, and gives its result, the blocks that `watched` gives and its dead frames.
pub fn searched<T>(call: impl FnOnce() -> T) -> (T, Vec<u8>) {
    let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0; DEPTH]);
    clear();
    let ((x, top), _, mut left) = watched(|| below(call));
    memory.read_exact_at(&mut stack, (top - DEPTH) as u64).unwrap();
    left.extend(&stack[stack.iter().position(|&b| b != 0).unwrap_or(DEPTH)..]);
    (x, left)
}
/// Secrets of eight bytes or more, under their first eight. A table on the first 20 bits spares most lookups.
pub struct Search<'a>(Vec<bool>, HashMap<&'a [u8], Vec<&'a (&'static str, Vec<u8>)>>);
impl<'a> Search<'a> {
    fn head(b: &[u8]) -> usize {
        usize::from(b[0]) | usize::from(b[1]) << 8 | usize::from(b[2] & 15) << 16
    }
    pub fn new(secrets: &'a Secrets) -> Self {
        let mut s = Search(vec![false; 1 << 20], HashMap::new());
        for x in secrets {
            s.0[Self::head(&x.1)] = true;
            s.1.entry(&x.1[..8]).or_default().push(x);
        }
        s
    }
    /// The names of the secrets that stand in the bytes.
    pub fn within<'b>(&'b self, freed: &'b [u8]) -> impl Iterator<Item = &'static str> + 'b {
        let at = (0..freed.len().saturating_sub(7)).filter(|&p| self.0[Self::head(&freed[p..])]);
        let here = |p: usize| self.1.get(&freed[p..p + 8]).into_iter().flatten().map(move |x| (p, x));
        at.flat_map(here).filter(|(p, x)| freed[*p..].starts_with(&x.1)).map(|(_, x)| x.0)
    }
}
/// The name of a secret that stands in the bytes.
pub fn found(freed: &[u8], secrets: &Secrets) -> Option<&'static str> {
    Search::new(secrets).within(freed).next()
}
pub type Secrets = Vec<(&'static str, Vec<u8>)>;
pub fn on_a_deep_stack(call: fn()) {
    std::thread::Builder::new().stack_size(8 << 20).spawn(call).unwrap().join().unwrap();
}
