//! An allocator that looks for public keys in freed blocks. A fault can strike a key that a call forms again from its
//! seed, and a struck key can reveal the secret key. The keys of a seed that no description lists stand for struck keys.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

thread_local! {
    static SOUGHT: Cell<Option<[[u8; 32]; 2]>> = const { Cell::new(None) };
    static FOUND: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
}

struct Seeking;
#[allow(unsafe_code)]
// SAFETY: calls pass their layout to System. Unset bytes of a block are read too, outside Rust's rules.
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if let Some(sought) = SOUGHT.get() {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let held = sought.map(|x| usize::from(bytes.windows(32).any(|w| *w == x)));
            FOUND.set([FOUND.get()[0] + held[0], FOUND.get()[1] + held[1]]);
        }
        unsafe { System.dealloc(block, layout) }
    }
}
#[global_allocator]
static SEEKING: Seeking = Seeking;

/// The number of blocks that a call frees with 32 bytes of the identity key, and of the encapsulation key, of an
/// enrolment. Where keys holds an identity key alone, both counts are on it. The call runs on a deep stack, and its
/// result is kept.
pub fn left<T: Send>(keys: &[u8], call: impl FnOnce() -> T + Send) -> (T, [usize; 2]) {
    let at = |a: usize| keys[a..a + 32].try_into().unwrap();
    let sought = [at(1000), at(keys.len() - 1000)];
    let watch = move || {
        SOUGHT.set(Some(sought));
        let result = call();
        SOUGHT.set(None);
        (result, FOUND.take())
    };
    let deep = std::thread::Builder::new().stack_size(8 << 20);
    std::thread::scope(|s| deep.spawn_scoped(s, watch).unwrap().join().unwrap())
}
