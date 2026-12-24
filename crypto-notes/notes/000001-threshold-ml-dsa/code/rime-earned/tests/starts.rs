//! What the freed blocks of a started run keep of its lasting seed and its fresh bytes.
#![allow(unsafe_code)]
use rime_earned::groups::Use;
use rime_earned::{Row, fixed_set, groups, pieces};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}
/// An allocator that keeps a copy of each block that it frees. It reads bytes that may be unset, which lies outside
/// the language's rules.
struct Keep;
unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let _ = FREED.try_with(|freed| freed.borrow_mut().extend_from_slice(bytes));
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}
#[global_allocator]
static KEEP: Keep = Keep;

fn bytes<const N: usize>(x: u8) -> [u8; N] {
    let mut out = [0; N];
    mldsa::Xof::shake256().with(&[x]).finish().squeeze(&mut out);
    out
}
/// Whether the blocks that two calls free differ, in four bytes in a row, as their secrets do. So a mask on a piece of
/// a secret cancels if both calls share it.
fn shows(call: impl Fn(u8) -> Vec<u8> + Sync) -> bool {
    let freed = |x| (call(x), FREED.take());
    let both = || (freed(1), freed(77));
    let ((s, a), (t, b)) = std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, both).unwrap().join().unwrap()
    });
    let apart = |x: &[u8], y: &[u8]| Vec::from_iter(x.iter().zip(y).map(|p| p.0 ^ p.1));
    let (secrets, blocks) = (apart(&s, &t), apart(&a, &b));
    assert_eq!(a.len(), b.len());
    blocks.windows(4).any(|w| secrets.windows(4).any(|v| v == w))
}
fn watched<T>(call: impl FnOnce() -> T) {
    ON.set(true);
    drop(call());
    ON.set(false);
}
#[test]
fn the_watch_sees_a_masked_piece() {
    assert!(shows(|x| {
        let secret: [u8; 32] = bytes(x);
        watched(|| std::hint::black_box(Vec::from_iter(secret[5..9].iter().map(|b| b ^ 0x5a))));
        secret.to_vec()
    }));
}
/// The seeds of n parties, where x picks that of the second, and the secrets of its start.
fn seeds<const N: usize>(n: usize, x: u8) -> Vec<[u8; N]> {
    (0..n as u8).map(|i| bytes(if i == 1 { x } else { 100 + i })).collect()
}
#[test]
fn a_started_run_frees_no_piece_of_its_seed_or_fresh_bytes() {
    let fixed = |x| {
        let (row, s, fresh) = (Row::find(201).unwrap(), seeds::<32>(3, x), bytes::<32>(x + 1));
        let keys: Vec<_> = s.iter().map(|s| fixed_set::identity_key(s).unwrap()).collect();
        let d = fixed_set::describe(&row, b"starts", &keys);
        watched(|| Box::new(fixed_set::KeyGen::start(&s[1], &d, &fresh).unwrap().release()));
        [&s[1][..], &fresh].concat()
    };
    let pieces = |x| {
        let (row, s, fresh) = (Row::find(203).unwrap(), seeds::<64>(5, x), bytes::<32>(x + 1));
        let d = pieces::describe(&row, &Vec::from_iter(s.iter().map(|s| pieces::enrol(s).unwrap())));
        watched(|| Box::new(pieces::KeyGen::start(&s[1], &d, &fresh).unwrap().release()));
        [&s[1][..], &fresh].concat()
    };
    let groups = |x| {
        let (row, s, fresh) = (Row::find(205).unwrap(), seeds::<64>(10, x), bytes::<64>(x + 1));
        let d = groups::describe(
            &row,
            &Use::Runs,
            0,
            &Vec::from_iter(s.iter().map(|s| groups::enrol(s).unwrap())),
        );
        watched(|| groups::run::KeyGen::start(&s[1], &d, 1, &fresh).unwrap());
        [&s[1][..], &fresh].concat()
    };
    assert_eq!([shows(fixed), shows(pieces), shows(groups)], [false; 3]);
}
