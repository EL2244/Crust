//! Keys that live on the heap, made movable: they are built inside a buffer, and the places of their pointers are noted.
use std::alloc::{GlobalAlloc, Layout, System};

pub const POINTERS: usize = 30;
/// The head of the buffer, which is public.
#[repr(C, align(64))]
pub struct Head { base: usize, key: usize, count: usize, at: [u32; POINTERS] }
const HEAD: usize = size_of::<Head>();

struct Arena { base: usize, len: usize, live: usize, blocks: [(usize, usize); 256] }
static mut ARENA: Arena = Arena { base: 0, len: 0, live: 0, blocks: [(0, 0); 256] };

/// The system's allocator, except while a key is built. Blocks are kept in order of address and placed in the first gap.
pub struct Heap;
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let a = &mut *(&raw mut ARENA);
        if a.len == 0 { return System.alloc(l) }
        let (size, mut at, mut i) = (l.size() + 63 & !63, 0, 0);
        while i < a.live && a.blocks[i].0 - at < size { (at, i) = (a.blocks[i].0 + a.blocks[i].1, i + 1) }
        if at + size > a.len || a.live == 256 || l.align() > 64 { std::process::abort() }
        a.blocks.copy_within(i..a.live, i + 1);
        (a.blocks[i], a.live) = ((at, size), a.live + 1);
        (a.base + at) as *mut u8
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let a = &mut *(&raw mut ARENA);
        if a.len == 0 { return System.dealloc(p, l) }
        let Some(i) = a.blocks[..a.live].iter().position(|b| a.base + b.0 == p as usize) else { std::process::abort() };
        p.write_bytes(0, a.blocks[i].1);
        a.blocks.copy_within(i + 1..a.live, i);
        a.live -= 1;
    }
}

/// Builds f() in the len zero bytes at base. Returns its place and the blocks that it holds.
unsafe fn build<T>(base: *mut u8, len: usize, f: impl FnOnce() -> T) -> (usize, Vec<(usize, usize)>) {
    let a = &raw mut ARENA;
    ((*a).base, (*a).len, (*a).live) = (base as usize, len, 0);
    let key = Box::into_raw(Box::new(f())) as usize - base as usize;
    (*a).len = 0;
    (key, (&(*a).blocks)[..(*a).live].to_vec())
}

/// Writes f(0) to work and marks it secret, but for its pointers and lengths. These are found by comparing it with
/// another key, f(1): a pointer has the same offset in both, and a length is an equal word in a block that has pointers.
pub unsafe fn store<T>(work: *mut u8, secret: *mut u8, len: usize, f: impl Fn(u64) -> T) {
    drop(f(0)); // fills the caches of the hashes, which belong on the ordinary heap
    let mut spare = vec![0u8; len + 64];
    let (head, a, len) = (&mut *work.cast::<Head>(), work.add(HEAD), len - HEAD);
    let b = spare.as_mut_ptr().add(spare.as_ptr().align_offset(64));
    let (one, two) = (build(a, len, || f(0)), build(b, len, || f(1)));
    assert!(one == two);
    (head.base, head.key, head.count) = (0, one.0, 0);
    for (start, size) in one.1 {
        let (before, word) = (head.count, |p: *mut u8, i: usize| *p.add(i).cast::<usize>());
        for i in (start..start + size).step_by(8) {
            let offset = word(a, i).wrapping_sub(a as usize);
            if offset < len && offset == word(b, i).wrapping_sub(b as usize) {
                head.at[head.count] = i as u32;
                head.count += 1;
            }
        }
        let pointers = &head.at[before..head.count];
        for i in (start..start + size).step_by(8) {
            let public = pointers.contains(&(i as u32)) || !pointers.is_empty() && word(a, i) == word(b, i);
            secret.add(HEAD + i).write_bytes(!public as u8, 8);
        }
        for &i in pointers { *a.add(i as usize).cast::<usize>() -= a as usize }
    }
}

/// The key at its present place.
pub unsafe fn load<'a, T>(work: *const u8) -> &'a T {
    let (head, a) = (&mut *work.cast_mut().cast::<Head>(), work.cast_mut().add(HEAD));
    for &i in &head.at[..head.count] {
        let p = a.add(i as usize).cast::<usize>();
        *p = *p - head.base + a as usize;
    }
    head.base = a as usize;
    &*a.add(head.key).cast()
}
