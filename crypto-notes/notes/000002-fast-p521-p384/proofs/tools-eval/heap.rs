//! Values of the machine: small integers in the word itself, all else in counted cells.
use std::alloc::{alloc, dealloc, realloc, Layout};
pub type V = usize;
pub const CTOR: u8 = 0;
pub const BIG: u8 = 1;
pub const CLOS: u8 = 2;
pub const THUNK: u8 = 3;
pub const DONE: u8 = 4;
pub const ARR: u8 = 5;
pub const DIFF: u8 = 6;
pub const BOT: u8 = 7;
pub const FREED: u8 = 8;
#[repr(C)]
pub struct H {
    pub rc: u32,
    pub tag: u16,
    pub kind: u8,
    pub n: u8,
}
// CTOR: n fields.  BIG: tag = sign, word 0 = length, word 1 = room, limbs.  CLOS, THUNK: word 0 = function, tag = number of values kept.
// DONE: a thunk after its evaluation, word 0 = value.  ARR: length, room, data.  DIFF: length, index, value, newer array.  BOT: no value.
const CLASSES: usize = 64;
static mut FREE: [usize; CLASSES] = [0; CLASSES];
static mut BUMP: usize = 0;
static mut END: usize = 0;
pub static mut COPIED: u64 = 0;
#[inline(always)]
pub fn imm(n: i64) -> V { ((n << 1) | 1) as usize }
#[inline(always)]
pub fn is_imm(v: V) -> bool { v & 1 == 1 }
#[inline(always)]
pub fn val(v: V) -> i64 { (v as i64) >> 1 }
#[inline(always)]
pub fn h<'a>(v: V) -> &'a mut H { unsafe { &mut *(v as *mut H) } }
#[inline(always)]
pub fn w<'a>(v: V, i: usize) -> &'a mut usize { unsafe { &mut *((v + 8 + 8 * i) as *mut usize) } }
#[inline(always)]
pub fn is(v: V, k: u8) -> bool { !is_imm(v) && h(v).kind == k }
#[cold]
unsafe fn more(words: usize) -> V {
    if words >= CLASSES {
        return alloc(Layout::from_size_align_unchecked(8 * words, 8)) as usize;
    }
    if BUMP + 8 * words > END {
        BUMP = alloc(Layout::from_size_align_unchecked(1 << 22, 8)) as usize;
        END = BUMP + (1 << 22);
        assert!(BUMP != 0);
    }
    BUMP += 8 * words;
    BUMP - 8 * words
}
/// A cell with room for `words` words after its head.
#[inline(always)]
pub fn cell(kind: u8, tag: u16, n: u8, words: usize) -> V {
    unsafe {
        let k = words + 1;
        let p = if k < CLASSES && FREE[k] != 0 {
            let p = FREE[k];
            FREE[k] = *w(p, 0);
            p
        } else {
            more(k)
        };
        *(p as *mut u64) = 1 | (tag as u64) << 32 | (kind as u64) << 48 | (n as u64) << 56;
        p
    }
}
#[inline(always)]
pub fn release(mut v: V, mut words: usize) {
    unsafe {
        if cfg!(debug_assertions) {
            // a freed cell is marked, and waits before it is used again, so that a use after its end shows
            static mut WAIT: [(V, usize); 1 << 14] = [(0, 0); 1 << 14];
            static mut AT: usize = 0;
            *(v as *mut u64) = (FREED as u64) << 48;
            AT = (AT + 1) % (1 << 14);
            (v, words) = std::mem::replace(&mut *(&raw mut WAIT[AT]), (v, words));
            if v == 0 {
                return;
            }
        }
        let k = words + 1;
        if k < CLASSES {
            *w(v, 0) = FREE[k];
            FREE[k] = v;
        } else {
            dealloc(v as *mut u8, Layout::from_size_align_unchecked(8 * k, 8));
        }
    }
}
#[inline(always)]
pub fn inc(v: V) -> V {
    if !is_imm(v) {
        debug_assert!(h(v).rc != 0);
        h(v).rc += 1;
    }
    v
}
#[inline(always)]
pub fn dec(v: V) {
    if !is_imm(v) {
        let c = h(v);
        c.rc -= 1;
        if c.rc == 0 {
            free(v);
        }
    }
}
static mut PENDING: Vec<V> = Vec::new();
#[allow(static_mut_refs)]
pub fn free(mut v: V) {
    unsafe {
        let base = PENDING.len();
        loop {
            let mut next = 0;
            let mut drop = |x: V| {
                if !is_imm(x) {
                    let c = h(x);
                    c.rc -= 1;
                    if c.rc == 0 {
                        if next != 0 {
                            PENDING.push(next);
                        }
                        next = x;
                    }
                }
            };
            let c = h(v);
            match c.kind {
                CTOR => {
                    let n = c.n as usize;
                    for i in 0..n {
                        drop(*w(v, i));
                    }
                    release(v, n);
                }
                BIG => {
                    let n = *w(v, 1);
                    release(v, 2 + n);
                }
                CLOS | THUNK => {
                    let n = c.tag as usize;
                    for i in 0..n {
                        drop(*w(v, 1 + i));
                    }
                    release(v, 1 + n);
                }
                DONE => {
                    let n = c.tag as usize;
                    drop(*w(v, 0));
                    release(v, 1 + n);
                }
                ARR => {
                    for &x in items(v).iter() {
                        drop(x);
                    }
                    buf_free(*w(v, 2), *w(v, 1));
                    release(v, 4);
                }
                DIFF => {
                    drop(*w(v, 2));
                    drop(*w(v, 3));
                    release(v, 4);
                }
                _ => {
                    c.rc = 1 << 30;
                }
            }
            v = if next != 0 {
                next
            } else if PENDING.len() > base {
                PENDING.pop().unwrap()
            } else {
                return;
            };
        }
    }
}
pub fn ctor(tag: usize, f: &[V]) -> V {
    if f.is_empty() {
        return imm(tag as i64);
    }
    assert!(f.len() < 256 && tag < 1 << 16);
    let v = cell(CTOR, tag as u16, f.len() as u8, f.len());
    for (i, &x) in f.iter().enumerate() {
        *w(v, i) = x;
    }
    v
}
/// The mark for a term that has no value here (a proof, a type, an axiom).  Whatever looks at it has no value either.
pub fn bot(why: usize) -> V {
    let v = cell(BOT, 0, 0, 1);
    *w(v, 0) = why;
    h(v).rc = 1 << 30;
    v
}

// Arrays.  An update of an array that is still in use elsewhere takes over its data and turns the old cell into a difference.
fn buf_new(n: usize) -> usize {
    if n == 0 {
        8
    } else {
        unsafe { alloc(Layout::from_size_align_unchecked(8 * n, 8)) as usize }
    }
}
fn buf_free(p: usize, n: usize) {
    if n != 0 {
        unsafe { dealloc(p as *mut u8, Layout::from_size_align_unchecked(8 * n, 8)) }
    }
}
#[inline(always)]
pub fn items<'a>(a: V) -> &'a mut [V] { unsafe { std::slice::from_raw_parts_mut(*w(a, 2) as *mut V, *w(a, 0)) } }
pub fn arr_new(room: usize) -> V {
    let a = cell(ARR, 0, 0, 4);
    *w(a, 0) = 0;
    *w(a, 1) = room;
    *w(a, 2) = buf_new(room);
    a
}
pub fn arr_of(l: impl ExactSizeIterator<Item = V>) -> V {
    let a = arr_new(l.len());
    *w(a, 0) = l.len();
    for (p, x) in items(a).iter_mut().zip(l) {
        *p = x;
    }
    a
}
const NONE: usize = usize::MAX;
/// Turns a difference into an array of its own.
#[cold]
pub fn solid(a: V) {
    if h(a).kind != DIFF {
        return;
    }
    let n = *w(a, 0);
    let data = buf_new(n);
    let s = unsafe { std::slice::from_raw_parts_mut(data as *mut V, n) };
    s.fill(0);
    let mut b = a;
    while h(b).kind == DIFF {
        let i = *w(b, 1);
        if i < n && s[i] == 0 {
            s[i] = inc(*w(b, 2));
        }
        b = *w(b, 3);
    }
    let root = items(b);
    for i in 0..n {
        if s[i] == 0 {
            s[i] = inc(root[i]);
        }
    }
    unsafe {
        COPIED += n as u64;
    }
    let (old, newer) = (*w(a, 2), *w(a, 3));
    h(a).kind = ARR;
    *w(a, 1) = n;
    *w(a, 2) = data;
    dec(old);
    dec(newer);
}
/// The element i < length, not counted.
#[inline(always)]
pub fn arr_get(a: V, i: usize) -> V {
    if h(a).kind == ARR {
        unsafe { *items(a).get_unchecked(i) }
    } else {
        diff_get(a, i)
    }
}
#[cold]
fn diff_get(a: V, i: usize) -> V {
    let mut b = a;
    for _ in 0..8 {
        if h(b).kind == ARR {
            return items(b)[i];
        }
        if *w(b, 1) == i {
            return *w(b, 2);
        }
        b = *w(b, 3);
    }
    solid(a);
    items(a)[i]
}
/// Takes a; gives an array with the same elements that may be changed at i only (the old element is kept for a), or beyond its end.
#[cold]
fn own(a: V, i: usize) -> V {
    solid(a);
    if h(a).rc == 1 {
        return a;
    }
    let n = *w(a, 0);
    if n <= 8 {
        let b = arr_new(n + 1);
        *w(b, 0) = n;
        for (p, &x) in items(b).iter_mut().zip(items(a).iter()) {
            *p = inc(x);
        }
        dec(a);
        return b;
    }
    let b = cell(ARR, 0, 0, 4);
    for k in 0..3 {
        *w(b, k) = *w(a, k);
    }
    let old = if i == NONE { imm(0) } else { inc(items(a)[i]) };
    h(a).kind = DIFF;
    h(a).rc -= 1;
    *w(a, 1) = i;
    *w(a, 2) = old;
    *w(a, 3) = inc(b);
    b
}
#[inline(always)]
fn sole(a: V) -> bool {
    let c = h(a);
    c.rc == 1 && c.kind == ARR
}
#[inline(always)]
pub fn arr_set(a: V, i: usize, x: V) -> V {
    let b = if sole(a) { a } else { own(a, i) };
    let p = &mut items(b)[i];
    let o = *p;
    *p = x;
    dec(o);
    b
}
#[inline(always)]
pub fn arr_push(a: V, x: V) -> V {
    let b = if sole(a) { a } else { own(a, NONE) };
    let (n, room) = (*w(b, 0), *w(b, 1));
    if n == room {
        let r = 2 * n + 4;
        *w(b, 2) = if room == 0 {
            buf_new(r)
        } else {
            unsafe { realloc(*w(b, 2) as *mut u8, Layout::from_size_align_unchecked(8 * room, 8), 8 * r) as usize }
        };
        *w(b, 1) = r;
    }
    *w(b, 0) = n + 1;
    items(b)[n] = x;
    b
}
pub fn arr_pop(a: V) -> V {
    let n = *w(a, 0);
    if n == 0 {
        return a;
    }
    let b = if sole(a) { a } else { own(a, n - 1) };
    let x = items(b)[n - 1];
    *w(b, 0) = n - 1;
    dec(x);
    b
}
