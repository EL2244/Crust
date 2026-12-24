//! No freed block of the heap holds the dealer's polynomials, a share as bytes or as elements, or what a lock keeps
//! secret.
#![allow(unsafe_code)]
mod common;

use common::*;
use harness::seed::Seeds;
use quorum_lock::field::{BYTES, Elem, encode, eval, mul_add, point};
use quorum_lock::hash::{coefficients, multipliers};
use quorum_lock::{K, deal, load};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};

static SOUGHT: OnceLock<Vec<(&str, Vec<u8>)>> = OnceLock::new();
static ARMED: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicU32 = AtomicU32::new(0);

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ARMED.load(Relaxed) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            for (k, (_, secret)) in SOUGHT.get().unwrap().iter().enumerate() {
                FOUND.fetch_or(u32::from(bytes.windows(secret.len()).any(|w| w == secret)) << k, Relaxed);
            }
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

/// An element as it lies in memory.
fn words(a: &Elem) -> Vec<u8> {
    a.iter().flat_map(|x| x.to_ne_bytes()).collect()
}

fn bytes(a: &Elem) -> Vec<u8> {
    let mut out = Vec::new();
    encode(a, &mut out);
    out
}

/// The names of the values that lie in the blocks which f frees.
fn freed(f: impl FnOnce()) -> Vec<&'static str> {
    ARMED.store(true, Relaxed);
    f();
    ARMED.store(false, Relaxed);
    let (found, sought) = (FOUND.swap(0, Relaxed), SOUGHT.get().unwrap());
    (0..sought.len()).filter(|k| found >> k & 1 == 1).map(|k| sought[k].0).collect()
}

#[test]
fn secrets_leave_no_copy() {
    let w = World::new(7, Seeds::Fixed("wipe"), 0);
    let (p, dealer, i) = (&w.p, w.seeds.get("deal", 0, 0), 2);
    let (t, body) = (p.t(), p.share_len());
    let c = coefficients(&dealer, &INSTANCE, (K + 1) * t * (p.f() + 1));
    let ((rows, columns), alpha) = (w.stolen(i), multipliers(&digest(b"m")));
    let mixed =
        |m: usize| (0..K).fold(columns[m], |sum, k| mul_add(&columns[(k + 1) * t + m], &alpha[k], &sum));
    let column: Vec<_> = (0..t).map(mixed).collect();
    let vote = w.vote(i, b"m");
    assert!(vote.passes(&digest(b"m"), i, &column[..1]), "the test forms the key of the vote");
    let sought = SOUGHT.get_or_init(|| {
        vec![
            ("the first coefficient", words(&c[0])),
            ("the last coefficient", words(&c[c.len() - 1])),
            ("the first string", w.stored[0][..BYTES].to_vec()),
            ("the last string", w.stored[6][..BYTES].to_vec()),
            ("rows as bytes", w.stored[i][..BYTES].to_vec()),
            ("columns as bytes", w.stored[i][body - BYTES..body].to_vec()),
            ("the check", w.stored[i][body..].to_vec()),
            ("rows", words(&rows[0])),
            ("columns", words(&columns[0])),
            ("the key", words(&column[0])),
            ("the key as bytes", bytes(&column[0])),
            ("the column", words(&column[t - 1])),
            ("a value under a tag", bytes(&eval(&column, 0, 1, t, point(6)))),
            ("the pad", vote.ciphertext.iter().zip(&w.payloads[i]).map(|(a, b)| a ^ b).collect()),
            ("the payload", w.payloads[i].clone()),
        ]
    });
    // A string whose check fits and whose last element is out of range, so that all others are read before the refusal.
    let mut over = w.stored[i][..body].to_vec();
    over[body - 1] = 255;
    let (over, seed) = (checked(p, i, &over), w.seed(i));

    let all = freed(|| drop(deal(p, &INSTANCE, &dealer)));
    let single = freed(|| deal(p, &INSTANCE, &dealer).unwrap().into_iter().for_each(drop));
    let locked = freed(|| assert!(w.share(i).lock(b"m", &w.payloads[i], &seed).is_ok()));
    let unused = freed(|| assert!(w.share(i).lock(b"m", &[], &seed).is_err()));
    let refused = freed(|| assert!(load(p, &INSTANCE, i, &over).is_err()));
    // The control: a plain copy of each value is found.
    let copies = freed(|| sought.iter().for_each(|(_, secret)| drop(std::hint::black_box(secret.clone()))));
    assert_eq!(copies.len(), sought.len());
    let left = [all, single, locked, unused, refused];
    assert!(left.iter().all(Vec::is_empty), "freed in the clear: {left:?}");
}
