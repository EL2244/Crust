//! One flipped bit in a copy of S^T. If the verdict on a lasting flip depended on the request, about 10,000 requests would
//! give the key. A flip that is undone within the call is seen only by requests that meet it.
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_core::params::HW;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use sylvanite::scheme::{Dispatch, Schemes};
use sylvanite::{Error, P192T, Server};
use sylvanite_ct::cpu::{Level, limit};
use sylvanite_core::{api, keygen, nizk, pack, phash, server, wire};

const N: usize = 256;
const WORDS: usize = sylvanite_core::suites::P192T.n * N;
static SEEN: [AtomicUsize; 1024] = [const { AtomicUsize::new(0) }; 1024];
static NEXT: AtomicUsize = AtomicUsize::new(0);

static WORD: AtomicUsize = AtomicUsize::new(0);
static LEFT: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

thread_local! {
    /// The thread of the test; the harness allocates on another when a test is slow.
    static MINE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Notes the live blocks that have the size of S^T. Flips a bit at WORD when a count of LEFT runs out.
struct Spy;

unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        for left in LEFT.iter().filter(|_| MINE.get()) {
            if left.try_update(SeqCst, SeqCst, |n| n.checked_sub(1)) == Ok(1) {
                unsafe { *(WORD.load(SeqCst) as *mut u64) ^= 1 << 18 };
            }
        }
        if [8 * WORDS, 8 * WORDS.next_power_of_two()].contains(&l.size()) {
            SEEN[NEXT.fetch_add(1, SeqCst) % 1024].store(p as usize, SeqCst);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        SEEN.iter().for_each(|s| _ = s.compare_exchange(p as usize, 0, SeqCst, SeqCst));
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static A: Spy = Spy;

/// The live blocks that hold st, other than st.
fn copies(st: &[u64]) -> Vec<*mut u64> {
    let live = SEEN.iter().map(|s| s.load(SeqCst) as *mut u64).filter(|&p| !p.is_null() && p.cast_const() != st.as_ptr());
    live.filter(|&p| unsafe { std::slice::from_raw_parts(p, WORDS) } == st).collect()
}

/// A valid request with a zero witness whose u is nonzero in block b only, so that it meets one block of S^T.
fn probe(pk: &[u8], b: usize) -> Vec<u8> {
    let cx = api::context(2).unwrap();
    let key = keygen::validate(&cx, pk).unwrap();
    let (mut cu, cv) = (vec![0; WORDS], vec![0; N]);
    cu[b * N] = 1;
    let mut request = wire::put_ct(&cx, &cu, &cv);
    let z = &cx.rg.zq;
    let (u, v) = (pack::decompress_vec(z, &cu, cx.s.du as u32), pack::decompress_vec(z, &cv, cx.s.dv as u32));
    let tw = phash::tweak(&cx, &key.kid, b"").unwrap();
    let h0 = phash::statement(&cx, &key.kid, b"", &tw, &request);
    let (wit, y) = (vec![0; WORDS + 2 * N], vec![0; cx.s.j1 + cx.s.j2]);
    let prove = |s| {
        let (big, seed) = (1 << 119, [s; HW]);
        nizk::client_prove(z, &cx.rg.ntt, &cx.pa, &key.mx, &cx.th, &cx.tinv, &tw.hh, &h0, &u, &v, &wit, &y, big, big, &seed)
    };
    pack::words_to_bytes(&(0..50).find_map(prove).unwrap(), &mut request);
    request
}

const AT: usize = 3 * N + 116;

fn before_the_call(sk: &[u8], st: &[u64], probes: &[Vec<u8>]) {
    for (copy, bit) in [(0, 18), (1, 18), (0, 0), (1, 63)] {
        for request in probes.iter().chain([&vec![0; probes[0].len()]]) {
            let s = Server::<P192T>::from_bytes(sk).unwrap();
            let found = copies(st);
            assert_eq!(found.len(), 2);
            assert!(probes.iter().all(|r| s.blind_evaluate(r, b"").is_ok()));
            unsafe { *found[copy].add(AT) ^= 1 << bit };
            assert_eq!(s.blind_evaluate(request, b""), Err(Error::Fault));
            // The server stays off when the bit returns.
            unsafe { *found[copy].add(AT) ^= 1 << bit };
            assert_eq!(s.blind_evaluate(&probes[0], b""), Err(Error::Fault));
            assert_eq!(s.blind_evaluate(b"", b""), Err(Error::Fault));
            assert_eq!(s.evaluate(b"x", b"").err(), Some(Error::Fault));
            assert_eq!(s.public_key(), Err(Error::Fault));
        }
    }
}

/// A flip at allocation number `at` of the call, undone at number `back` unless that is 0.
fn during_the_call(sk: &[u8], st: &[u64], probes: &[Vec<u8>]) {
    let s = Server::<P192T>::from_bytes(sk).unwrap();
    let count = |request| {
        LEFT[0].store(1 << 30, SeqCst);
        s.blind_evaluate(request, b"").unwrap();
        (1 << 30) - LEFT[0].swap(0, SeqCst)
    };
    let (misses, meets) = (count(&probes[0]), count(&probes[3]));
    drop(s);
    let ask = |copy: usize, at, back, request| {
        let s = Server::<P192T>::from_bytes(sk).unwrap();
        WORD.store(copies(st)[copy].wrapping_add(AT) as usize, SeqCst);
        LEFT[0].store(at, SeqCst);
        LEFT[1].store(back, SeqCst);
        let r = s.blind_evaluate(request, b"");
        assert_eq!([LEFT[0].load(SeqCst), LEFT[1].load(SeqCst)], [0, 0]);
        r
    };
    for copy in [0, 1] {
        // Both responses are right: only the last comparison of the copies can see it.
        for at in [1, misses / 2, misses] {
            assert_eq!(ask(copy, at, 0, &probes[0]), Err(Error::Fault));
        }
        // The copies are equal at both comparisons: only the other computation can see it.
        assert_eq!(ask(copy, 1, meets, &probes[3]), Err(Error::Fault));
        assert!(ask(copy, 1, misses, &probes[0]).is_ok());
    }
}

fn through_the_schemes(sk: &[u8], st: &[u64], request: &[u8]) {
    for direct in [false, true] {
        let s = Dispatch::load(2, sk).unwrap();
        let ask = |direct| match direct {
            true => Dispatch::blind_evaluate(&s, request, b""),
            false => s.blind_evaluate(request, b""),
        };
        let word = copies(st)[0].wrapping_add(AT);
        assert!(ask(direct).is_ok());
        unsafe { *word ^= 1 };
        assert_eq!(ask(direct), Err(Error::Fault));
        unsafe { *word ^= 1 };
        assert_eq!([ask(false), ask(true)], [Err(Error::Fault), Err(Error::Fault)]);
    }
}

// One test, since the spy has one state.
#[test]
fn a_lasting_flip_stops_every_request() {
    MINE.set(true);
    let (first, pk) = Server::<P192T>::from_seed(&[7; DIGEST_BYTES]).unwrap();
    let sk = first.to_bytes();
    drop(first);
    let st = server::load_sk(&api::context(2).unwrap(), &sk).unwrap().st;
    let probes: Vec<_> = (0..WORDS / N).map(|b| probe(&pk, b)).collect();
    for level in [Level::V4, Level::Base] {
        limit(level);
        before_the_call(&sk, &st, &probes);
        during_the_call(&sk, &st, &probes);
        through_the_schemes(&sk, &st, &probes[0]);
    }
}
