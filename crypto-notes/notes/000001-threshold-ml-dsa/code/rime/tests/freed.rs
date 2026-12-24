//! A refused request in the order for two signers sends nothing, so no freed block may keep a seed, gated or clear.
//! Nor may one keep an ML-DSA public key formed again or a helper's ciphertext, which a fault can strike.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::shaped::ShapedSigner;
use rime::{Abort, Session, Signer, Suite};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering::SeqCst};

static SOUGHT: [AtomicU8; 32] = [const { AtomicU8::new(0) }; 32];
static FOUND: AtomicUsize = AtomicUsize::new(0);
static LISTED: OnceLock<Vec<u8>> = OnceLock::new();
thread_local! {
    /// The blocks of a key's size that this thread freed unwiped: all, and those that the description does not list.
    static KEYS: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    /// Bytes that this thread seeks, and the count of its freed blocks that held them.
    static MARK: Cell<([u8; 32], usize)> = const { Cell::new(([0; 32], 0)) };
}

/// An allocator that notes the size of a freed block which holds the sought bytes, and counts freed keys.
struct Seeking;
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let sought: [u8; 32] = core::array::from_fn(|i| SOUGHT[i].load(SeqCst));
        let block = unsafe { std::slice::from_raw_parts(at, layout.size()) };
        if sought != [0; 32] && block.windows(32).any(|w| w == sought) {
            FOUND.store(layout.size(), SeqCst)
        }
        if block.len() == 2592 && block.iter().any(|&b| b != 0) {
            let new = LISTED.get().is_some_and(|d| !d.windows(32).any(|w| *w == block[..32]));
            KEYS.set([KEYS.get()[0] + 1, KEYS.get()[1] + usize::from(new)]);
        }
        let (mark, count) = MARK.get();
        if mark != [0; 32] && block.windows(32).any(|w| *w == mark) {
            MARK.set((mark, count + 1));
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Seeking = Seeking;

/// A session of two signers in one round trip, for either kind of signer, with a false tag of the local one if asked.
macro_rules! play {
    ($g:expr, $one:expr, $two:expr, $false_tag:expr, $last:expr) => {{
        let (g, one, two) = ($g, $one.as_ref().unwrap(), $two.as_ref().unwrap());
        let ((o1, h1), (o2, h2)) = (one.offer(&[1; 48]), two.offer(&[2; 48]));
        let (mut s, q) = Session::begin(g, 3, &[h1, h2], &[[1; 32], [2; 32]]).unwrap();
        let (a, b) = (one.commit(o1, &q[0], &[3; 48]).unwrap(), two.commit(o2, &q[1], &[4; 48]).unwrap());
        s.committed(g, &[a.2, b.2]).unwrap();
        let q = s.reveal(b"", b"m").unwrap();
        let mut early = one.reveal(one.read_reveal(a.0, &q[0]).unwrap(), g.gid(), 3, b"", b"m").unwrap().1;
        early[48] ^= u8::from($false_tag);
        let (q, other) = two.read_pair(b.0, &s.pair_request(g, 1, &q[1], &early).unwrap()).unwrap();
        FOUND.store(0, SeqCst);
        let end = $last(two, q, &other);
        (end, FOUND.load(SeqCst), early)
    }};
}

#[test]
fn a_refused_pair_request_frees_no_seed() {
    for suite in [Suite::Masked65, Suite::Shaped65, Suite::ShapedFlags65] {
        frees_no_seed(suite);
    }
}

fn frees_no_seed(suite: Suite) {
    let (data, p) = common::keygen(&mut Meter::new(3), suite, true, 2, 3, Seeds::Fixed("freed")).unwrap();
    let g = &rime::group(&p[0].description, &data).unwrap();
    let play = |false_tag: bool| match suite {
        Suite::Masked65 => play!(g, p[0].signer, p[1].signer, false_tag, |x: &Signer, q, other: &[u8]| {
            x.reveal_and_sign(q, g.gid(), 3, b"", b"m", other)
        }),
        Suite::Shaped65 => {
            play!(g, p[0].shaped, p[1].shaped, false_tag, |x: &ShapedSigner, q, other: &[u8]| {
                x.reveal_and_sign(q, g.gid(), 3, b"", b"m", other)
            })
        }
        _ => play!(g, p[0].shaped, p[1].shaped, false_tag, |x: &ShapedSigner, q, other: &[u8]| {
            x.reveal_and_flag(q, g.gid(), 3, b"", b"m", other).map(|x| x.1)
        }),
    };
    // The twin runs on equal bytes, so its reply begins with the same seed, under the gate that ends the other value.
    let (twin, _, early) = play(false);
    let twin = twin.unwrap();
    let (gated, gate) = (twin[..48].to_vec(), twin[80..128].to_vec());
    let clear: Vec<u8> = (0..48).map(|i| gated[i] ^ early[80 + i]).collect();
    // The other signer's seed in the clear, which beside the request shows the gate that the peer has not sent.
    let theirs: Vec<u8> = (0..48).map(|i| early[i] ^ gate[i]).collect();
    for seed in [gated, clear, gate, theirs] {
        (0..32).for_each(|i| SOUGHT[i].store(seed[16 + i], SeqCst));
        let (end, found, _) = play(true);
        assert_eq!(end.err(), Some(Abort::Nobody));
        assert_eq!(found, 0, "the size of a freed block that holds the seed");
        // The allocator sees such a block.
        drop(seed);
        assert_eq!(FOUND.load(SeqCst), 48);
    }
}

#[test]
fn a_key_that_is_formed_again_is_wiped() {
    let seeds = Seeds::Fixed("freed keys");
    let (data, p) = common::keygen(&mut Meter::new(3), Suite::Open65, false, 2, 3, seeds).unwrap();
    let d = LISTED.get_or_init(|| p[0].description.clone());
    let freed = |call: &dyn Fn()| {
        KEYS.set([0; 2]);
        call();
        KEYS.get()
    };
    let signer = p[0].open.as_ref().unwrap();
    assert_eq!(freed(&|| drop(signer.acknowledge(&[1; 32]).unwrap())), [0, 0], "the key of a signature");
    let stranger = || assert_eq!(Signer::recover(&[9; 32], d, &data).err(), Some(Abort::Nobody));
    assert_eq!(freed(&stranger)[1], 0, "the key that finds a place");
    let own = || drop(Signer::recover(&p[0].seed, d, &data).unwrap());
    assert_eq!(freed(&own)[1], 0, "the session key of the open form");
    // The allocator sees such blocks.
    assert_eq!(freed(&|| drop(rime::identity_key(&[9; 32]))), [1, 1]);
    assert_eq!(freed(&|| drop(rime::identity_key(&p[0].seed))), [1, 0]);
}

#[test]
fn a_helper_frees_no_copy_of_its_ciphertext() {
    let seeds = Seeds::Fixed("freed parcels");
    let (data, p) = common::keygen(&mut Meter::new(3), Suite::Seeded65, false, 2, 3, seeds).unwrap();
    let acks: Vec<_> = p.iter().map(|x| x.signer.as_ref().unwrap().acknowledge(&[1; 32]).unwrap()).collect();
    let confirmed = rime::confirm(&p[0].description, &data, &acks).unwrap();
    let (gid, ek) = rime::repair_key(&[9; 32], &p[0].description, &confirmed, 2).unwrap();
    let help = || p[0].signer.as_ref().unwrap().repair_parcel(&gid, 2, &ek).unwrap();
    let first = help();
    MARK.set((first[100..132].try_into().unwrap(), 0));
    let second = help();
    assert_eq!(MARK.get().1, 0);
    // The allocator sees such a block.
    drop(second);
    assert_eq!(MARK.get().1, 1);
}
