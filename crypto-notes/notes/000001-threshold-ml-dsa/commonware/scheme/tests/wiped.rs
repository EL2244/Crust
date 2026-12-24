//! An erased key, and a signature that is withheld after a fault, stay neither on the stack nor in a freed block.
//! The signature is sought as bytes, and its response z also as words.
#![cfg(target_os = "linux")]
#[path = "../../../code/common/ct/tests/support/left.rs"]
mod left;

use chain_core::{KEY, SIGNATURE};
use chain_scheme::{AwsLc, Backend, Plain, RustCrypto, VoteSecret, mocks::parties};
use commonware_utils::test_rng;
use mldsa::params::Set;
use std::{
    fs::File,
    hint::black_box,
    io::Read,
    marker::PhantomData,
    os::unix::fs::FileExt,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::{
        Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst},
    },
};
use zeroize::Zeroizing;

/// What the next two computations do: nothing odd, differ, fail alike, or panic after the first.
#[derive(Clone, Copy, PartialEq)]
enum Fault {
    None,
    Unlike,
    Alike,
    Panic,
}

static FAULT: Mutex<Fault> = Mutex::new(Fault::None);
static CALLS: AtomicUsize = AtomicUsize::new(0);
static MARK: AtomicBool = AtomicBool::new(false);
/// The control: a check leaves the response as words in a freed block.
static LEAVES: AtomicBool = AtomicBool::new(false);
/// Pieces of what is sought, with each bit turned, so that they are no copy.
static SOUGHT: Mutex<Vec<u128>> = Mutex::new(Vec::new());

/// Coefficient j of the response, as a signed word or modulo q.
fn word(signature: &[u8], j: usize, reduced: bool) -> u32 {
    let at = 48 + 20 * j / 8;
    let bits = u32::from_le_bytes([signature[at], signature[at + 1], signature[at + 2], 0]) >> (20 * j % 8);
    let z = (1 << 19) - (bits & 0xf_ffff) as i32;
    (if reduced { z.rem_euclid(8_380_417) } else { z }) as u32
}

#[derive(Clone, Debug)]
struct Faulty<B>(PhantomData<B>);

impl<B: Backend> Backend for Faulty<B> {
    type Secret = B::Secret;
    type Public = B::Public;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        B::generate(seed)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        B::expand(key)
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        let (fault, second) = (*FAULT.lock().unwrap(), CALLS.fetch_add(1, SeqCst) % 2 == 1);
        if fault == Fault::Panic && second {
            // This way no message is printed, whose frames would cover those that are sought.
            std::panic::resume_unwind(Box::new(()));
        }
        let mut out = B::sign(secret, message);
        out[100] ^= (fault == Fault::Alike || fault == Fault::Unlike && second) as u8;
        let (pieces, mut sought) = (out[64..3200].as_chunks::<64>().0.iter(), SOUGHT.lock().unwrap());
        sought.extend(pieces.map(|piece| !u128::from_le_bytes(*piece.first_chunk().unwrap())));
        for (j, reduced) in (32..1280).step_by(64).flat_map(|j| [(j, false), (j, true)]) {
            sought.push((0..4).map(|k| u128::from(!word(&out, j + k, reduced)) << (32 * k)).sum());
        }
        out
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        if LEAVES.load(SeqCst) {
            drop(black_box((0..1280).map(|j| word(signature, j, true)).collect::<Vec<_>>()));
        }
        B::verify(public, message, signature)
    }

    fn faulted() -> &'static AtomicBool {
        &MARK
    }
}

/// Calls f below some room, so that the search does not write over its frames.
#[inline(never)]
fn below(f: &mut dyn FnMut()) {
    let room = [0u8; 1 << 14];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// Whether writable memory holds a sought piece after f. The search takes its own memory before f runs.
fn stays(mut f: impl FnMut() + Send) -> bool {
    let mut found = false;
    left::left(|| {
        let (memory, mut page) = (File::open("/proc/self/mem").unwrap(), vec![0u8; 1 << 16]);
        let (mut list, mut maps) = (File::open("/proc/self/maps").unwrap(), String::with_capacity(1 << 16));
        below(&mut f);
        list.read_to_string(&mut maps).unwrap();
        let (sought, mut first) = (SOUGHT.lock().unwrap(), [false; 256]);
        sought.iter().for_each(|piece| first[*piece as u8 as usize] = true);
        let turned = |bytes: &[u8]| !u128::from_le_bytes(bytes.try_into().unwrap());
        for line in maps.lines().filter(|line| line.contains(" rw-p ")) {
            let mut ends = line.split([' ', '-']).map(|end| u64::from_str_radix(end, 16).unwrap_or(0));
            let (from, to) = (ends.next().unwrap(), ends.next().unwrap());
            for at in (from..to).step_by(page.len() - 16) {
                let read = memory.read_at(&mut page, at).unwrap_or(0);
                let mut places = page[..read].windows(16);
                found |= places.any(|bytes| first[!bytes[0] as usize] && sought.contains(&turned(bytes)));
            }
        }
        page.fill(0);
        black_box(&page);
    });
    found
}

fn case<B: Backend>(fault: Fault, body: &'static [u8]) {
    let signers = parties::<Faulty<B>, _>(&mut test_rng(), b"chain", 4).0.schemes;
    let start = || {
        *FAULT.lock().unwrap() = fault;
        *SOUGHT.lock().unwrap() = Vec::with_capacity(256);
        CALLS.store(0, SeqCst);
        MARK.store(false, SeqCst);
    };
    let sign = |i: usize| catch_unwind(AssertUnwindSafe(|| signers[i].sign(body).is_some())).unwrap_or(false);
    start();
    let passes = fault == Fault::None;
    assert_eq!(stays(|| assert_eq!(sign(0), passes)), passes || LEAVES.load(SeqCst));
    assert!(CALLS.load(SeqCst) == 2 && !SOUGHT.lock().unwrap().is_empty() && MARK.load(SeqCst) != passes);
    // The check leaves a signature in other forms too. The unwinding of a panic leaves frames of its own.
    start();
    let left = left::left(|| assert_eq!(sign(1), passes));
    assert!(passes || fault == Fault::Panic || left.wiped(), "{left:?}");
}

/// The seed, and the part K of the key that it gives, go with the erasure.
fn erased<B: Backend>() {
    static SEED: [u8; 32] = *b"these 32 bytes stand for a seed.";
    ct::wiping::<{ 256 << 10 }, _>(|| {
        let (mut public, mut secret) = ([0; KEY], Zeroizing::new(vec![0; Set::MlDsa65.sk_len()]));
        assert!(mldsa::sign::keygen(Set::MlDsa65, &SEED, &mut public, &mut secret));
        let pieces = SEED.as_chunks::<16>().0.iter().chain(secret[32..64].as_chunks().0);
        *SOUGHT.lock().unwrap() = pieces.map(|piece| !u128::from_le_bytes(*piece)).collect();
    });
    assert!(!stays(|| {}));
    let mut key = None;
    assert!(stays(|| key = Some(VoteSecret::<B>::from_seed(&SEED))));
    assert!(!stays(|| key.as_ref().unwrap().erase()));
}

/// One test, since the cases share the marks above.
#[test]
fn erased_keys_and_withheld_signatures_are_wiped() {
    erased::<Plain>();
    erased::<RustCrypto>();
    for (fault, body) in
        [(Fault::None, b"0"), (Fault::Unlike, b"1"), (Fault::Alike, b"2"), (Fault::Panic, b"3")]
    {
        case::<Plain>(fault, body);
    }
    for (fault, body) in [(Fault::Unlike, b"4"), (Fault::Alike, b"5")] {
        case::<AwsLc>(fault, body);
    }
    // The controls: the response as words, a copy in a dead frame and one in a freed block are seen.
    LEAVES.store(true, SeqCst);
    case::<Plain>(Fault::Alike, b"6");
    let piece =
        |byte: u8| core::array::from_fn::<u8, 4096, _>(|at| black_box(byte) ^ (at as u8).wrapping_mul(29));
    let turned =
        |byte: u8| u128::from_le_bytes(core::array::from_fn(|at| !byte ^ (at as u8).wrapping_mul(29)));
    *SOUGHT.lock().unwrap() = vec![turned(1)];
    assert!(!stays(|| {}));
    assert!(stays(|| _ = black_box(&piece(1))));
    *SOUGHT.lock().unwrap() = vec![turned(2)];
    assert!(stays(|| drop(black_box(
        (0..4096).map(|at| 2 ^ (at as u8).wrapping_mul(29)).collect::<Vec<u8>>()
    ))));
}
