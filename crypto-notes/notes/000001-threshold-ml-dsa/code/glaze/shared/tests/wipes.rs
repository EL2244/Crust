//! A refused list of masked entries leaves no entry in a freed block, a refused list of seeds no seed, and round 1 or a
//! signature no encoded key that it forms again.
use mldsa::keccak::Xof;
use pingo::seeds::Seeds;
use pingo::wire::{pack_masked, unpack_masked};
use pingo::{ext, keygen, params};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

const MARK: i128 = 0x5a3c_96a5_c3f0_1e2d;
static SEEN: AtomicUsize = AtomicUsize::new(0);
const BOTH: usize = ext::IDENTITY + ext::KEM;
static KEY: OnceLock<Vec<u8>> = OnceLock::new();
static KEYS: AtomicUsize = AtomicUsize::new(0);
const SEED: [u8; 32] = [0xc3; 32];
static SEEDS: AtomicUsize = AtomicUsize::new(0);

struct Search;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments. A block is read only while it is still
// owned, at the sizes of the lists and of keys, and blocks start as zeros.
unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        if (block.size(), block.align()) == (37 * 16, align_of::<i128>()) {
            let values = unsafe { std::slice::from_raw_parts(at.cast::<i128>(), 37) };
            SEEN.fetch_add(values.iter().filter(|&&x| x == MARK).count(), Relaxed);
        }
        if let (ext::IDENTITY | ext::KEM | BOTH, Some(key)) = (block.size(), KEY.get()) {
            let bytes = unsafe { std::slice::from_raw_parts(at, block.size()) };
            KEYS.fetch_add(usize::from(key.starts_with(bytes) || key.ends_with(bytes)), Relaxed);
        }
        if (block.size(), block.align()) == (7 * 32, 1) {
            let seeds = unsafe { std::slice::from_raw_parts(at.cast::<[u8; 32]>(), 7) };
            SEEDS.fetch_add(seeds.iter().filter(|&&x| x == SEED).count(), Relaxed);
        }
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

#[test]
fn a_set_padding_bit_frees_no_entry() {
    let (sizes, mut bytes) = ([9u8; 37], Vec::new());
    pack_masked(&[MARK; 37], &sizes, 57, &mut bytes);
    drop(unpack_masked(&bytes, &sizes, 57).unwrap());
    assert_eq!(SEEN.swap(0, Relaxed), 37, "the control: a list that is dropped as it stands");
    *bytes.last_mut().unwrap() |= 0x80;
    assert!(unpack_masked(&bytes, &sizes, 57).is_err());
    assert_eq!(SEEN.load(Relaxed), 0);
}

/// Seven seeds fit one corrupt place among eight.
#[test]
fn refused_seeds_are_wiped() {
    drop(std::hint::black_box(vec![SEED; 7]));
    assert_eq!(SEEDS.swap(0, Relaxed), 7, "the control: a list that is dropped as it stands");
    for (t, f, me, taken) in
        [(8, 1, 0, true), (18, 1, 0, false), (8, 1, 8, false), (8, 8, 0, false), (5, 2, 0, false)]
    {
        assert_eq!(Seeds::new(&Vec::from_iter(0..t), f, me, vec![SEED; 7]).is_some(), taken);
        assert_eq!(SEEDS.load(Relaxed), 0, "{t} {f} {me}");
    }
}

/// Round 1 and the signer form keys again, and a fault there would leave other keys beside the listed ones. The search
/// reads encoded keys.
#[test]
fn a_key_that_is_formed_again_is_wiped() {
    let keys: Vec<_> = (0..5).map(|i| keygen::enrol(&[i; 64])).collect();
    let description = keygen::describe(&params::row(5, 5, 3).unwrap(), &keys).unwrap();
    let seed = Xof::labelled(b"pingo/enrol-identity").with(&[3; 64]).digest32();
    let kem = KEY.get_or_init(|| keys[3].clone())[ext::IDENTITY..].to_vec();
    drop((ext::identity(&seed), kem, keys));
    assert_eq!(KEYS.swap(0, Relaxed), 3, "the control: keys that are dropped as they stand");
    assert!(
        keygen::KeyGen::start(&[3; 64], &keygen::digest(&description), 3, &description, &[0; 64]).is_ok()
    );
    assert!(ext::sign(&seed, b"test", b"message", &[0; 32]).is_some());
    assert_eq!(KEYS.load(Relaxed), 0);
}
