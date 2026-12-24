//! FrodoKEM through its public interface, under an allocator that reads each block as it is freed
//! and a random source that can be made to give known bytes.

use std::alloc::GlobalAlloc;
use std::alloc::Layout;
use std::alloc::System;
use std::cell::Cell;
use std::cell::RefCell;
use std::io::Read;
use fastfrodo::error::OpaqueError;
use fastfrodo::frodo::Algorithm;
use fastfrodo::frodo::DecapsulationKey;
use fastfrodo::frodo::EncapsulationKey;
use fastfrodo::frodo::FRODO_640_AES;
use fastfrodo::frodo::FRODO_640_SHAKE;
use fastfrodo::frodo::FRODO_976_AES;
use fastfrodo::frodo::FRODO_976_SHAKE;
use fastfrodo::frodo::FRODO_1344_AES;
use fastfrodo::frodo::FRODO_1344_SHAKE;
use fastfrodo::frodo::ephemeral;

const ALGORITHMS: [&Algorithm; 6] = [
    &FRODO_640_AES,
    &FRODO_640_SHAKE,
    &FRODO_976_AES,
    &FRODO_976_SHAKE,
    &FRODO_1344_AES,
    &FRODO_1344_SHAKE,
];
const EPHEMERAL: [&ephemeral::Algorithm; 6] = [
    &ephemeral::EFRODO_640_AES,
    &ephemeral::EFRODO_640_SHAKE,
    &ephemeral::EFRODO_976_AES,
    &ephemeral::EFRODO_976_SHAKE,
    &ephemeral::EFRODO_1344_AES,
    &ephemeral::EFRODO_1344_SHAKE,
];

const SEED: [u8; 112] = [0xc3; 112];

thread_local! {
    /// Whether freed blocks are read.
    static WATCH: Cell<bool> = const { Cell::new(false) };
    /// The blocks that were freed with a byte that is not zero.
    static DIRTY: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    /// The count of the blocks that were freed all zero.
    static CLEAN: Cell<usize> = const { Cell::new(0) };
    /// What every read of the source gives, in place of random bytes.
    static REPLAY: Cell<Option<[u8; 112]>> = const { Cell::new(None) };
    /// Whether a block that was read held eight bytes of [`SEED`] in a row.
    static SECRET_SEEN: Cell<bool> = const { Cell::new(false) };
    /// The bytes that this thread holds, and the most it has held.
    static HELD: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
}

struct Watching;

// SAFETY: every request goes to `System`, and a block is only read before it is freed.
unsafe impl GlobalAlloc for Watching {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let (now, most) = HELD.get();
        let now = now + layout.size().cast_signed();
        HELD.set((now, most.max(now)));
        // SAFETY: the caller's obligations are passed on. Zeroed, so that `dealloc` reads no
        // uninitialized byte.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let (now, most) = HELD.get();
        HELD.set((now - layout.size().cast_signed(), most));
        if WATCH.get() {
            // SAFETY: the block is live and of this size until the call below.
            let block = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            if block.windows(8).any(|w| w == &SEED[..8]) {
                SECRET_SEEN.set(true);
            }
            if block.iter().any(|&b| b != 0) {
                WATCH.set(false);
                DIRTY.with_borrow_mut(|blocks| blocks.push(block.to_vec()));
                WATCH.set(true);
            } else {
                CLEAN.set(CLEAN.get() + 1);
            }
        }
        // SAFETY: the caller's obligations are passed on.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Watching = Watching;

/// What `f` returns, the blocks it freed unwiped, and the count of those it
/// freed wiped.
fn watched<R>(f: impl FnOnce() -> R) -> (R, Vec<Vec<u8>>, usize) {
    CLEAN.set(0);
    WATCH.set(true);
    let r = f();
    WATCH.set(false);
    (r, DIRTY.take(), CLEAN.get())
}

fn entropy(out: &mut [u8]) -> Result<(), OpaqueError> {
    if let Some(bytes) = REPLAY.get() {
        out.copy_from_slice(&bytes[..out.len()]);
        return Ok(());
    }
    let watch = WATCH.replace(false);
    let read = std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(out));
    WATCH.set(watch);
    read.map_err(|_| OpaqueError)
}

/// Every test calls this first. The first call installs the source and has the crate read the
/// processor's features, which allocates on aarch64.
fn setup() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        fastfrodo::rng::install_entropy_source(entropy).unwrap();
        DecapsulationKey::generate(&FRODO_640_AES).unwrap();
    });
}

#[test]
fn freed_blocks_hold_no_secret() {
    setup();
    for (alg, eph) in ALGORITHMS.into_iter().zip(EPHEMERAL) {
        REPLAY.set(Some(SEED));
        let (dk, dirty, clean) = watched(|| DecapsulationKey::generate(alg).unwrap());
        REPLAY.set(None);
        assert!(dirty.is_empty() && clean >= 1);

        // A load of the draft's encoding frees nothing, and a refused one its wiped copy alone.
        let mut bytes = dk.expose_bytes().to_vec();
        let (read, dirty, clean) = watched(|| DecapsulationKey::from_bytes(alg, &bytes).unwrap());
        assert!(dirty.is_empty() && clean == 0);
        let (once, dirty, clean) =
            watched(|| ephemeral::DecapsulationKey::from_bytes(eph, &bytes).unwrap());
        assert!(dirty.is_empty() && clean == 0);
        let ((), dirty, clean) = watched(|| drop((read, once)));
        assert_eq!((dirty.len(), clean), (6, 2));
        let (st, _) = bytes[bytes.len() - alg.shared_secret_len() - 64..].split_at(64);
        assert!(!dirty.iter().any(|block| block.windows(64).any(|w| w == st)));
        // The last byte of the hash, then the last of the secret matrix.
        for at in [bytes.len() - 1, bytes.len() - alg.shared_secret_len() - 1] {
            bytes[at] ^= 0x10;
            let (refused, dirty, clean) = watched(|| {
                DecapsulationKey::from_bytes(alg, &bytes).is_err()
                    && ephemeral::DecapsulationKey::from_bytes(eph, &bytes).is_err()
            });
            assert!(refused && dirty.is_empty() && clean == 2);
            bytes[at] ^= 0x10;
        }

        let mut stored = dk.expose_seed().unwrap().to_vec();
        let (_loaded, dirty, clean) =
            watched(|| DecapsulationKey::from_seed(alg, &stored).unwrap());
        assert!(dirty.is_empty() && clean >= 1);

        // A refused key in the seed form was never published, so its public parts are wiped too.
        // What is left is the record that pointed to them, without pkh and seedA.
        let ek = dk.encapsulation_key();
        *stored.last_mut().unwrap() ^= 1;
        let (refused, dirty, clean) =
            watched(|| DecapsulationKey::from_seed(alg, &stored).is_err());
        assert!(refused && dirty.len() == 1 && dirty[0].len() < 1024 && clean >= 4);
        let pkh = &stored[stored.len() - alg.shared_secret_len()..][..8];
        assert!(
            !dirty[0]
                .windows(8)
                .any(|w| w == pkh || w == &ek.bytes()[..8])
        );

        let (ct, dirty, clean) = watched(|| ek.encapsulate_with(|_| ()).unwrap().0);
        assert!(dirty.is_empty() && clean >= 1);

        // At 640, decapsulation frees a copy of the unpacked B', which no key changes.
        let invalid = vec![0xff; alg.ciphertext_len()];
        let other = DecapsulationKey::generate(alg).unwrap();
        let copies = if alg.shared_secret_len() == 16 {
            vec![16 * 640]
        } else {
            vec![]
        };
        for c in [ct.as_ref(), &invalid] {
            let ((), dirty, clean) = watched(|| drop(dk.decapsulate(c).unwrap()));
            assert!(dirty.iter().map(Vec::len).eq(copies.iter().copied()) && clean >= 2);
            let ((), again, clean) = watched(|| other.decapsulate_with(c, |_| ()).unwrap());
            assert!(again == dirty && clean >= 2);
        }

        // The public key, its unpacked matrix and the record that points to them are not wiped,
        // except the seed in the record. The private key is the one clean block.
        let ((), dirty, clean) = watched(|| drop(dk));
        assert_eq!((dirty.len(), clean), (3, 1));

        REPLAY.set(Some(SEED));
        let dk = ephemeral::DecapsulationKey::generate(eph).unwrap();
        REPLAY.set(None);
        let c = &invalid[..eph.ciphertext_len()];
        let ((), dirty, clean) = watched(|| dk.decapsulate_with(c, |_| ()).unwrap());
        assert!(dirty.len() == 3 + copies.len() && clean >= 3);
        assert!(!SECRET_SEEN.get());
    }
}

#[test]
fn the_heap_stays_within_the_documented_bound() {
    setup();
    for alg in ALGORITHMS {
        let peak = |name: &str, f: &dyn Fn()| {
            HELD.set((0, 0));
            f();
            let most = HELD.get().1;
            println!("{} {name} holds {most} bytes", alg.name());
            assert!(most <= 240 * 1024);
        };
        let dk = DecapsulationKey::generate(alg).unwrap();
        let ek = dk.encapsulation_key();
        let ct = ek.encapsulate().unwrap().0;
        peak("generate", &|| drop(DecapsulationKey::generate(alg)));
        peak("load", &|| {
            drop(DecapsulationKey::from_bytes(alg, dk.expose_bytes()))
        });
        peak("seeds", &|| {
            drop(DecapsulationKey::from_seed(alg, dk.expose_seed().unwrap()))
        });
        peak("import", &|| {
            drop(EncapsulationKey::from_bytes(alg, ek.bytes()))
        });
        peak("encapsulate", &|| drop(ek.encapsulate()));
        peak("decapsulate", &|| drop(dk.decapsulate(ct.as_ref())));
    }
}

#[test]
fn the_drawn_bytes_are_the_ones_used() {
    setup();
    let draw: [u8; 112] = std::array::from_fn(|i| i as u8 + 1);
    let changed = |at: usize| {
        let mut bytes = draw;
        bytes[at] ^= 0x80;
        bytes
    };
    for (alg, eph) in ALGORITHMS.into_iter().zip(EPHEMERAL) {
        let sec = alg.shared_secret_len();
        REPLAY.set(Some(draw));
        let dk = DecapsulationKey::generate(alg).unwrap();
        assert_eq!(dk.expose_seed().unwrap()[..3 * sec + 16], draw[..3 * sec + 16]);
        assert_eq!(dk.expose_bytes()[..sec], draw[..sec]);
        let ek = dk.encapsulation_key();
        let (ct, k) = ek.encapsulate().unwrap();
        // The message comes first and the salt follows it.
        let salt = &ct.as_ref()[alg.ciphertext_len() - 2 * sec..];
        assert_eq!(salt, &draw[sec..3 * sec]);
        let secret = |draw: [u8; 112]| {
            REPLAY.set(Some(draw));
            ek.encapsulate_with(<[u8]>::to_vec).unwrap().1
        };
        assert_eq!(secret(draw), k.expose());
        for at in [0, sec - 1, sec, 3 * sec - 1, 3 * sec] {
            assert_eq!(secret(changed(at)) != k.expose(), at < 3 * sec);
        }

        // An eFrodoKEM key uses s, then a seed as long as s, then 16 bytes. The public key does
        // not depend on s.
        let public = |draw: [u8; 112]| {
            REPLAY.set(Some(draw));
            let dk = ephemeral::DecapsulationKey::generate(eph).unwrap();
            dk.encapsulation_key_bytes().to_vec()
        };
        let bytes = public(draw);
        for at in [sec - 1, sec, 2 * sec + 15, 2 * sec + 16] {
            assert_eq!(
                public(changed(at)) != bytes,
                (sec..2 * sec + 16).contains(&at)
            );
        }
        let secret = |draw: [u8; 112]| {
            REPLAY.set(Some(draw));
            let ek = ephemeral::EncapsulationKey::from_bytes(eph, &bytes).unwrap();
            ek.encapsulate_with(<[u8]>::to_vec).unwrap().1
        };
        let k = secret(draw);
        assert!(secret(changed(sec - 1)) != k && secret(changed(sec)) == k);
        REPLAY.set(None);
    }
}

#[test]
fn a_draw_with_an_unwritten_part_is_an_error() {
    setup();
    let alg = ALGORITHMS[0];
    let ek = DecapsulationKey::generate(alg).unwrap().encapsulation_key();
    for (at, len) in (0..7).map(|i| (16 * i, 16)).chain([(1, 16), (16, 15)]) {
        let mut draw = SEED;
        draw[at..at + len].fill(0);
        REPLAY.set(Some(draw));
        let refused = at % 16 == 0 && len == 16;
        assert_eq!(DecapsulationKey::generate(alg).is_err(), refused);
        assert_eq!(ek.encapsulate().is_err(), refused);
        REPLAY.set(None);
    }
}

#[test]
fn threads_share_keys() {
    setup();
    let alg = ALGORITHMS[0];
    let dk = DecapsulationKey::generate(alg).unwrap();
    let ek = EncapsulationKey::from_bytes(alg, dk.encapsulation_key().bytes()).unwrap();
    let invalid = vec![1; alg.ciphertext_len()];
    let rejected = dk.decapsulate_with(&invalid, <[u8]>::to_vec).unwrap();
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                for _ in 0..3 {
                    let (ct, k) = ek.encapsulate_with(<[u8]>::to_vec).unwrap();
                    let secret = |c: &[u8]| dk.decapsulate_with(c, <[u8]>::to_vec).unwrap();
                    assert!(secret(ct.as_ref()) == k && secret(&invalid) == rejected);
                }
            });
        }
    });
}
