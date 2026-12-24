//! No block that a run frees holds a key, a share or a nonce that the crate keeps. The test forms these from
//! the seeds, and an allocator looks for them in each freed block.
#![allow(unsafe_code)]

mod common;

use commonware_codec::Encode;
use commonware_cryptography::bls12381::dkg::feldman_desmedt::deal_anonymous;
use commonware_cryptography::bls12381::primitives::group::Private;
use commonware_cryptography::bls12381::primitives::ops;
use commonware_cryptography::bls12381::primitives::sharing::Mode;
use commonware_cryptography::ed25519::PrivateKey;
use commonware_math::algebra::Random;
use commonware_utils::N3f1;
use curve25519_dalek::edwards::EdwardsPoint;
use curve25519_dalek::scalar::Scalar;
use harness::Meter;
use harness::seed::Seeds;
use rand_chacha::ChaCha20Rng;
use rand_chacha::rand_core::SeedableRng;
use sha2::{Digest, Sha512};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
use yardsticks::bls::{self, MinSig, Variant};
use yardsticks::frost_keygen::HostKey;
use yardsticks::{bls_keygen, frost};

const MOST: usize = 8;
static SOUGHT: [[AtomicU64; 2]; MOST] = [const { [const { AtomicU64::new(0) }; 2] }; MOST];
static COUNT: AtomicUsize = AtomicUsize::new(0);
/// Bit m is set once a freed block has held secret number m.
static FOUND: AtomicU64 = AtomicU64::new(0);

struct Seeking;
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let block = unsafe { std::slice::from_raw_parts(at, layout.size()) };
        for m in 0..COUNT.load(SeqCst) {
            let halves = SOUGHT[m].each_ref().map(|half| half.load(SeqCst).to_le_bytes());
            if block.windows(16).any(|bytes| bytes == halves.as_flattened()) {
                FOUND.fetch_or(1 << m, SeqCst);
            }
        }
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Seeking = Seeking;

/// The names of the secrets whose first 16 bytes stood in a block freed while f ran and its result was dropped.
fn freed<T>(secrets: &[(&'static str, [u8; 32])], f: impl FnOnce() -> T) -> Vec<&'static str> {
    for (slot, (_, secret)) in SOUGHT.iter().zip(secrets) {
        for (half, bytes) in slot.iter().zip(secret[..16].as_chunks::<8>().0) {
            half.store(u64::from_le_bytes(*bytes), SeqCst);
        }
    }
    FOUND.store(0, SeqCst);
    COUNT.store(secrets.len(), SeqCst);
    drop(f());
    COUNT.store(0, SeqCst);
    (0..secrets.len()).filter(|m| FOUND.load(SeqCst) >> m & 1 == 1).map(|m| secrets[m].0).collect()
}

fn hash(parts: &[&[u8]]) -> [u8; 64] {
    Sha512::digest(parts.concat()).into()
}

fn scalar(parts: &[&[u8]]) -> Scalar {
    Scalar::from_bytes_mod_order_wide(&hash(parts))
}

fn generator(parts: &[&[u8]]) -> ChaCha20Rng {
    ChaCha20Rng::from_seed(hash(parts)[..32].try_into().unwrap())
}

/// A secret of BLS as it lies in memory.
fn held(private: &Private) -> [u8; 32] {
    private.expose(|scalar| unsafe { *std::ptr::from_ref(scalar).cast() })
}

/// One test, since the allocator serves all threads.
#[test]
fn runs_free_no_kept_secret() {
    let seeds = Seeds::Fixed("freed");
    let seed = |purpose, party| seeds.get::<32>(purpose, party, 0);
    assert_eq!(freed(&[("planted", [3; 32])], || vec![3u8; 40]), ["planted"]);

    // FROST at 2 of 3, with the secrets of party 1.
    let hosts: Vec<_> = (0..3).map(|i| HostKey::new(&seed("host", i)).public()).collect();
    let session = hash(&[b"yardsticks/session", &2u16.to_le_bytes(), hosts.as_flattened()]);
    let draw = |i, k: u32| scalar(&[b"yardsticks/keygen", &seed("dealing", i), &session, &k.to_le_bytes()]);
    let share: Scalar = (0..3).map(|i| draw(i, 0) + draw(i, 1)).sum();
    let random = seeds.get::<64>("nonce", 0, 0);
    let nonce = |half| scalar(&[b"FROST-ED25519-SHA512-v1nonce", half, share.as_bytes()]);
    let secrets = [
        ("host key", scalar(&[b"yardsticks/host", &seed("host", 0)]).to_bytes()),
        ("coefficient", draw(0, 1).to_bytes()),
        ("share", share.to_bytes()),
        ("hiding nonce", nonce(&random[..32]).to_bytes()),
        ("binding nonce", nonce(&random[32..]).to_bytes()),
    ];
    let mut found = freed(&secrets, || common::frost(&mut Meter::new(3), 2, 3, 1, seeds).unwrap());
    // A list that grows moves the keys in it.
    let grown = || (0..9).map(|_| HostKey::new(&seed("host", 0))).filter(|_| true).collect::<Vec<_>>();
    found.extend(freed(&secrets, grown));

    let dealt = |k: u8| scalar(&[b"yardsticks/deal", &[5; 32], &[2, 0, 3, 0, k, 0]]);
    let secrets = [("dealt key", dealt(0).to_bytes()), ("dealt share", (dealt(0) + dealt(1)).to_bytes())];
    found.extend(freed(&secrets, || frost::deal(&[5; 32], 2, 3).unwrap()));

    // The ceremony of threshold BLS, without the shares that the library's calls handle.
    let signs = PrivateKey::random(generator(&[b"yardsticks/bls-host-signs", &seed("host", 0)]));
    let pads = |i| scalar(&[b"yardsticks/bls-host-pads", &seed("host", i)]);
    let shared = |i, j| EdwardsPoint::mul_base(&(pads(i) * pads(j))).compress().to_bytes();
    let mut hosts: Vec<_> = (0..3).map(|i| bls_keygen::HostKey::new(&seed("host", i)).public()).collect();
    hosts.sort();
    let (number, listed) = (0u64.to_le_bytes(), hosts.as_flattened());
    let session = hash(&[b"yardsticks/bls-ceremony", &[3, 0], listed, &number, &[2, 0], MinSig::MESSAGE]);
    let draws = |i: usize| hash(&[b"yardsticks/bls-polynomial", &seed("dealing", i), &session, &hosts[i]]);
    let secrets = [
        ("signing key", signs.encode()[..].try_into().unwrap()),
        ("key for pads", pads(0).to_bytes()),
        ("seed", seed("dealing", 0)),
        ("key of the first generator", draws(0)[..32].try_into().unwrap()),
        ("key of the second generator", draws(1)[..32].try_into().unwrap()),
        ("first shared point", shared(0, 1)),
        ("second shared point", shared(0, 2)),
        ("third shared point", shared(1, 2)),
    ];
    let run = || common::bls_threshold::<MinSig>(&mut Meter::new(3), 2, 3, 1, seeds).unwrap();
    found.extend(freed(&secrets, run));
    let key = || bls_keygen::HostKey::new(&seed("host", 0));
    found.extend(freed(&secrets, || (0..9).map(|_| key()).filter(|_| true).collect::<Vec<_>>()));

    // Dealt shares, from the moment at which the caller holds them.
    let rng = generator(&[b"yardsticks/bls-deal", &[5; 32], &[3, 0, 4, 0]]);
    let (_, dealt) = deal_anonymous::<MinSig, N3f1>(rng, Mode::NonZeroCounter, 4.try_into().unwrap());
    let secrets = [("first share", held(&dealt[0].private)), ("last share", held(&dealt[3].private))];
    let (_, shares) = bls::deal::<MinSig>(&[5; 32], 3, 4).unwrap();
    found.extend(freed(&secrets, || shares.into_iter().rev().collect::<Vec<_>>()));

    // Aggregate BLS.
    let key = ops::keypair::<_, MinSig>(&mut generator(&[b"yardsticks/bls-key", &seed("key", 0)])).0;
    let run = || common::bls_aggregate::<MinSig>(&mut Meter::new(3), 2, 3, 1, seeds).unwrap();
    found.extend(freed(&[("key", held(&key))], run));
    assert_eq!(found, [""; 0]);
}
