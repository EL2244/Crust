//! A fault in signing ends signing under all vote keys of the process.

use chain_core::{KEY, SIGNATURE};
use chain_scheme::{Backend, Plain, mocks::parties};
use commonware_utils::test_rng;
use mldsa::{
    params::Set,
    sign::{SigningKey, keygen},
};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};

/// The number of calls of `sign` before the fault, and the mark, for each case.
static LEFT: [AtomicUsize; 6] = [const { AtomicUsize::new(2) }; 6];
static MARKS: [AtomicBool; 6] = [const { AtomicBool::new(false) }; 6];

/// After one good signature, case 0 spoils the nonce of the first computation and case 1 that of the second,
/// so that each signature still verifies. Case 2 flips one bit in both. Case 3 is case 0 on the common mark.
/// In case 4 the backend panics, once. In case 5 the library gives no signature in both computations.
#[derive(Clone, Debug)]
struct Faulty<const CASE: usize>;

impl<const CASE: usize> Backend for Faulty<CASE> {
    type Secret = <Plain as Backend>::Secret;
    type Public = <Plain as Backend>::Public;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        Plain::generate(seed)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        Plain::expand(key)
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        let left = LEFT[CASE].fetch_sub(1, SeqCst);
        let (first, second) = (left == 0, left == usize::MAX);
        assert!(CASE != 4 || !first, "the backend returns");
        if CASE == 5 && (first || second) {
            return Plain::sign(&of_another_set(), message);
        }
        let nonce = if CASE == 1 { second } else { first && CASE != 2 };
        let mut out = [0; SIGNATURE];
        assert!(secret.sign(&[], message, &[nonce as u8; 32], &mut out));
        out[100] ^= (CASE == 2 && (first || second)) as u8;
        out
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        Plain::verify(public, message, signature)
    }

    fn faulted() -> &'static AtomicBool {
        if CASE == 3 { Plain::faulted() } else { &MARKS[CASE] }
    }
}

/// A key of ML-DSA-44, under which the library gives no signature of ML-DSA-65.
fn of_another_set() -> Box<SigningKey> {
    let set = Set::MlDsa44;
    let (mut public, mut secret) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(keygen(set, &[1; 32], &mut public, &mut secret));
    Box::new(SigningKey::expand(set, &secret).unwrap())
}

fn case<const CASE: usize>() {
    let signers = || parties::<Faulty<CASE>, _>(&mut test_rng(), b"chain", 4).0.schemes;
    let before = signers();
    assert!(before[0].sign(b"good").is_some());
    assert!(before[0].sign(b"spoiled").is_none());
    // Neither this key, nor the same key loaded again, nor another key signs.
    for party in [&before[0], &signers()[0], &before[1]] {
        assert!(
            party.sign(b"good").is_none() && party.sign(b"spoiled").is_none() && party.sign(b"new").is_none()
        );
    }
}

#[test]
fn a_panic_in_signing_is_a_fault() {
    let signers = parties::<Faulty<4>, _>(&mut test_rng(), b"chain", 4).0.schemes;
    assert!(signers[0].sign(b"good").is_some());
    assert!(catch_unwind(AssertUnwindSafe(|| signers[0].sign(b"spoiled"))).is_err());
    assert!(signers[1].sign(b"new").is_none());
}

#[test]
fn no_signature_from_the_library_is_a_fault_and_no_panic() {
    assert!(Plain::sign(&of_another_set(), b"message") == [0; SIGNATURE]);
    case::<5>();
}

#[test]
fn each_fault_is_seen_and_lasts() {
    case::<0>();
    case::<1>();
    case::<2>();
    let plain = &parties::<Plain, _>(&mut test_rng(), b"chain", 4).0.schemes[2];
    assert!(plain.sign(b"one").is_some());
    case::<3>();
    assert!(plain.sign(b"two").is_none());
}
