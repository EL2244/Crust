//! Two backends for chain-scheme: a machine that can fault while it signs, and a signer with fresh coins.
#![allow(dead_code)]

use chain_core::{KEY, SIGNATURE};
use chain_scheme::{Backend, Plain};
use mldsa::encode::{SecretParts, hint_weight, sig_encode, sk_decode};
use mldsa::ring::{
    add_assign, multiply_out, norm, ntt, reduce_once, signed_norm, sub_assign, vector_norm, vector_ntt,
};
use mldsa::round::{differences, high_bits, low_bits};
use mldsa::sample::{challenge, expand_a, expand_mask};
use mldsa::{Matrix, Set, Xof, hash};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

const SET: Set = Set::MlDsa65;

/// What goes wrong in Algorithm 7 of FIPS 204.
#[derive(Clone, Copy)]
pub enum Fault {
    /// One bit of one coefficient of the nonce y flips after ExpandMask. The signature still verifies.
    Cell { part: usize, place: usize, bit: u32 },
    /// One polynomial of y comes from a spoiled stream. The signature still verifies.
    Part(usize),
    /// One bit of mu flips after the seed of the nonces is formed. The signature does not verify.
    Mu(usize),
    /// The seed of the nonces leaves mu out, so all messages share their nonces.
    Unbound,
}

/// A fault on the machine that holds the key with this matrix seed.
#[derive(Clone, Copy)]
pub struct Strike {
    pub rho: [u8; 32],
    pub fault: Fault,
    /// The one attempt that it meets, or each attempt.
    pub attempt: Option<u32>,
    /// The number of computations that it spoils from now on.
    pub runs: u64,
}

thread_local! {
    static STRIKE: Cell<Option<Strike>> = const { Cell::new(None) };
    static RUNS: Cell<u64> = const { Cell::new(0) };
    static MARK: &'static AtomicBool = Box::leak(Box::default());
}

/// Sets or ends the fault.
pub fn strike(strike: Option<Strike>) {
    STRIKE.set(strike);
}

/// A new process starts with no mark.
pub fn new_process() {
    MARK.with(|mark| mark.store(false, SeqCst));
}

pub struct Key {
    a: Matrix,
    parts: SecretParts,
}

/// One attempt, as in the crate mldsa, with the fault.
fn attempt(
    key: &Key,
    mu: &[u8; 64],
    rho: &[u8; 64],
    n: u32,
    fault: Option<Fault>,
) -> Option<[u8; SIGNATURE]> {
    let p = SET.params();
    let (mut z, mut w, mut mu) = ([[0; 256]; 5], [[0; 256]; 6], *mu);
    expand_mask(SET, rho, n * 5, &mut z);
    match fault {
        Some(Fault::Cell { part, place, bit }) => z[part][place] = reduce_once(z[part][place] ^ (1 << bit)),
        Some(Fault::Part(part)) => {
            let (mut other, mut spoiled) = ([[0; 256]; 5], *rho);
            spoiled[0] ^= 1;
            expand_mask(SET, &spoiled, n * 5, &mut other);
            z[part] = other[part];
        }
        Some(Fault::Mu(bit)) => mu[bit / 8] ^= 1 << (bit % 8),
        Some(Fault::Unbound) => {
            expand_mask(SET, &Xof::shake256().with(&key.parts.key).digest64(), n * 5, &mut z);
        }
        None => {}
    }
    key.a.times(&z, &mut w);
    let c_tilde = hash::commitment_hash(SET, &mu, &w.map(|x| high_bits(SET, &x)));
    let mut c = challenge(SET, &c_tilde);
    ntt(&mut c);
    for s in 0..5 {
        add_assign(&mut z[s], &multiply_out(&c, &key.parts.s1[s]));
    }
    let mut low = 0;
    for r in 0..6 {
        sub_assign(&mut w[r], &multiply_out(&c, &key.parts.s2[r]));
        low = low.max(signed_norm(&low_bits(SET, &w[r])));
    }
    if vector_norm(&z, 5) >= p.gamma1 - p.beta || low >= p.gamma2 - p.beta {
        return None;
    }
    let (mut h, mut carry) = ([[false; 256]; 6], 0);
    for r in 0..6 {
        let ct0 = multiply_out(&c, &key.parts.t0[r]);
        carry = carry.max(norm(&ct0));
        let before = high_bits(SET, &w[r]);
        add_assign(&mut w[r], &ct0);
        h[r] = differences(&high_bits(SET, &w[r]), &before);
    }
    if carry >= p.gamma2 || hint_weight(&h, 6) > p.omega as u32 {
        return None;
    }
    let mut out = [0; SIGNATURE];
    sig_encode(SET, &c_tilde, &z, &h, &mut out).then_some(out)
}

/// Deterministic ML-DSA-65. With no fault it gives the bytes of the backend Plain. Checks never fault.
#[derive(Clone, Debug)]
pub struct Machine;

impl Backend for Machine {
    type Secret = Box<Key>;
    type Public = <Plain as Backend>::Public;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        let (mut public, mut secret) = ([0; KEY], vec![0; SET.sk_len()]);
        assert!(mldsa::keygen(SET, seed, &mut public, &mut secret));
        let mut parts = sk_decode(SET, &secret);
        vector_ntt(&mut parts.s1, 5);
        vector_ntt(&mut parts.s2, 6);
        vector_ntt(&mut parts.t0, 6);
        (Box::new(Key { a: expand_a(SET, &parts.rho), parts }), public)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        Plain::expand(key)
    }

    fn sign(key: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        let strike = STRIKE.get().filter(|s| s.rho == key.parts.rho && s.runs > 0);
        if let Some(s) = strike {
            STRIKE.set(Some(Strike { runs: s.runs - 1, ..s }));
        }
        let mu = hash::mu(&key.parts.tr, b"", message).unwrap();
        let rho = Xof::shake256().with(&key.parts.key).with(&[0; 32]).with(&mu).digest64();
        let fault = |n| strike.filter(|s| s.attempt.is_none_or(|a| a == n)).map(|s| s.fault);
        (0..1000).find_map(|n| attempt(key, &mu, &rho, n, fault(n))).expect("an attempt passes")
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        Plain::verify(public, message, signature)
    }

    fn faulted() -> &'static AtomicBool {
        MARK.with(|mark| *mark)
    }
}

/// The hedged variant of Sign. One value of rnd serves both computations of a new signature, so the two agree, and the
/// next signature gets another.
#[derive(Clone, Debug)]
pub struct Hedged;

impl Backend for Hedged {
    type Secret = <Plain as Backend>::Secret;
    type Public = <Plain as Backend>::Public;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        Plain::generate(seed)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        Plain::expand(key)
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        let rnd = Xof::shake256().with(&(RUNS.get() / 2).to_le_bytes()).digest32();
        RUNS.set(RUNS.get() + 1);
        let mut out = [0; SIGNATURE];
        assert!(secret.sign(&[], message, &rnd, &mut out));
        out
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        Plain::verify(public, message, signature)
    }

    fn faulted() -> &'static AtomicBool {
        MARK.with(|mark| *mark)
    }
}
