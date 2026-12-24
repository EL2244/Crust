//! ML-DSA by a library that the run chooses, with each call charged to the simulated clock.
use crate::cpu;
use chain_core::{KEY, SIGNATURE};
use chain_scheme::{Backend, Plain, RustCrypto};
use commonware_cryptography::{Hasher, Sha256, sha256};
use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
};

/// The implementations of ML-DSA that a run can take.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Library {
    /// The portable crate of this repository.
    Plain,
    /// The crate ml-dsa.
    RustCrypto,
}

impl Library {
    /// All libraries.
    pub const ALL: [Self; 2] = [Self::Plain, Self::RustCrypto];

    /// The name in rows and tables.
    pub fn name(self) -> &'static str {
        ["plain", "ml-dsa"][self as usize]
    }

    /// Keys that the calling thread makes from now on belong to this library.
    pub fn choose(self) {
        LIBRARY.set(self);
        LAST.set(None);
    }

    /// Measures one verification, under 64 keys in turn, and the shares of signing times.
    pub fn measure(self) -> (f64, [f64; 16]) {
        self.choose();
        // The count behind `spent` rests here, since its readings of the clock would enter each timed call.
        let counted = SPENT.take();
        let keys: Vec<_> = (0..64).map(|seed| Chosen::generate(&[seed; 32])).collect();
        let publics: Vec<_> = keys.iter().map(|key| Chosen::expand(&key.1)).collect();
        let (mut sign, mut verify) = (Vec::new(), Vec::new());
        for round in 0..16 {
            let message = [round; 140];
            let mut timed = |key: &(Secret, _)| {
                let start = cpu::thread_time();
                let signature = Chosen::sign(&key.0, &message);
                sign.push(cpu::thread_time() - start);
                signature
            };
            let signatures: Vec<_> = keys.iter().map(&mut timed).collect();
            for (public, signature) in publics.iter().zip(signatures) {
                let start = cpu::thread_time();
                assert!(Chosen::verify(public, &message, &signature));
                verify.push(cpu::thread_time() - start);
            }
        }
        assert!(SPENT.replace(counted).is_none());
        sign.sort();
        verify.sort();
        (verify[512] as f64, std::array::from_fn(|i| sign[64 * i..][..64].iter().sum::<u64>() as f64 / 64.0))
    }
}

/// The place of a key, a message, and the signature.
type Signed = ((usize, Vec<u8>), [u8; SIGNATURE]);

thread_local! {
    static LIBRARY: Cell<Library> = const { Cell::new(Library::Plain) };
    static SPENT: Cell<Option<u64>> = const { Cell::new(None) };
    static LAST: Cell<Option<Signed>> = const { Cell::new(None) };
    static PASSED: RefCell<HashMap<Vec<u8>, Vec<u8>>> = RefCell::default();
}

/// This thread's time in sign and verify since it first asked, but not under a table or `Library::measure`.
pub fn spent() -> u64 {
    SPENT.set(Some(SPENT.get().unwrap_or(0)));
    SPENT.get().unwrap_or(0)
}

fn timed<T>(call: impl FnOnce() -> T) -> T {
    let Some(before) = SPENT.get() else { return call() };
    let start = cpu::thread_time();
    let value = call();
    // Reading the clock takes time too, and one reading lies outside the span.
    let end = cpu::thread_time();
    SPENT.set(Some(before + end - start + 2 * (cpu::thread_time() - end)));
    value
}

/// The library of the run. Where work is charged by a table, the validators of a run share the results
/// of verifications, since each would compute the same, and a repeated signature is computed once.
#[derive(Clone, Debug)]
pub struct Chosen;

/// A signing key of the chosen library.
pub enum Secret {
    /// A key of the portable crate.
    Plain(<Plain as Backend>::Secret),
    /// A key of the crate ml-dsa.
    RustCrypto(Box<<RustCrypto as Backend>::Secret>),
}

/// A call that verifies under one key.
type Check = Box<dyn Fn(&[u8], &[u8]) -> bool + Send + Sync>;

fn check<B: Backend<Public: 'static>>(key: &[u8; KEY]) -> Check {
    let public = B::expand(key);
    Box::new(move |message, signature| B::verify(&public, message, signature))
}

impl Backend for Chosen {
    type Secret = Secret;
    type Public = (Check, sha256::Digest);

    fn generate(seed: &[u8; 32]) -> (Secret, [u8; KEY]) {
        if LIBRARY.get() == Library::RustCrypto {
            let (secret, public) = RustCrypto::generate(seed);
            return (Secret::RustCrypto(Box::new(secret)), public);
        }
        let (secret, public) = Plain::generate(seed);
        (Secret::Plain(secret), public)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        let check = [check::<Plain>, check::<RustCrypto>][LIBRARY.get() as usize];
        (check(key), Sha256::hash(&[key]))
    }

    fn sign(secret: &Secret, message: &[u8]) -> [u8; SIGNATURE] {
        let sign = || match secret {
            Secret::Plain(secret) => Plain::sign(secret, message),
            Secret::RustCrypto(secret) => RustCrypto::sign(secret, message),
        };
        let Some(units) = cpu::table() else { return timed(sign) };
        // The number of attempts follows from the message, which names the signer. So does the share.
        cpu::charge_time(units.sign[Sha256::hash(&[message])[0] as usize % 16] as u64);
        let (last, about) = (LAST.take(), (std::ptr::from_ref(secret).addr(), message.to_vec()));
        let signature = last.filter(|last| last.0 == about).map_or_else(sign, |last| last.1);
        LAST.set(Some((about, signature)));
        signature
    }

    fn verify((check, key): &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        let Some(units) = cpu::table() else { return timed(|| check(message, signature)) };
        cpu::charge_time(units.verify as u64);
        let about = [key, message].concat();
        PASSED.with_borrow_mut(|passed| {
            if passed.get(&about).is_some_and(|known| known == signature) {
                return true;
            }
            if passed.len() == 20_000 {
                passed.clear();
            }
            let valid = check(message, signature);
            if valid {
                passed.insert(about, signature.to_vec());
            }
            valid
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_measure_of_a_library_is_not_counted_as_spent() {
        let key = Chosen::generate(&[1; 32]);
        let start = spent();
        Chosen::sign(&key.0, b"m");
        let before = spent();
        Library::Plain.measure();
        assert!(before > start && spent() == before);
    }
}
