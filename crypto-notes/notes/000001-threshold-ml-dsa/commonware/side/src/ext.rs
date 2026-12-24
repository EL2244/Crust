//! The calls into `chain-core` and `chain-scheme`, the source of coins, and what runs off the node's thread.

use crate::signer::{Coins, Seed, Voter};
use chain_core::{DIGEST, Digest, committee::Committee};
pub use chain_core::{ext::verify, list::check as check_list};
use chain_scheme::{Backend, Party};
use commonware_cryptography::PublicKey;
use commonware_utils::Participant;
use mldsa::Xof;
use rand_core::CryptoRng;
use std::any::Any;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use zeroize::Zeroizing;

/// A long computation, which runs off the node's thread.
pub struct Work(Box<dyn FnOnce() -> Done + Send>);

impl Work {
    pub fn new<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> Self {
        Self(Box::new(move || Done::new(run())))
    }

    pub fn run(self) -> Done {
        ct::wiped!(crate::actor::STACK, { (self.0)() })
    }
}

/// The result of a long computation.
pub struct Done(Box<dyn Any + Send>);

impl Done {
    pub fn new<T: Send + 'static>(value: T) -> Self {
        Self(Box::new(value))
    }

    /// The value, if it has this type.
    pub fn take<T: 'static>(self) -> Result<T, Self> {
        self.0.downcast().map(|value| *value).map_err(Self)
    }
}

/// The mark that signing has met a fault in this process, under any key.
#[derive(Clone, Copy)]
pub struct Mark(&'static AtomicBool);

impl Mark {
    pub fn new(flag: &'static AtomicBool) -> Self {
        Self(flag)
    }

    pub fn set(self) {
        self.0.store(true, SeqCst);
    }

    pub fn is_set(self) -> bool {
        self.0.load(SeqCst)
    }
}

/// No other crate can name this trait, so none can add a kind of [`Coins`].
pub trait Sealed {}

impl<R: CryptoRng + ?Sized> Sealed for &mut R {}

impl<R: CryptoRng + ?Sized> Coins for &mut R {
    fn seed(&mut self) -> Zeroizing<Seed> {
        let mut seed = Zeroizing::new([0; 64]);
        self.fill_bytes(&mut *seed);
        seed
    }

    fn serial(&mut self) -> u64 {
        self.next_u64()
    }
}

/// cSHAKE256 of `data` under `label`, cut at 48 bytes.
pub fn hash(label: &[u8], data: &[u8]) -> Digest {
    let mut out = [0; DIGEST];
    Xof::labelled(label).with(data).finish().squeeze(&mut out);
    out
}

impl<P: PublicKey, B: Backend> Voter for Party<P, B> {
    fn committee(&self) -> &Committee {
        self.voters().committee()
    }

    fn domain(&self) -> &Digest {
        self.voters().domain()
    }

    fn me(&self) -> Option<usize> {
        Some(Party::me(self)?.signer()?.into())
    }

    fn sign(&self, body: &[u8]) -> Option<Vec<u8>> {
        Some(Party::sign(self, body)?.1.as_ref().to_vec())
    }

    fn verify(&self, index: usize, body: &[u8], signature: &[u8]) -> bool {
        Party::verify(self, Participant::from_usize(index), body, signature)
    }

    fn mark(&self) -> Mark {
        Mark::new(B::faulted())
    }
}
