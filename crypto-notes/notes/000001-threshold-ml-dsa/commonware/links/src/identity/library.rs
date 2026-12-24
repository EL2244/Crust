//! The identities under Commonware's traits. Each call hands over to a rule of the module above.

use super::*;
use bytes::BufMut;
use chain_scheme::{Backend, Plain};
use commonware_codec::{Buf, Error, FixedSize, Read, ReadExt, Write};
use commonware_cryptography::{BatchEntry, BatchVerifier, Recoverable, Signer, Verifier};
use commonware_formatting::Hex;
use commonware_math::algebra::Random;
use commonware_parallel::Strategy;
use commonware_utils::{Array, Span};
use core::fmt;
use rand_core::CryptoRng;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

/// The further traits that a type takes from its bytes alone.
macro_rules! array {
    ($type:ident, $size:expr) => {
        impl<L: Level> AsRef<[u8]> for $type<L> {
            fn as_ref(&self) -> &[u8] {
                self
            }
        }
        impl<L: Level> core::hash::Hash for $type<L> {
            fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
                self[..].hash(state);
            }
        }
        impl<L: Level> fmt::Debug for $type<L> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(self, f)
            }
        }
        impl<L: Level> Write for $type<L> {
            fn write(&self, buf: &mut impl BufMut) {
                buf.put_slice(self);
            }
        }
        impl<L: Level> FixedSize for $type<L> {
            const SIZE: usize = $size;
        }
        impl<L: Level> Span for $type<L> {}
        impl<L: Level> Array for $type<L> {}
    };
}

fn read_exact(buf: &mut impl Buf, len: usize) -> Result<Vec<u8>, Error> {
    if buf.remaining() < len {
        return Err(Error::EndOfBuffer);
    }
    let mut bytes = vec![0; len];
    buf.copy_to_slice(&mut bytes);
    Ok(bytes)
}

/// ML-DSA has no batch check, so each signature is verified alone, side by side.
fn verify_each<'a, P, T, F>(items: &'a [T], project: F, strategy: &impl Strategy) -> bool
where
    P: commonware_cryptography::PublicKey,
    T: Sync,
    F: Fn(usize, &'a T) -> BatchEntry<'a, P> + Sync,
{
    all_pass(&strategy.map_collect_vec(items.iter().enumerate(), |(i, item)| {
        let entry = project(i, item);
        let key = entry.public_key;
        key.verify(entry.namespace, entry.message, entry.signature)
    }))
}

/// Signs under the mark of the process. Identity keys and vote keys share it, so a fault under any key
/// ends signing under all.
fn marked<T>(sign: impl FnOnce(&mut bool) -> Option<T>) -> T {
    let mark = Plain::faulted();
    let before = mark.load(SeqCst);
    let mut faulted = before;
    // A panic that breaks off the signing is a fault too.
    struct Unwinding(&'static AtomicBool);
    impl Drop for Unwinding {
        fn drop(&mut self) {
            self.0.store(true, SeqCst);
        }
    }
    let unwinding = Unwinding(mark);
    let signature = sign(&mut faulted);
    core::mem::forget(unwinding);
    mark.fetch_or(faulted | signature.is_none(), SeqCst);
    assert!(!before, "signing has met a fault in this process");
    signature.expect("a fault in signing: the signature does not verify")
}

array!(PublicKey, L::KEY);

/// Logs and metrics show the name, since the key has thousands of digits.
impl<L: Level> fmt::Display for PublicKey<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.name().fmt(f)
    }
}

impl<L: Level> Read for PublicKey<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        read_exact(buf, Self::SIZE).map(Self::new)
    }
}

impl<L: Level> Verifier for PublicKey<L> {
    type Signature = Signature<L>;
    fn verify(&self, namespace: &[u8], message: &[u8], signature: &Signature<L>) -> bool {
        self.passes(namespace, message, signature)
    }
}

impl<L: Level> commonware_cryptography::PublicKey for PublicKey<L> {}

impl<L: Level> BatchVerifier for PublicKey<L> {
    fn verify_batch<'a, R, T, F>(_: &mut R, items: &'a [T], project: F, strategy: &impl Strategy) -> bool
    where
        R: CryptoRng,
        T: Sync,
        F: Fn(usize, &'a T) -> BatchEntry<'a, Self> + Sync,
    {
        verify_each(items, project, strategy)
    }
}

array!(Signature, L::SIGNATURE);

impl<L: Level> fmt::Display for Signature<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Hex(self))
    }
}

impl<L: Level> Read for Signature<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        read_exact(buf, Self::SIZE).map(Self::new)
    }
}

impl<L: Level> commonware_cryptography::Signature for Signature<L> {}

impl<L: Level> fmt::Debug for PrivateKey<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PrivateKey({})", self.0.public)
    }
}

impl<L: Level> Random for PrivateKey<L> {
    fn random(mut rng: impl CryptoRng) -> Self {
        ct::wiped!(4096, {
            let mut seed = Zeroizing::new([0; SEED]);
            rng.fill_bytes(&mut *seed);
            Self::new(&seed)
        })
    }
}

impl<L: Level> Signer for PrivateKey<L> {
    type Signature = Signature<L>;
    type PublicKey = PublicKey<L>;

    fn public_key(&self) -> PublicKey<L> {
        self.public()
    }

    fn sign(&self, namespace: &[u8], message: &[u8]) -> Signature<L> {
        marked(|faulted| self.signed(faulted, namespace, message))
    }
}

impl<L: Level> Write for PrivateKey<L> {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(self.seed());
    }
}

impl<L: Level> Read for PrivateKey<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        ct::wiped!(4096, {
            let seed = Zeroizing::new(<[u8; SEED]>::read(buf)?);
            Ok(Self::new(&seed))
        })
    }
}

impl<L: Level> FixedSize for PrivateKey<L> {
    const SIZE: usize = SEED;
}

impl<L: Level> commonware_cryptography::PrivateKey for PrivateKey<L> {}

array!(Name, NAME);

impl<L: Level> fmt::Display for Name<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Hex(self))
    }
}

impl<L: Level> Read for Name<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Self::new(<[u8; NAME]>::read(buf)?))
    }
}

impl<L: Level> Verifier for Name<L> {
    type Signature = NamedSignature<L>;
    fn verify(&self, namespace: &[u8], message: &[u8], signature: &NamedSignature<L>) -> bool {
        self.passes(namespace, message, signature)
    }
}

impl<L: Level> commonware_cryptography::PublicKey for Name<L> {}

impl<L: Level> BatchVerifier for Name<L> {
    fn verify_batch<'a, R, T, F>(_: &mut R, items: &'a [T], project: F, strategy: &impl Strategy) -> bool
    where
        R: CryptoRng,
        T: Sync,
        F: Fn(usize, &'a T) -> BatchEntry<'a, Self> + Sync,
    {
        verify_each(items, project, strategy)
    }
}

array!(NamedSignature, L::KEY + L::SIGNATURE);

impl<L: Level> fmt::Display for NamedSignature<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Hex(self))
    }
}

impl<L: Level> Read for NamedSignature<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        read_exact(buf, Self::SIZE).map(Self::new)
    }
}

impl<L: Level> commonware_cryptography::Signature for NamedSignature<L> {}

impl<L: Level> Recoverable for NamedSignature<L> {
    type PublicKey = Name<L>;
    fn recover_signer(&self, namespace: &[u8], message: &[u8]) -> Option<Name<L>> {
        self.signer(namespace, message)
    }
}

impl<L: Level> fmt::Debug for NamedKey<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "NamedKey({})", self.name)
    }
}

impl<L: Level> Random for NamedKey<L> {
    fn random(rng: impl CryptoRng) -> Self {
        PrivateKey::random(rng).into()
    }
}

impl<L: Level> Signer for NamedKey<L> {
    type Signature = NamedSignature<L>;
    type PublicKey = Name<L>;

    fn public_key(&self) -> Name<L> {
        self.public()
    }

    fn sign(&self, namespace: &[u8], message: &[u8]) -> NamedSignature<L> {
        marked(|faulted| self.signed(faulted, namespace, message))
    }
}

impl<L: Level> Write for NamedKey<L> {
    fn write(&self, buf: &mut impl BufMut) {
        self.key.write(buf);
    }
}

impl<L: Level> Read for NamedKey<L> {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        PrivateKey::read(buf).map(Self::from)
    }
}

impl<L: Level> FixedSize for NamedKey<L> {
    const SIZE: usize = SEED;
}

impl<L: Level> commonware_cryptography::PrivateKey for NamedKey<L> {}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    /// A key whose public half is that of another seed.
    fn spoiled() -> PrivateKey {
        let [own, other] = [1, 2].map(|seed| Arc::into_inner(PrivateKey::new(&[seed; SEED]).0).unwrap());
        PrivateKey(Arc::new(Private { public: other.public, ..own }))
    }

    #[test]
    fn a_signature_that_fails_its_check_sets_the_flag() {
        let mut faulted = false;
        assert!(
            PrivateKey::<MlDsa65>::new(&[1; SEED]).signed(&mut faulted, b"space", b"m").is_some() && !faulted
        );
        assert!(spoiled().signed(&mut faulted, b"space", b"m").is_none() && faulted);
        let mut faulted = false;
        assert!(NamedKey::from(spoiled()).signed(&mut faulted, b"space", b"m").is_none() && faulted);
    }

    /// The mark is common to the process, and no other test of this program reads it.
    #[test]
    fn a_fault_sets_the_mark_and_stops() {
        let signs = |key: PrivateKey| catch_unwind(AssertUnwindSafe(|| key.sign(b"space", b"m"))).is_ok();
        // A mark that another key sets during a signing stays.
        assert!(marked(|_| Some(!Plain::faulted().swap(true, SeqCst))));
        assert!(Plain::faulted().swap(false, SeqCst));
        // A panic that breaks off a signing sets it.
        assert!(catch_unwind(|| marked::<()>(|_| panic!("broken off"))).is_err());
        assert!(Plain::faulted().swap(false, SeqCst));
        // A signing that passes while another panic unwinds does not.
        struct Last;
        impl Drop for Last {
            fn drop(&mut self) {
                marked(|_| Some(()));
            }
        }
        let elsewhere = catch_unwind(|| {
            let _last = Last;
            panic!("elsewhere")
        });
        assert!(elsewhere.is_err() && !Plain::faulted().load(SeqCst));
        // A signing that breaks off while another panic unwinds does.
        struct Broken;
        impl Drop for Broken {
            fn drop(&mut self) {
                let _ = catch_unwind(|| marked::<()>(|_| panic!("broken off")));
            }
        }
        let elsewhere = catch_unwind(|| {
            let _broken = Broken;
            panic!("elsewhere")
        });
        assert!(elsewhere.is_err() && Plain::faulted().swap(false, SeqCst));
        assert!(signs(PrivateKey::new(&[1; SEED])) && !Plain::faulted().load(SeqCst));
        assert!(!signs(spoiled()) && Plain::faulted().load(SeqCst));
        assert!(!signs(PrivateKey::new(&[1; SEED])));
    }
}
