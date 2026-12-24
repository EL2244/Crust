//! Keys of the tagged suites.

use super::{Error, Result, guarded, legacy};
use crate::scheme::{self, Dispatch, Scheme, Schemes, Shape};
use std::collections::HashSet;
use std::sync::Arc;
use crate::{Coins, Single, add_check, strip_check};
use sylvanite_pw::{harden::Record, host::Named, refs};
use zeroize::Zeroizing;

/// The scheme that a key reference names.
fn scheme(kref: &[u8]) -> Result<Scheme> {
    refs::code(kref)
        .and_then(Scheme::from_code)
        .ok_or(Error::UnknownKey)
}

/// Refuses a reference that is given twice.
pub(super) fn apart<'a>(mut refs: impl Iterator<Item = &'a [u8]>) -> Result<()> {
    let mut seen = HashSet::new();
    refs.all(|r| r.is_empty() || seen.insert(r)).then_some(()).ok_or(Error::Malformed)
}

/// The reference of the key that a stored record needs.
pub fn key_of(stored: &[u8]) -> Result<Vec<u8>> {
    Ok(Record::parse(legacy::split(stored).1)?.kref)
}

/// The service's secret key. Clones stop together at a fault.
#[derive(Clone)]
pub struct SecretKey {
    pub(super) kref: Vec<u8>,
    pub(super) shape: Shape,
    pub(super) key: Arc<scheme::Secret>,
}

impl SecretKey {
    fn new(key: scheme::Secret) -> Result<Self> {
        let kref = key.key_ref();
        Ok(SecretKey {
            shape: scheme(&kref)?.shape(),
            kref,
            key: key.into(),
        })
    }

    /// A new key of the suite V192T or P192T, and the public key to publish. Use it for hardening only.
    pub fn generate<S: Single>(rng: &mut impl Coins) -> Result<(Self, Vec<u8>)> {
        let (key, pk) = Scheme::from_code(S::ID).filter(|_| S::TAGGED).ok_or(Error::UnknownKey)?.generate(rng)?;
        Ok((Self::new(key)?, pk))
    }

    pub fn key_ref(&self) -> &[u8] {
        &self.kref
    }

    pub(super) fn named(self) -> Named<Self> {
        Named {
            kref: self.kref.clone(),
            key: self,
        }
    }

    /// With a check value against damage.
    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        let code = scheme(&self.kref).expect("checked").code();
        add_check(&guarded(|| Zeroizing::new([&[code][..], &self.key.to_bytes()].concat()))).expect("long enough")
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self> {
        let (code, sk) = strip_check(b)?.split_first().ok_or(Error::Malformed)?;
        Self::new(Dispatch::load(Scheme::from_code(*code).ok_or(Error::Malformed)?.code(), sk)?)
    }
}

/// A validated public key and its reference.
#[derive(Clone)]
pub struct Key {
    kref: Vec<u8>,
    short: Vec<u8>,
    pub(super) pk: scheme::Key,
}

impl Key {
    /// Checks the key's proof and that `kref` names it. The suite and the reference must not come from the channel
    /// that brought the key.
    pub fn validate<S: Single>(pk: &[u8], kref: &[u8]) -> Result<Self> {
        if scheme(kref)?.code() != S::ID {
            return Err(Error::UnknownKey);
        }
        Ok(Key {
            pk: Dispatch::validate(S::ID, pk, kref)?,
            short: Dispatch::shorten(S::ID, pk)?,
            kref: kref.to_vec(),
        })
    }

    pub fn key_ref(&self) -> &[u8] {
        &self.kref
    }

    /// The form to keep at the web server.
    pub fn to_stored(&self) -> Vec<u8> {
        refs::stored(&self.kref, &self.short).expect("checked")
    }

    /// Checks no proof: the bytes must come from `to_stored` through storage that only this party writes.
    /// Refuses a key that was validated under other parameters.
    pub fn from_stored(b: &[u8]) -> Result<Self> {
        let (kref, short) = refs::unstore(b)?;
        Ok(Key {
            pk: Dispatch::from_short(scheme(kref)?.code(), short, kref)?,
            short: short.to_vec(),
            kref: kref.to_vec(),
        })
    }

    pub(super) fn named(self) -> Named<Self> {
        Named {
            kref: self.kref.clone(),
            key: self,
        }
    }
}
