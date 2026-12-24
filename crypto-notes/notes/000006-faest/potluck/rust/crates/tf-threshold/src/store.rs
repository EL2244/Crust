//! What the protocols need from a signer's storage.

use crate::{KeyShare, SecretBytes, Sid};
use faest::hash::Digest;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, MutexGuard};
use tf_net::{Error, Result};

/// The one-time state of one key share: for each presignature a secret, and the digest of the message
/// that it is bound to, if any.
///
/// **An implementation that breaks one of these rules can reveal the key.**
///
/// * Secrets are protected from reading and tampering as well as the key share is.
/// * Each call is atomic with respect to all users of the store.
/// * A change is never undone once its call has succeeded, whether by a crash, a restored backup or a
///   second copy of the store. Losing a presignature altogether is safe; losing only its binding is not.
///
/// It is up to the store's owner to erase secrets that are no longer needed. That includes all those made by
/// [other source code](crate::SOURCE_CHECKSUM), which the protocols refuse. They must never be converted.
pub trait Store {
    /// The [fingerprint](KeyShare::fingerprint) of the key share. Fails if the store is no longer usable.
    fn owner(&self) -> Result<[u8; 32]>;

    /// Adds unbound secrets. Fails if a sid is already present.
    fn insert(&self, secrets: &[(Sid, SecretBytes)]) -> Result<()>;

    /// The secret of `sid`, bound or not.
    fn read(&self, sid: Sid) -> Result<SecretBytes>;

    /// Binds `sid` to `digest`. Fails if it is absent or bound to another digest.
    fn bind(&self, sid: Sid, digest: Digest) -> Result<()>;
}

/// Fails unless `store` belongs to `key` and is usable.
pub(crate) fn check_store(store: &dyn Store, key: &KeyShare) -> Result<()> {
    if store.owner()? != key.fingerprint() {
        return Err(Error::Refused("the store belongs to another key share"));
    }
    Ok(())
}

const UNKNOWN: Error = Error::Refused("the presignature is unknown or has been erased");
const USED: Error = Error::Refused("the presignature was already used");

/// A [`Store`] that ends with the process. It is unsafe if the machine is resumed twice from one snapshot.
pub struct MemoryStore {
    owner: [u8; 32],
    /// The process that made the store. A forked child has its own copy of every record.
    process: u32,
    records: Mutex<BTreeMap<Sid, Record>>,
}

struct Record {
    bound: Option<Digest>,
    secret: SecretBytes,
}

impl MemoryStore {
    /// An empty store for `key`.
    pub fn new(key: &KeyShare) -> Self {
        Self { owner: key.fingerprint(), process: std::process::id(), records: Mutex::default() }
    }

    /// The presignatures that this signer has not used. A quorum without it may have used them.
    pub fn ready(&self) -> Vec<Sid> {
        self.lock().iter().filter(|(_, record)| record.bound.is_none()).map(|(&sid, _)| sid).collect()
    }

    /// Erases the secret of `sid`, if it is still here.
    pub fn discard(&self, sid: Sid) {
        self.lock().remove(&sid);
    }

    fn lock(&self) -> MutexGuard<'_, BTreeMap<Sid, Record>> {
        self.records.lock().expect("no user of the store panics")
    }

    fn records(&self) -> Result<MutexGuard<'_, BTreeMap<Sid, Record>>> {
        if self.process != std::process::id() {
            return Err(Error::Refused("the store was opened by another process"));
        }
        Ok(self.lock())
    }
}

impl Store for MemoryStore {
    fn owner(&self) -> Result<[u8; 32]> {
        self.records().map(|_| self.owner)
    }

    fn insert(&self, secrets: &[(Sid, SecretBytes)]) -> Result<()> {
        let (mut records, mut seen) = (self.records()?, BTreeSet::new());
        if secrets.iter().any(|(sid, _)| records.contains_key(sid) || !seen.insert(sid)) {
            return Err(Error::Refused("the session identifier is in use"));
        }
        for (sid, secret) in secrets {
            records.insert(*sid, Record { bound: None, secret: secret.clone() });
        }
        Ok(())
    }

    fn read(&self, sid: Sid) -> Result<SecretBytes> {
        self.records()?.get(&sid).map(|record| record.secret.clone()).ok_or(UNKNOWN)
    }

    fn bind(&self, sid: Sid, digest: Digest) -> Result<()> {
        let bound = *self.records()?.get_mut(&sid).ok_or(UNKNOWN)?.bound.get_or_insert(digest);
        (bound == digest).then_some(()).ok_or(USED)
    }
}
