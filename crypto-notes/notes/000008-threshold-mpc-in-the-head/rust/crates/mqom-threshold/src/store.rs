//! A store for tests and examples.

use crate::{KeyShare, SecretBytes, Sid, Store};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, MutexGuard};
use tf_net::{Error, Result};

const UNKNOWN: Error = Error::Refused("the presignature is unknown or has been erased");

/// A [`Store`] that ends with the process. It is unsafe if the machine is resumed twice from one snapshot.
pub struct MemoryStore {
    owner: [u8; 32],
    /// The process that made the store. A forked child has its own copy of every record.
    process: u32,
    records: Mutex<Records>,
}

/// For each presignature the secret, and the digest that it is bound to.
type Records = BTreeMap<Sid, (SecretBytes, Option<[u8; 32]>)>;

impl MemoryStore {
    /// An empty store for `key`.
    pub fn new(key: &KeyShare) -> Self {
        Self { owner: key.fingerprint(), process: std::process::id(), records: Mutex::default() }
    }

    /// The number of presignatures that this signer has not used.
    pub fn unused(&self) -> Result<usize> {
        Ok(self.records()?.values().filter(|record| record.1.is_none()).count())
    }

    /// Erases the secret of `sid`.
    pub fn discard(&self, sid: Sid) -> Result<()> {
        self.records()?.remove(&sid).map(drop).ok_or(UNKNOWN)
    }

    fn records(&self) -> Result<MutexGuard<'_, Records>> {
        if self.process != std::process::id() {
            return Err(Error::Refused("the store was made by another process"));
        }
        Ok(self.records.lock().expect("no user of the store panics"))
    }
}

impl Store for MemoryStore {
    fn owner(&self) -> Result<[u8; 32]> {
        self.records().map(|_| self.owner)
    }

    fn insert(&self, secrets: &[(Sid, SecretBytes)]) -> Result<()> {
        let (mut records, mut seen) = (self.records()?, BTreeSet::new());
        if secrets.iter().any(|(sid, _)| records.contains_key(sid) || !seen.insert(sid)) {
            return Err(Error::Refused("the name of the presignature is in use"));
        }
        records.extend(secrets.iter().map(|(sid, secret)| (*sid, (secret.clone(), None))));
        Ok(())
    }

    fn read(&self, sid: Sid) -> Result<SecretBytes> {
        self.records()?.get(&sid).map(|record| record.0.clone()).ok_or(UNKNOWN)
    }

    fn bind(&self, sid: Sid, digest: [u8; 32]) -> Result<()> {
        let bound = *self.records()?.get_mut(&sid).ok_or(UNKNOWN)?.1.get_or_insert(digest);
        (bound == digest).then_some(()).ok_or(Error::Refused("the presignature was used for another message"))
    }
}
