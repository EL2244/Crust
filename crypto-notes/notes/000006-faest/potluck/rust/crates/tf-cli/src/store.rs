//! An example of a [`Store`]: one locked file.
//!
//! Using a presignature for two messages reveals the signing key, so a record is erased or bound to
//! its message on disk before anything derived from it is sent. A crash can lose a presignature but
//! cannot free one for another message.
//!
//! No file format can detect that the file, or part of it, was replaced by an earlier copy. **The
//! store must be excluded from backups and snapshots.**
//!
//! Opening the file erases every record that a program built from other sources wrote.
//!
//! A record is as secret as a key share: a quorum's records for one presignature give the key.

use faest::hash::Digest;
use std::collections::{HashMap, HashSet};
use std::fs::{File, Metadata, OpenOptions, TryLockError};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard};
use tf_core::{ct, shake::tagged_hash};
use tf_net::{Error, Result};
use tf_threshold::{KeyShare, SOURCE_CHECKSUM, SecretBytes, Sid, Store};

/// The file is an array of slots of one disk sector each: sid, whether it is bound, the digest it is
/// bound to, length, secret, zeros, checksum. A slot with a wrong checksum is free, and erased slots
/// are all zeros. The first slot names the key share instead of a sid.
const SLOT: usize = 512;
const CHECKSUM_AT: usize = SLOT - 32;

/// The longest secret that fits in a slot.
const MAX_SECRET: usize = CHECKSUM_AT - (32 + 1 + 32 + 2);

const UNKNOWN: Error = Error::Refused("the presignature is unknown or has been erased");
const USED: Error = Error::Refused("the presignature was already used");

struct Record {
    slot: u64,
    bound: Option<Digest>,
    secret: SecretBytes,
}

/// The presignature secrets that belong to one key share. Threads can share a store.
///
/// Its size follows the stock and not the number of signatures made. It needs no list of past sids,
/// because each sid depends on a fresh nonce of this party.
pub struct FileStore {
    owner: [u8; 32],
    /// The process that opened the store. A forked child has its own copy of every record.
    process: u32,
    state: Mutex<State>,
}

struct State {
    file: File,
    path: PathBuf,
    /// The number of slots after the first.
    slots: u64,
    free: Vec<u64>,
    records: HashMap<Sid, Record>,
    /// Set while a write is unconfirmed, and so for good if one fails: a failed `fsync` can drop the
    /// data and let the next one succeed.
    failed: bool,
}

impl State {
    fn write(&mut self, slots: impl IntoIterator<Item = (u64, SecretBytes)>) -> Result<()> {
        self.failed = true;
        for (slot, bytes) in slots {
            self.file.write_all_at(&bytes, slot * SLOT as u64)?;
        }
        self.file.sync_data()?;
        // If another file has taken this one's place, even an equal copy, a restart would undo the write.
        let identity = |metadata: Metadata| (metadata.dev(), metadata.ino());
        if self.path.metadata().map(identity).ok() != Some(identity(self.file.metadata()?)) {
            return Err(Error::Refused("the store was moved or replaced while it was open"));
        }
        self.failed = false;
        Ok(())
    }

    /// Durably removes those of `sids` that are present.
    fn erase(&mut self, sids: &[Sid]) -> Result<()> {
        let records: Vec<_> = sids.iter().filter_map(|sid| self.records.remove(sid)).collect();
        if !records.is_empty() {
            self.write(records.iter().map(|record| (record.slot, SecretBytes::from(vec![0; SLOT]))))?;
            self.free.extend(records.iter().map(|record| record.slot));
        }
        Ok(())
    }
}

impl FileStore {
    /// Opens or creates the file at `path` and locks it against every other `FileStore`.
    pub fn open(path: impl AsRef<Path>, key: &KeyShare) -> Result<Self> {
        let file =
            OpenOptions::new().read(true).write(true).create(true).truncate(false).mode(0o600).open(&path)?;
        file.try_lock().map_err(|error| match error {
            TryLockError::WouldBlock => Error::Refused("the store is already open"),
            TryLockError::Error(error) => Error::Io(error),
        })?;
        let state = State {
            file,
            path: std::path::absolute(&path)?,
            slots: 0,
            free: Vec::new(),
            records: HashMap::new(),
            failed: false,
        };
        let store = Self { owner: key.fingerprint(), process: std::process::id(), state: Mutex::new(state) };
        store.load(path.as_ref())?;
        Ok(store)
    }

    fn load(&self, path: &Path) -> Result<()> {
        let state = &mut *self.state();
        let (file, header) = (&state.file, self.encode(&self.owner, None, &[]));
        if file.metadata()?.len() == 0 {
            file.write_all_at(&header, 0)?;
            file.sync_all()?;
            if let Some(directory) = path.canonicalize()?.parent() {
                File::open(directory)?.sync_all()?;
            }
        }

        let mut buffer = SecretBytes::from(vec![0; SLOT]);
        file.read_exact_at(&mut buffer, 0)?;
        if *buffer != *header {
            return Err(Error::Refused("the store is damaged or belongs to another key share"));
        }
        // An incomplete last slot is padded, so that it is read and erased like any other damaged slot.
        state.slots = file.metadata()?.len().div_ceil(SLOT as u64) - 1;
        file.set_len((state.slots + 1) * SLOT as u64)?;
        let mut damaged = Vec::new();
        for slot in 1..=state.slots {
            file.read_exact_at(&mut buffer, slot * SLOT as u64)?;
            // A damaged slot is an interrupted write. Its presignature is lost, but its secret may remain.
            let Some((sid, record)) = self.decode(slot, &buffer) else {
                if !ct::eq(&buffer, &[0; SLOT]) {
                    damaged.push(slot);
                }
                state.free.push(slot);
                continue;
            };
            if state.records.insert(sid, record).is_some() {
                return Err(Error::Refused("the store holds a session twice"));
            }
        }
        if !damaged.is_empty() {
            state.write(damaged.into_iter().map(|slot| (slot, SecretBytes::from(vec![0; SLOT]))))?;
        }
        Ok(())
    }

    /// The presignatures that this signer has not used. A quorum without it may have used them.
    pub fn ready(&self) -> Vec<Sid> {
        self.list(|record| record.bound.is_none())
    }

    /// The presignatures whose secrets are still here, used or not.
    pub fn held(&self) -> Vec<Sid> {
        self.list(|_| true)
    }

    /// The number of presignatures that are [`held`](Self::held).
    pub fn count(&self) -> usize {
        self.state().records.len()
    }

    fn list(&self, wanted: impl Fn(&Record) -> bool) -> Vec<Sid> {
        let slot_and_sid = |(sid, record): (&Sid, &Record)| wanted(record).then_some((record.slot, *sid));
        let mut found: Vec<_> = self.state().records.iter().filter_map(slot_and_sid).collect();
        found.sort_unstable();
        found.into_iter().map(|(_, sid)| sid).collect()
    }

    /// Durably erases the secrets of those of `sids` that are still here.
    pub fn discard(&self, sids: &[Sid]) -> Result<()> {
        self.checked()?.erase(sids)
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().expect("no user of the store panics")
    }

    fn checked(&self) -> Result<MutexGuard<'_, State>> {
        if self.process != std::process::id() {
            return Err(Error::Refused("the store was opened by another process"));
        }
        Some(self.state())
            .filter(|state| !state.failed)
            .ok_or(Error::Refused("an earlier write to the store failed"))
    }

    fn checksum(&self, body: &[u8]) -> [u8; 32] {
        // The first slot outlasts an upgrade. The others then count as damaged, and so are erased.
        let sources = if body.starts_with(&self.owner) { None } else { Some(SOURCE_CHECKSUM.as_bytes()) };
        tagged_hash("threshold-faest store slot", &[&[&self.owner, body], sources.as_slice()].concat())
            .bytes()
    }

    fn encode(&self, sid: &Sid, bound: Option<Digest>, secret: &[u8]) -> SecretBytes {
        let length = (secret.len() as u16).to_le_bytes();
        let rest = &[0; SLOT][..MAX_SECRET.checked_sub(secret.len()).expect("the secret fits") + 32];
        let mut slot =
            [&sid[..], &[bound.is_some().into()], &bound.unwrap_or_default(), &length, secret, rest].concat();
        let (body, checksum) = slot.split_at_mut(CHECKSUM_AT);
        checksum.copy_from_slice(&self.checksum(body));
        SecretBytes::from(slot)
    }

    fn decode(&self, slot: u64, bytes: &[u8]) -> Option<(Sid, Record)> {
        let (body, checksum) = bytes.split_at(CHECKSUM_AT);
        let (sid, rest) = body.split_first_chunk()?;
        let (&[is_bound, digest @ ..], rest) = rest.split_first_chunk::<33>()?;
        let (length, rest) = rest.split_first_chunk()?;
        let secret = SecretBytes::from(rest.get(..u16::from_le_bytes(*length).into())?.to_vec());
        let record = Record { slot, bound: (is_bound != 0).then_some(digest), secret };
        ct::eq(checksum, &self.checksum(body)).then_some((*sid, record))
    }
}

impl Store for FileStore {
    fn owner(&self) -> Result<[u8; 32]> {
        self.checked().map(|_| self.owner)
    }

    fn insert(&self, secrets: &[(Sid, SecretBytes)]) -> Result<()> {
        let (state, mut seen) = (&mut *self.checked()?, HashSet::new());
        if secrets.iter().any(|(sid, _)| state.records.contains_key(sid) || !seen.insert(sid)) {
            return Err(Error::Refused("the session identifier is in use"));
        }
        if secrets.iter().any(|(_, secret)| secret.len() > MAX_SECRET) {
            return Err(Error::Refused("the presignature's secret is too long for the store"));
        }
        let mut slots = Vec::new();
        for (sid, secret) in secrets {
            let slot = state.free.pop().unwrap_or(state.slots + 1);
            state.slots = state.slots.max(slot);
            state.records.insert(*sid, Record { slot, bound: None, secret: secret.clone() });
            slots.push((slot, self.encode(sid, None, secret)));
        }
        state.write(slots)
    }

    fn read(&self, sid: Sid) -> Result<SecretBytes> {
        self.checked()?.records.get(&sid).map(|record| record.secret.clone()).ok_or(UNKNOWN)
    }

    fn bind(&self, sid: Sid, digest: Digest) -> Result<()> {
        let mut state = self.checked()?;
        let record = state.records.get_mut(&sid).ok_or(UNKNOWN)?;
        if *record.bound.get_or_insert(digest) != digest {
            return Err(USED);
        }
        // A repeat is written too: a crashed process may have left the binding in the page cache only.
        let slot = (record.slot, self.encode(&sid, record.bound, &record.secret));
        state.write([slot])
    }
}

#[cfg(test)]
mod tests;
