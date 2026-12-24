//! A [`Store`] in one locked file, which **must be excluded from backups and snapshots**.
//!
//! A record is bound to its message on disk before round 1 answers. A crash can lose a presignature
//! but cannot free one for another message. Restoring an older copy can, which reveals the key. A
//! record is as secret as a key share.

use mqom_threshold::{KeyShare, SOURCES, SecretBytes, Sid, Store};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fs::{File, Metadata, OpenOptions};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use tf_core::{ct, shake::tagged_hash};
use tf_net::{Error, Result};

/// The file is an array of slots: sid, whether it is bound, the digest it is bound to, length, secret,
/// zeros, checksum. A slot with a wrong checksum is free. The first slot names the key share.
const SLOT: usize = 1024;
const HEAD: usize = 32 + 1 + 32 + 2;
const CHECKSUM_AT: usize = SLOT - 32;

const UNKNOWN: Error = Error::Refused("the presignature is unknown or has been erased");
const FAILED: Error = Error::Refused("an earlier write to the store failed");

struct Record {
    slot: u64,
    bound: Option<[u8; 32]>,
    secret: SecretBytes,
}

pub struct FileStore {
    owner: [u8; 32],
    state: RefCell<State>,
}

struct State {
    file: File,
    path: PathBuf,
    slots: u64,
    free: Vec<u64>,
    records: HashMap<Sid, Record>,
    /// Stays set if a write fails: a failed `fsync` can drop the data and let the next one succeed.
    failed: bool,
}

impl State {
    fn write(&mut self, slots: impl IntoIterator<Item = (u64, SecretBytes)>) -> Result<()> {
        if std::mem::replace(&mut self.failed, true) {
            return Err(FAILED);
        }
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
}

fn erased() -> SecretBytes {
    vec![0; SLOT].into()
}

impl FileStore {
    /// Opens or creates the file at `path` and locks it.
    pub fn open(path: &Path, key: &KeyShare) -> Result<Self> {
        let file =
            OpenOptions::new().read(true).write(true).create(true).truncate(false).mode(0o600).open(path)?;
        file.try_lock().map_err(|_| Error::Refused("the store is in use by another process"))?;
        let owner = key.fingerprint();
        let header = encode(&owner, &owner, None, &[]);
        if file.metadata()?.len() == 0 {
            file.write_all_at(&header, 0)?;
            file.sync_all()?;
            File::open(path.with_file_name("."))?.sync_all()?;
        }
        // An incomplete last slot is padded, so that it is erased like any other damaged slot.
        let slots = file.metadata()?.len().div_ceil(SLOT as u64);
        file.set_len(slots * SLOT as u64)?;
        let path = std::path::absolute(path)?;
        let mut state = State { file, path, slots, free: Vec::new(), records: HashMap::new(), failed: false };
        let (mut buffer, mut damaged) = (erased(), Vec::new());
        for slot in 0..slots {
            state.file.read_exact_at(&mut buffer, slot * SLOT as u64)?;
            if slot == 0 {
                if *buffer != *header {
                    return Err(Error::Refused("the store is damaged or belongs to another key share"));
                }
            } else if let Some((sid, record)) = decode(&owner, slot, &buffer) {
                if state.records.insert(sid, record).is_some() {
                    return Err(Error::Refused("the store holds a presignature twice"));
                }
            } else {
                damaged.extend((!ct::eq(&buffer, &[0; SLOT])).then(|| (slot, erased())));
                state.free.push(slot);
            }
        }
        if !damaged.is_empty() {
            state.write(damaged)?;
        }
        Ok(Self { owner, state: state.into() })
    }

    /// The names of all presignatures in the store, bound or not.
    pub fn held(&self) -> Vec<Sid> {
        self.state.borrow().records.keys().copied().collect()
    }

    /// Durably erases the secret of `sid`.
    pub fn discard(&self, sid: Sid) -> Result<()> {
        let state = &mut *self.state.borrow_mut();
        let slot = state.records.remove(&sid).ok_or(UNKNOWN)?.slot;
        state.write([(slot, erased())]).map(|()| state.free.push(slot))
    }
}

/// The first slot outlasts an upgrade. The others then count as damaged, and so are erased.
fn checksum(owner: &[u8; 32], body: &[u8]) -> [u8; 32] {
    let sources = if body.starts_with(owner) { String::new() } else { SOURCES.concat() };
    tagged_hash("tmqom store slot", &[owner, body, sources.as_bytes()]).bytes()
}

fn encode(owner: &[u8; 32], sid: &Sid, bound: Option<[u8; 32]>, secret: &[u8]) -> SecretBytes {
    let (mut slot, length) = (erased(), (secret.len() as u16).to_le_bytes());
    let head = [&sid[..], &[bound.is_some().into()], &bound.unwrap_or_default(), &length].concat();
    slot[..HEAD].copy_from_slice(&head);
    slot[HEAD..CHECKSUM_AT][..secret.len()].copy_from_slice(secret);
    let sum = checksum(owner, &slot[..CHECKSUM_AT]);
    slot[CHECKSUM_AT..].copy_from_slice(&sum);
    slot
}

fn decode(owner: &[u8; 32], slot: u64, bytes: &[u8]) -> Option<(Sid, Record)> {
    let (body, sum) = bytes.split_at(CHECKSUM_AT);
    let (sid, rest) = body.split_first_chunk()?;
    let (&[is_bound, digest @ ..], rest) = rest.split_first_chunk::<33>()?;
    let (length, rest) = rest.split_first_chunk()?;
    let secret = rest.get(..u16::from_le_bytes(*length).into())?.to_vec().into();
    let record = Record { slot, bound: (is_bound != 0).then_some(digest), secret };
    ct::eq(sum, &checksum(owner, body)).then_some((*sid, record))
}

impl Store for FileStore {
    fn owner(&self) -> Result<[u8; 32]> {
        if self.state.borrow().failed { Err(FAILED) } else { Ok(self.owner) }
    }

    fn insert(&self, secrets: &[(Sid, SecretBytes)]) -> Result<()> {
        let (state, mut slots, mut seen) = (&mut *self.state.borrow_mut(), Vec::new(), HashSet::new());
        if secrets.iter().any(|(sid, _)| state.records.contains_key(sid) || !seen.insert(sid)) {
            return Err(Error::Refused("the name of the presignature is in use"));
        }
        for (sid, secret) in secrets {
            let slot = state.free.pop().unwrap_or(state.slots);
            state.slots = state.slots.max(slot + 1);
            state.records.insert(*sid, Record { slot, bound: None, secret: secret.clone() });
            slots.push((slot, encode(&self.owner, sid, None, secret)));
        }
        state.write(slots)
    }

    fn read(&self, sid: Sid) -> Result<SecretBytes> {
        self.owner()?;
        self.state.borrow().records.get(&sid).map(|record| record.secret.clone()).ok_or(UNKNOWN)
    }

    fn bind(&self, sid: Sid, digest: [u8; 32]) -> Result<()> {
        let state = &mut *self.state.borrow_mut();
        let record = state.records.get_mut(&sid).ok_or(UNKNOWN)?;
        if *record.bound.get_or_insert(digest) != digest {
            return Err(Error::Refused("the presignature was used for another message"));
        }
        // A repeat is written too: a crashed process may have left the binding in the page cache only.
        let slot = (record.slot, encode(&self.owner, &sid, record.bound, &record.secret));
        state.write([slot])
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::fs;

    thread_local! {
        /// The contents of the file that this thread flushed last, at that time.
        static FLUSHED: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
        /// The files and directories that this thread has flushed with their metadata, and their lengths.
        pub static SYNCED: RefCell<Vec<(PathBuf, u64)>> = const { RefCell::new(Vec::new()) };
    }

    unsafe extern "C" {
        safe fn syscall(number: i64, file: i32) -> i32;
    }

    /// Takes the place of the system's function in the tests.
    #[unsafe(no_mangle)]
    extern "C" fn fsync(file: i32) -> i32 {
        let path = fs::read_link(format!("/proc/self/fd/{file}")).unwrap();
        let length = path.metadata().unwrap().len();
        SYNCED.with_borrow_mut(|synced| synced.push((path, length)));
        syscall(74, file)
    }

    /// Takes the place of the system's function in the tests.
    #[unsafe(no_mangle)]
    extern "C" fn fdatasync(file: i32) -> i32 {
        // A device such as /dev/full has no end.
        let path = format!("/proc/self/fd/{file}");
        let regular = fs::metadata(&path).is_ok_and(|metadata| metadata.is_file());
        FLUSHED.set(if regular { fs::read(path).unwrap() } else { Vec::new() });
        syscall(75, file)
    }

    /// A file with the records 1 and 2.
    struct Fixture(PathBuf, Vec<KeyShare>);

    impl Fixture {
        fn new() -> Self {
            let keys = mqom_threshold::split(&mqom::SecretKey::generate(&mqom::FAST), 2, 3).unwrap();
            let name = format!("tmqom-store-{:x}", u128::from_le_bytes(tf_core::prg::os_random()));
            let fixture = Self(std::env::temp_dir().join(name), keys);
            fixture.open().unwrap().insert(&[record(1), record(2)]).unwrap();
            fixture
        }

        fn open(&self) -> Result<FileStore> {
            FileStore::open(&self.0, &self.1[0])
        }

        fn holds_secret(&self, number: u8) -> bool {
            fs::read(&self.0).unwrap().windows(8).any(|bytes| bytes == [0xa0 + number; 8])
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_file(&self.0).unwrap();
        }
    }

    fn record(number: u8) -> (Sid, SecretBytes) {
        ([number; 32], vec![0xa0 + number; 453].into())
    }

    #[test]
    fn a_store_opens_once_and_for_its_own_share() {
        let fixture = Fixture::new();
        let store = fixture.open().unwrap();
        assert!(fixture.open().is_err());
        assert!(store.insert(&[record(2)]).is_err() && store.insert(&[record(3), record(3)]).is_err());
        drop(store);
        assert!(FileStore::open(&fixture.0, &fixture.1[1]).is_err());
        assert_eq!(fixture.0.metadata().unwrap().mode() & 0o077, 0);
    }

    #[test]
    fn bindings_and_erasures_outlast_the_process() {
        let fixture = Fixture::new();
        fixture.open().unwrap().bind([1; 32], [0; 32]).unwrap();
        fixture.open().unwrap().discard([2; 32]).unwrap();
        let store = fixture.open().unwrap();
        assert!(store.bind([1; 32], [4; 32]).is_err() && store.bind([1; 32], [0; 32]).is_ok());
        assert!(store.read([2; 32]).is_err() && !fixture.holds_secret(2));
        assert_eq!(*store.read([1; 32]).unwrap(), *record(1).1);
    }

    #[test]
    fn every_change_is_flushed_and_digests_are_compared_whole() {
        let fixture = Fixture::new();
        let (store, flushed) = (fixture.open().unwrap(), || FLUSHED.take() == fs::read(&fixture.0).unwrap());
        assert!(store.insert(&[record(3)]).is_ok() && flushed());
        assert!(store.bind([1; 32], [0; 32]).is_ok() && flushed());
        assert!(store.discard([2; 32]).is_ok() && flushed());
        assert!((0..32).all(|at| store.bind([1; 32], std::array::from_fn(|i| u8::from(i == at))).is_err()));
    }

    /// A torn write leaves the old state, the new state, or no record and no secret.
    #[test]
    fn damage_never_frees_a_bound_record() {
        let fixture = Fixture::new();
        let before = fs::read(&fixture.0).unwrap();
        fixture.open().unwrap().bind([1; 32], [3; 32]).unwrap();
        let after = fs::read(&fixture.0).unwrap();
        for at in 0..after.len() {
            let mut flipped = after.clone();
            flipped[at] ^= 1;
            let torn = [[&after[..at], &before[at..]].concat(), [&before[..at], &after[at..]].concat()];
            for damaged in [flipped, after[..at].to_vec()].into_iter().chain(torn) {
                fs::write(&fixture.0, &damaged).unwrap();
                let Ok(store) = fixture.open() else { continue };
                assert_eq!(store.read([1; 32]).is_ok(), fixture.holds_secret(1));
                assert_eq!(store.bind([1; 32], [4; 32]).is_ok(), damaged == before);
            }
        }
        fs::write(&fixture.0, [&after, &before[SLOT..2 * SLOT]].concat()).unwrap();
        assert!(fixture.open().is_err());
    }

    #[test]
    fn the_file_has_the_stated_form_and_other_sources_lose_their_records() {
        let fixture = Fixture::new();
        let owner = fixture.1[0].fingerprint();
        let slot = |sid: &[u8], secret: &[u8], sources: &str| {
            let mut body = [sid, &[0; 33], &(secret.len() as u16).to_le_bytes(), secret].concat();
            body.resize(992, 0);
            let sum = tagged_hash("tmqom store slot", &[&owner, &body, sources.as_bytes()]).bytes::<32>();
            [&body[..], &sum].concat()
        };
        let file = |sources: &str| {
            let held = |number| slot(&record(number).0, &record(number).1, &SOURCES.concat());
            [slot(&owner, &[], ""), held(1), slot(&record(2).0, &record(2).1, sources)].concat()
        };
        assert_eq!(fs::read(&fixture.0).unwrap(), file(&SOURCES.concat()));
        fs::write(&fixture.0, file("other sources")).unwrap();
        assert!(fixture.open().unwrap().held() == [[1; 32]] && !fixture.holds_secret(2));
    }

    #[test]
    fn a_new_file_is_durable_and_free_slots_are_used_again() {
        SYNCED.take();
        let fixture = Fixture::new();
        let (synced, directory) = (SYNCED.take(), fixture.0.parent().unwrap().canonicalize().unwrap());
        assert!(synced[0] == (fixture.0.canonicalize().unwrap(), 1024) && synced[1].0 == directory);
        fixture.open().unwrap().discard([1; 32]).unwrap();
        FLUSHED.take();
        let store = fixture.open().unwrap();
        assert!(FLUSHED.take().is_empty());
        store.insert(&[record(3)]).unwrap();
        assert_eq!(fixture.0.metadata().unwrap().len(), 3 * 1024);
        drop(store);
        // An incomplete last slot is erased.
        File::options().write(true).open(&fixture.0).unwrap().set_len(2 * 1024 + 600).unwrap();
        assert!(fixture.open().unwrap().held() == [[3; 32]] && !fixture.holds_secret(2));
    }

    #[test]
    fn nothing_is_released_once_a_write_has_failed() {
        // The first device fails the write, and the second fails only the flush.
        for (device, repeated) in [("/dev/full", false), ("/dev/null", false), ("/dev/null", true)] {
            let fixture = Fixture::new();
            let store = fixture.open().unwrap();
            if repeated {
                store.bind([1; 32], [7; 32]).unwrap();
            }
            let device = OpenOptions::new().write(true).open(device).unwrap();
            let file = std::mem::replace(&mut store.state.borrow_mut().file, device);
            assert!(matches!(store.bind([1; 32], [7; 32]), Err(Error::Io(_))));
            store.state.borrow_mut().file = file;
            assert!(store.bind([1; 32], [7; 32]).is_err() && store.read([2; 32]).is_err());
        }
    }

    #[test]
    fn nothing_is_bound_in_a_file_that_a_copy_has_replaced() {
        let fixture = Fixture::new();
        let (store, copy) = (fixture.open().unwrap(), fixture.0.with_extension("copy"));
        fs::copy(&fixture.0, &copy).unwrap();
        fs::rename(&copy, &fixture.0).unwrap();
        assert!(store.bind([1; 32], [7; 32]).is_err());
    }
}
