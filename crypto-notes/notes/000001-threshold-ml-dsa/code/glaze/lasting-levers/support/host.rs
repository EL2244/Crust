//! A sample host: the duties that the library leaves to its caller (specification, section 6). It keeps one folder for
//! one party of one key, under a lock (the transport holds the duty of one delivery), or keeps the same files in memory for tests.
use glaze_joined::keys::{Group, Key};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::params::MOST_SETUPS;
use glaze_lasting_levers::pool::Request;
use glaze_lasting_levers::setup::{self, Allowed};
use glaze_lasting_levers::sign::{Approval, Signer, Step};
use glaze_lasting_levers::store::{self, Loaded, Store, Write};
use mldsa::keccak::Xof;
use moulin_mpc::crs::Crs;
use std::collections::HashMap;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::os::fd::OwnedFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use zeroize::Zeroizing;

/// Why the host refuses.
#[derive(Debug)]
pub enum Refused {
    /// The library refused.
    Step(Abort),
    /// The disk failed, or another process holds the folder. Nothing was sent.
    Disk(io::Error),
    /// A duty on stores, on the count of set-ups or on approvals bars the step. The text names it.
    Duty(&'static str),
}

impl From<Abort> for Refused {
    fn from(why: Abort) -> Refused {
        Refused::Step(why)
    }
}

impl From<io::Error> for Refused {
    fn from(why: io::Error) -> Refused {
        Refused::Disk(why)
    }
}

/// The word after the counts, which outlasts drops. The host of glaze-lasting refuses such a file, and this one its file.
const FORM: &[u8; 8] = &setup::DESIGN;

fn counted(counts: [u64; 2]) -> Vec<u8> {
    [&counts[0].to_le_bytes(), &counts[1].to_le_bytes(), FORM].map(|x| &x[..]).concat()
}

/// The calls of write in this process so far, for benchmarks.
pub static WRITES: AtomicU64 = AtomicU64::new(0);

/// The files of a party. No backup may take their place, since marks and counts never roll back.
pub enum Disk {
    /// The folder, its locks, the numbers of this opening and of its last write of marks, and the highest counts seen.
    Folder(PathBuf, [File; 2], [u64; 2], [u64; 2]),
    Memory(HashMap<&'static str, Zeroizing<Vec<u8>>>),
}

/// A start of the set-up, with its count. It serves one write, and does not outlive the process.
pub struct Started(u64);

impl Started {
    pub fn count(&self) -> u64 {
        self.0
    }
}

/// Bytes that stand before the marks in a folder: the number of the opening, that of the write in it, and 16 fresh
/// bytes. So each write brings new bytes, whatever the verdicts, also on a stuck source or in a restored folder.
pub const FRESH: usize = 32;
/// Bytes of the digest after the counts and after the number of openings, which finds damage.
pub const CHECK: usize = 32;
/// Bytes that a folder holds beside those of the files in memory: these, the number of openings and two digests.
pub const BESIDE: usize = FRESH + 8 + 2 * CHECK;

/// The digest of a file with no tag of the library.
fn checked(name: &str, bytes: &[u8]) -> [u8; CHECK] {
    Xof::sha3_256().with(name.as_bytes()).with(bytes).digest32()
}

/// The marks behind the next pair of numbers and fresh bytes, in one string for one write.
fn padded(numbers: &mut [u64; 2], marks: &[u8]) -> io::Result<Zeroizing<Vec<u8>>> {
    numbers[1] += 1;
    let mut out = Zeroizing::new(vec![0; FRESH + marks.len()]);
    out[..16].copy_from_slice(numbers.map(u64::to_le_bytes).as_flattened());
    File::open("/dev/urandom")?.read_exact(&mut out[16..FRESH])?;
    out[FRESH..].copy_from_slice(marks);
    Ok(out)
}

/// The file new, which must not stand yet. No link is followed.
fn fresh(path: &Path) -> io::Result<File> {
    OpenOptions::new().write(true).create_new(true).mode(0o600).open(path.join("new"))
}

/// What stands under a name, with no link followed.
fn found(path: &Path) -> io::Result<Option<fs::Metadata>> {
    match fs::symlink_metadata(path) {
        Err(why) if why.kind() == io::ErrorKind::NotFound => Ok(None),
        other => other.map(Some),
    }
}

/// Overwrites and removes the file new, if a crash or a failed call has left it.
fn erase(path: &Path) -> io::Result<()> {
    if let Some(left) = found(&path.join("new"))? {
        if left.is_file() {
            let mut old = OpenOptions::new().write(true).open(path.join("new"))?;
            io::copy(&mut io::repeat(0).take(left.len()), &mut old)?;
            old.sync_all()?;
        }
        fs::remove_file(path.join("new"))?;
    }
    File::open(path)?.sync_all()
}

/// Syncs the name of the folder, and of each folder above it that this user owns, since an opening may have made it.
fn named(path: &Path, user: u32) -> io::Result<()> {
    let whole = fs::canonicalize(path)?;
    let mut at = whole.as_path();
    while let Some(above) = at.parent()
        && fs::metadata(at)?.uid() == user
    {
        match File::open(above) {
            Err(why) if why.kind() == io::ErrorKind::PermissionDenied && at != whole => break,
            other => other?.sync_all()?,
        }
        at = above;
    }
    Ok(())
}

impl Disk {
    /// The folder, which only its owner may enter, under a lock that ends with this value. A second process is refused.
    /// A folder with at most the file new gets counts. Others must hold them. No other user may write to its parents.
    /// kept holds the counts that the caller keeps outside this disk, zeros for a new key. Lower counts rise to them.
    pub fn folder(path: &Path, kept: [u64; 2]) -> io::Result<Disk> {
        DirBuilder::new().recursive(true).mode(0o700).create(path)?;
        let (folder, held) = (fs::symlink_metadata(path)?, found(&path.join("lock"))?);
        if !folder.is_dir() || folder.mode() & 0o077 != 0 || held.as_ref().is_some_and(|x| !x.is_file()) {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        // A new pipe shows who runs this process, before anything in the folder is opened.
        if File::from(OwnedFd::from(io::pipe()?.0)).metadata()?.uid() != folder.uid() {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        for name in ["store", "marks", "counts", "opens"] {
            if found(&path.join(name))?.is_some_and(|x| x.is_symlink()) {
                return Err(io::ErrorKind::PermissionDenied.into());
            }
        }
        named(path, folder.uid())?;
        // The lock on the folder itself outlasts a loss of the file lock.
        let whole = File::open(path)?;
        whole.try_lock()?;
        let lock = OpenOptions::new().append(true).create(true).mode(0o600).open(path.join("lock"))?;
        lock.try_lock()?;
        // A crash in a write can leave its bytes behind, and one after a rename can leave it unsynced.
        let mut disk = Disk::Folder(path.to_path_buf(), [whole, lock], [0; 2], [0; 2]);
        erase(path)?;
        if held.is_none() && fs::read_dir(path)?.collect::<io::Result<Vec<_>>>()?.len() == 1 {
            disk.write("counts", &counted(kept))?;
        }
        disk.lift(kept)?;
        disk.opened()?;
        Ok(disk)
    }

    /// Raises the number of openings durably, before any write of marks. A folder with marks must hold it.
    fn opened(&mut self) -> io::Result<()> {
        let last = match self.read("opens")? {
            Some(bytes) => bytes[..].try_into().ok().map(u64::from_le_bytes),
            None => self.read("marks")?.is_none().then_some(0),
        };
        let next = last.and_then(|x| x.checked_add(1)).ok_or(io::ErrorKind::InvalidData)?;
        self.write("opens", &next.to_le_bytes())?;
        if let Disk::Folder(_, _, numbers, _) = self {
            *numbers = [next, 0];
        }
        Ok(())
    }

    pub fn memory() -> Disk {
        Disk::Memory(HashMap::from([("counts", Zeroizing::new(counted([0; 2])))]))
    }

    pub fn read(&self, name: &'static str) -> io::Result<Option<Zeroizing<Vec<u8>>>> {
        match self {
            Disk::Folder(path, ..) => match fs::read(path.join(name)) {
                Err(why) if why.kind() == io::ErrorKind::NotFound => Ok(None),
                Ok(mut bytes) if name == "counts" || name == "opens" => {
                    let end = bytes.len().checked_sub(CHECK).ok_or(io::ErrorKind::InvalidData)?;
                    if bytes[end..] != checked(name, &bytes[..end]) {
                        return Err(io::ErrorKind::InvalidData.into());
                    }
                    bytes.truncate(end);
                    Ok(Some(Zeroizing::new(bytes)))
                }
                Ok(mut bytes) if name == "marks" => {
                    bytes.drain(..FRESH.min(bytes.len()));
                    Ok(Some(Zeroizing::new(bytes)))
                }
                other => Ok(Some(Zeroizing::new(other?))),
            },
            Disk::Memory(files) => Ok(files.get(name).cloned()),
        }
    }

    /// A durable write: after a crash the file holds the old bytes or the new ones.
    pub fn write(&mut self, name: &'static str, bytes: &[u8]) -> io::Result<()> {
        WRITES.fetch_add(1, Ordering::Relaxed);
        match self {
            Disk::Folder(path, _, numbers, _) => {
                if found(&path.join("new"))?.is_some() {
                    erase(path)?;
                }
                let marks = match name {
                    "marks" => Some(padded(numbers, bytes)?),
                    "counts" | "opens" => Some(Zeroizing::new([bytes, &checked(name, bytes)].concat())),
                    _ => None,
                };
                let mut new = fresh(path)?;
                new.write_all(marks.as_ref().map_or(bytes, |x| x))?;
                new.sync_all()?;
                fs::rename(path.join("new"), path.join(name))?;
                File::open(path)?.sync_all()
            }
            Disk::Memory(files) => {
                files.insert(name, Zeroizing::new(bytes.to_vec()));
                Ok(())
            }
        }
    }

    /// Removes a file, and overwrites it. The name goes first, so a crash leaves bytes that the next start erases.
    /// What the disk keeps of old blocks is out of reach here.
    fn remove(&mut self, name: &'static str) -> io::Result<()> {
        match self {
            Disk::Folder(path, ..) => {
                erase(path)?;
                if found(&path.join(name))?.is_some() {
                    fs::rename(path.join(name), path.join("new"))?;
                    File::open(&path)?.sync_all()?;
                }
                erase(path)
            }
            Disk::Memory(files) => {
                files.remove(name);
                Ok(())
            }
        }
    }

    /// The counts of set-ups and of pools. A count under one that this opening has seen is refused.
    pub fn counts(&self) -> io::Result<[u64; 2]> {
        let bytes = self
            .read("counts")?
            .filter(|b| b.len() == 24 && b.ends_with(FORM))
            .ok_or(io::ErrorKind::InvalidData)?;
        let counts = [0, 8].map(|at| u64::from_le_bytes(core::array::from_fn(|i| bytes[at + i])));
        match self {
            Disk::Folder(.., seen) if counts[0] < seen[0] || counts[1] < seen[1] => {
                Err(io::ErrorKind::InvalidData.into())
            }
            _ => Ok(counts),
        }
    }

    /// Keeps counts that the disk holds in memory too.
    fn saw(&mut self, counts: [u64; 2]) {
        if let Disk::Folder(.., seen) = self {
            *seen = counts;
        }
    }

    /// Raises each count that lies below the kept one, durably.
    pub fn lift(&mut self, kept: [u64; 2]) -> io::Result<()> {
        let counts = self.counts()?;
        let lifted = [counts[0].max(kept[0]), counts[1].max(kept[1])];
        self.saw(lifted);
        if lifted == counts { Ok(()) } else { self.write("counts", &counted(lifted)) }
    }

    /// Raises a count durably, and gives its old value.
    fn raise(&mut self, which: usize) -> io::Result<u64> {
        let mut counts = self.counts()?;
        counts[which] += 1;
        self.write("counts", &counted(counts))?;
        self.saw(counts);
        Ok(counts[which] - 1)
    }

    /// A start of the set-up, which ends each older one. No store may stand, and the cap holds also over drops.
    pub fn start_setup(&mut self) -> Result<Started, Refused> {
        if self.read("store")?.is_some() || self.counts()?[0] >= MOST_SETUPS {
            return Err(Refused::Duty("a store stands, or the cap on set-ups is reached"));
        }
        Ok(Started(self.raise(0)?))
    }

    /// Writes what the newest set-up left, for Making and for dealt stores. The marks go first, so a store never
    /// stands without them.
    pub fn keep(&mut self, started: Started, store: Store) -> Result<(), Refused> {
        if self.read("store")?.is_some() || self.counts()?[0] != started.0 + 1 {
            return Err(Refused::Duty("a store stands, or a newer set-up has started"));
        }
        let (store, marks) = store.write();
        self.write("marks", &marks)?;
        Ok(self.write("store", &store)?)
    }

    /// A drop, also of a store that does not load. The store goes, and then the marks. The counts stay.
    pub fn drop_store(&mut self) -> io::Result<()> {
        self.remove("store")?;
        self.remove("marks")
    }
}

/// The one open set-up of a party. It holds the disk, so no second one starts beside it.
pub struct Making<E> {
    disk: Disk,
    started: Started,
    run: setup::Party<E>,
}

impl<E: Allowed> Making<E> {
    /// Starts a set-up that the application approved. A refusal gives the disk back.
    pub fn start(
        mut disk: Disk,
        crs: &Crs,
        member: &Member,
        request: &setup::Request,
        task: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Making<E>, Vec<u8>), (Disk, Refused)> {
        let begun = disk.start_setup().and_then(|started| {
            Ok((setup::Party::start(crs, member, request, task, started.0, fresh)?, started))
        });
        match begun {
            Ok(((run, message), started)) => Ok((Making { disk, started, run }, message)),
            Err(why) => Err((disk, why)),
        }
    }

    /// Takes a reply, and gives the next message, or nothing once the store is written.
    pub fn round(&mut self, crs: &Crs, reply: &[u8]) -> Result<Option<Vec<u8>>, Refused> {
        match self.run.round(crs, reply)? {
            setup::Step::Send(message) => Ok(Some(message)),
            setup::Step::Done(store) => self.disk.keep(Started(self.started.0), *store).map(|()| None),
        }
    }

    /// Ends the run, and gives the disk back.
    pub fn end(self) -> Disk {
        self.disk
    }
}

/// A step of a block that rides with a reply of the session, or comes alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ask {
    Commit,
    Reveal,
    Score,
    Prove,
    Weigh,
    Answer,
}

/// Key, set and message.
type Approved = ([u8; 64], Vec<usize>, Vec<u8>);

/// One party with its loaded store. All its signers pass through this value, one call at a time.
pub struct Host {
    pub disk: Disk,
    pub loaded: Loaded,
    pub signer: Signer,
    /// The application's record, in a box, so that an absent one is one word that is set.
    approved: Option<Box<Approved>>,
}

impl Host {
    /// Loads store and marks, also after a restart. No pool outlives a restart.
    pub fn load(mut disk: Disk, group: Arc<Group>, key: Key) -> Result<Host, Refused> {
        let member = Member::of(&group, &key)?;
        let (Some(store), Some(marks)) = (disk.read("store")?, disk.read("marks")?) else {
            return Err(Refused::Duty("no store with its marks"));
        };
        // No mark may show before it lasts.
        let (mut loaded, write) = store::load(&member, &store, &marks)?;
        disk.write("marks", write.bytes())?;
        loaded.written(write)?;
        Ok(Host { disk, loaded, signer: Signer::new(group, key), approved: None })
    }

    /// The same store under the key of another set. The pool of the old key ends.
    pub fn turn_to(&mut self, group: Arc<Group>, key: Key) -> Key {
        core::mem::replace(&mut self.signer, Signer::new(group, key)).into_key()
    }

    /// Starts a pool that the application approved.
    pub fn start(&mut self, request: &Request, task: &[u8], fresh: &[u8; 64]) -> Result<Vec<u8>, Refused> {
        let count = self.disk.raise(1)?;
        Ok(self.signer.start(&self.loaded, request, task, count, fresh)?)
    }

    /// Writes the marks, and only then lets the step go on. After a failed write it stays owed, so no step runs.
    fn written(&mut self, write: Write) -> Result<Vec<u8>, Refused> {
        self.disk.write("marks", write.bytes())?;
        self.loaded.written(write)?;
        Ok(self.signer.resume(&self.loaded)?)
    }

    /// A reply of the session. It gives no bytes in an empty round, whose message must still be sent, and once all
    /// blocks are ready.
    pub fn round(&mut self, reply: &[u8]) -> Result<Vec<u8>, Refused> {
        match self.signer.round(&mut self.loaded, reply)? {
            Step::Send(message) => Ok(message),
            Step::Write(write) => self.written(write),
            Step::Ready => Ok(Vec::new()),
        }
    }

    /// The application approves a message for a key and a set. None of them comes from a request.
    pub fn approve(&mut self, key: &[u8; 64], set: &[usize], message: &[u8]) {
        self.approved = Some(Box::new((*key, set.to_vec(), message.to_vec())));
    }

    /// A step of a block.
    pub fn block(&mut self, ask: Ask, request: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Refused> {
        let (s, loaded) = (&mut self.signer, &mut self.loaded);
        Ok(match ask {
            Ask::Commit => s.commit(loaded, request, fresh)?,
            Ask::Reveal => {
                let (key, set, message) = self.approved.as_deref().ok_or(Refused::Duty("no approval"))?;
                s.reveal(loaded, request, &Approval { key, set, message })?
            }
            Ask::Score => s.score(loaded, request, fresh)?,
            Ask::Prove => s.prove(loaded, request, fresh)?,
            Ask::Weigh => s.weigh(loaded, request)?,
            Ask::Answer => {
                let write = s.answer(loaded, request)?;
                return self.written(write);
            }
        })
    }

    /// A drop: all that runs on the store ends, and then the files go.
    pub fn drop_store(self) -> Result<(Disk, Key), Refused> {
        let Host { mut disk, loaded, signer, .. } = self;
        let key = signer.into_key();
        drop(loaded);
        disk.drop_store()?;
        Ok((disk, key))
    }
}
