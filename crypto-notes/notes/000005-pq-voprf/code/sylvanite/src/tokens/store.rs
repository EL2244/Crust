//! Where an origin records spent tokens.

use super::Error;
use super::logic::spent::{self, Disk, Log, MARGIN, Spent};
use std::fs::{self, File};
use std::hash::{BuildHasher, RandomState};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use sylvanite_ct::hide_ref;

/// All servers that accept the same challenge must share one store. It must never be lost, restored or made again while
/// its keys are valid.
pub trait SpentStore: Send + Sync {
    /// Records the nonce until `expires`, atomically and durably. `Spent` if it is there, or may have been dropped.
    fn insert(&self, nonce: &[u8; 32], expires: u64, now: u64) -> Result<(), Error>;
    /// Whether it gives `Store` until a restart. A fault of the hardware shows as `Fault` from `insert` instead.
    fn stopped(&self) -> bool {
        false
    }
}

/// For the change from one `Origin` to the next when keys change.
impl<T: SpentStore> SpentStore for Arc<T> {
    fn insert(&self, nonce: &[u8; 32], expires: u64, now: u64) -> Result<(), Error> {
        T::insert(self, nonce, expires, now)
    }
    fn stopped(&self) -> bool {
        T::stopped(self)
    }
}

/// The table, and a second copy of the words hash key, mark, and each log's expiry and length. A lasting change of one
/// of them gives `Fault` from then on. Not covered: entries, pointers, the origin's rules, and files removed during the call.
struct Checked {
    table: Spent,
    key: [u8; 32],
    dropped: u64,
    logs: Vec<(u64, usize)>,
    broken: bool,
}

impl Checked {
    /// An empty table under an unpredictable hash key, on which only speed depends.
    fn table() -> Spent {
        let state = RandomState::new();
        spent::new(core::array::from_fn(|i| state.hash_one(i) as u8))
    }

    fn new(table: Spent) -> Self {
        let logs = table.logs.iter().map(|l| (l.expires, l.nonces.items.len())).collect();
        Checked { key: table.key, dropped: table.dropped, logs, table, broken: false }
    }

    fn intact(&self) -> bool {
        let s = hide_ref(&self.table);
        let whole = |(l, &(expires, n)): (&Log, _)| {
            let t = &l.nonces;
            l.expires == expires && t.key == self.key && [t.items.len(), t.hashes.len(), t.next.len()] == [n; 3] && t.heads.len() == n.next_power_of_two().max(16)
        };
        s.key == self.key && s.dropped == self.dropped && s.logs.len() == self.logs.len() && s.logs.iter().zip(&self.logs).all(whole)
    }

    /// Compares before the call, and after it with what the call may change.
    fn insert(&mut self, disk: &mut impl Disk, nonce: &[u8; 32], expires: u64, now: u64) -> Result<(), Error> {
        self.broken |= !self.intact();
        if self.broken {
            return Err(crate::Error::Fault.into());
        }
        let r = spent::insert(&mut self.table, disk, nonce, expires, now);
        let top = self.table.dropped;
        if top > self.dropped && top.saturating_add(MARGIN) <= now && self.logs.iter().any(|l| l.0 == top) {
            self.dropped = top;
        }
        self.logs.resize(self.table.logs.len().clamp(self.logs.len(), self.logs.len() + 1), (0, 0));
        for (mine, l) in self.logs.iter_mut().zip(&self.table.logs) {
            if mine.0 <= self.dropped && [0, expires].contains(&l.expires) && mine.0 != l.expires {
                *mine = (l.expires, 0);
            }
            mine.1 += (r.is_ok() && mine.0 == expires && l.nonces.items.len() == mine.1 + 1) as usize;
        }
        self.broken |= !self.intact();
        if self.broken { Err(crate::Error::Fault.into()) } else { Ok(r?) }
    }
}

struct NoDisk;

impl Disk for NoDisk {
    fn append(&mut self, _: u64, _: &[u8; 32]) -> bool {
        true
    }
    fn remove(&mut self, _: u64) -> bool {
        true
    }
    fn mark(&mut self, _: u64) -> bool {
        true
    }
    fn unmark(&mut self, _: u64) -> bool {
        true
    }
}

/// For tests: after a restart every token passes again.
pub struct SpentMemory(Mutex<Checked>);

impl Default for SpentMemory {
    fn default() -> Self {
        SpentMemory(Mutex::new(Checked::new(Checked::table())))
    }
}

impl SpentStore for SpentMemory {
    fn insert(&self, nonce: &[u8; 32], expires: u64, now: u64) -> Result<(), Error> {
        self.0.lock().or(Err(crate::Error::Fault))?.insert(&mut NoDisk, nonce, expires, now)
    }
}

/// One append-only file T for each log and an empty file T.gone for each mark. After a failed write or sync nothing
/// more is written, since the system may have dropped what it could not write.
struct Files {
    dir: PathBuf,
    failed: bool,
}

fn sync(dir: &Path) -> io::Result<()> {
    File::open(dir)?.sync_all()
}

/// Makes the directory durably. On Unix only the owner has access, or it fails.
pub(super) fn private_dir(dir: &Path) -> io::Result<()> {
    let dir = std::path::absolute(dir)?;
    let made = dir.ancestors().take_while(|d| !d.exists()).count();
    #[allow(unused_mut)]
    let mut make = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut make, 0o700);
    make.recursive(true).create(&dir)?;
    #[cfg(unix)]
    if std::os::unix::fs::MetadataExt::mode(&dir.metadata()?) & 0o77 != 0 {
        return Err(io::ErrorKind::PermissionDenied.into());
    }
    dir.ancestors().skip(1).take(made).try_for_each(sync)
}

/// A lock on a file, for this process.
pub(crate) struct Lock(File, PathBuf, u32);

impl Lock {
    /// A process that is ending or starting a child may still hold the file for a moment.
    pub(crate) fn take(path: PathBuf, create: bool) -> io::Result<Self> {
        let file = if create { File::create(&path)? } else { File::open(&path)? };
        for _ in 0..20 {
            if file.try_lock().is_ok() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        file.try_lock()?;
        Ok(Lock(file, path, std::process::id()))
    }

    /// False in a forked process, and after the file was removed or, on Unix, replaced.
    pub(crate) fn held(&self) -> bool {
        let (Ok(_mine), Ok(_there)) = (self.0.metadata(), fs::metadata(&self.1)) else { return false };
        #[cfg(unix)]
        if std::os::unix::fs::MetadataExt::ino(&_mine) != std::os::unix::fs::MetadataExt::ino(&_there) {
            return false;
        }
        self.2 == std::process::id()
    }
}

impl Files {
    /// Opens the directory and the file, then writes. A failed open loses nothing and fails this call only: clients
    /// can use up the descriptors.
    fn run<T>(&mut self, open: impl FnOnce(&Path) -> io::Result<T>, write: impl FnOnce(&File, T) -> io::Result<()>) -> bool {
        if self.failed {
            return false;
        }
        let Ok((dir, file)) = File::open(&self.dir).and_then(|dir| Ok((dir, open(&self.dir)?))) else { return false };
        self.failed = write(&dir, file).is_err();
        !self.failed
    }

    fn delete(&mut self, name: String) -> bool {
        self.run(|dir| Ok(dir.join(name)), |dir, path| match fs::remove_file(path) {
            Err(e) if e.kind() != io::ErrorKind::NotFound => Err(e),
            _ => dir.sync_all(),
        })
    }
}

impl Disk for Files {
    fn append(&mut self, expires: u64, nonce: &[u8; 32]) -> bool {
        let open = |dir: &Path| File::options().append(true).create(true).open(dir.join(expires.to_string()));
        self.run(open, |dir, mut file| {
            let len = file.metadata()?.len();
            // A crash can have left part of a record.
            file.set_len(len - len % 32)?;
            // The name must be durable before a record under it counts.
            if len < 32 {
                dir.sync_all()?;
            }
            file.write_all(nonce)?;
            file.sync_data()
        })
    }
    fn remove(&mut self, expires: u64) -> bool {
        self.delete(expires.to_string())
    }
    fn mark(&mut self, t: u64) -> bool {
        self.run(|dir| File::create(dir.join(format!("{t}.gone"))), |dir, _| dir.sync_all())
    }
    fn unmark(&mut self, t: u64) -> bool {
        self.delete(format!("{t}.gone"))
    }
}

/// A directory for one process, which locks the file "store". Servers on several hosts must share another `SpentStore`.
pub struct SpentFiles(Mutex<(Checked, Files)>, Lock);

impl SpentFiles {
    /// Makes an empty store, durably. Fails if one is there. A lost store must not be made again while its keys are valid.
    pub fn create(dir: &Path) -> io::Result<()> {
        private_dir(dir)?;
        File::create_new(dir.join("store"))?;
        sync(dir)
    }

    /// Fails if the store was not created, for example if its volume is missing.
    pub fn open(dir: impl Into<PathBuf>) -> io::Result<Self> {
        let dir = dir.into();
        dir.metadata().and_then(|_| private_dir(&dir))?;
        let lock = Lock::take(dir.join("store"), false)?;
        // Names that an earlier process left unsynced become durable before they are relied on.
        sync(&dir)?;
        let mut s = Checked::table();
        for f in fs::read_dir(&dir)? {
            let f = f?;
            let name = f.file_name().into_string().unwrap_or_default();
            if let Ok(expires) = name.parse() {
                if !spent::load_log(&mut s, expires, &fs::read(f.path())?) {
                    return Err(io::ErrorKind::OutOfMemory.into());
                }
            } else if let Some(Ok(t)) = name.strip_suffix(".gone").map(str::parse) {
                spent::load_mark(&mut s, t);
            }
        }
        Ok(SpentFiles(Mutex::new((Checked::new(s), Files { dir, failed: false })), lock))
    }
}

impl SpentStore for SpentFiles {
    fn insert(&self, nonce: &[u8; 32], expires: u64, now: u64) -> Result<(), Error> {
        let (s, files) = &mut *self.0.lock().or(Err(crate::Error::Fault))?;
        if !self.1.held() {
            return Err(Error::Store);
        }
        s.insert(files, nonce, expires, now)
    }
    fn stopped(&self) -> bool {
        self.0.lock().map_or(true, |x| x.1.failed) || !self.1.held()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Untouched;

    impl Disk for Untouched {
        fn append(&mut self, _: u64, _: &[u8; 32]) -> bool {
            panic!()
        }
        fn remove(&mut self, _: u64) -> bool {
            panic!()
        }
        fn mark(&mut self, _: u64) -> bool {
            panic!()
        }
        fn unmark(&mut self, _: u64) -> bool {
            panic!()
        }
    }

    #[test]
    fn a_changed_word_stops_the_table() {
        let filled = || {
            let mut c = Checked::new(Checked::table());
            for i in 0..200u64 {
                let now = i * 100;
                assert_eq!(c.insert(&mut NoDisk, &[i as u8; 32], (now / 3000 + 2) * 3000, now), Ok(()));
            }
            assert!(c.dropped > 0);
            c
        };
        let faults: [fn(&mut Spent); 6] = [
            |s| s.key[3] ^= 1,
            |s| s.dropped ^= 8,
            |s| s.logs.iter_mut().for_each(|l| l.expires &= !4096),
            |s| s.logs[0].nonces.key[0] ^= 1,
            |s| s.logs[1].nonces.heads.truncate(8),
            |s| drop(s.logs.pop()),
        ];
        assert_eq!(filled().insert(&mut NoDisk, &[199; 32], 24000, 20000), Err(Error::Spent));
        for f in faults {
            let mut c = filled();
            f(&mut c.table);
            assert_eq!(c.insert(&mut Untouched, &[200; 32], 24000, 20000), Err(crate::Error::Fault.into()));
        }
    }
}
