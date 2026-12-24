//! Records by name, with atomic updates.

use super::{Error, Result, guarded, same};
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use sylvanite_pw::hashing::frame;

fn private() -> fs::OpenOptions {
    let mut options = File::options();
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    options.write(true);
    options
}

/// Replaces a file durably with one that, on Unix, only its owner can read. The data go first to the name with ".tmp" added,
/// which a failure removes and a crash can leave.
pub(super) fn write_private(path: &Path, data: &[u8]) -> std::io::Result<()> {
    let mut fresh = path.as_os_str().to_owned();
    fresh.push(".tmp");
    let _ = fs::remove_file(&fresh);
    let mut f = private().create_new(true).open(&fresh)?;
    let mut write = || {
        f.write_all(data)?;
        f.sync_all()?;
        fs::rename(&fresh, path)
    };
    write().inspect_err(|_| _ = fs::remove_file(&fresh))?;
    File::open(
        path.parent()
            .filter(|p| p != &Path::new(""))
            .unwrap_or(Path::new(".")),
    )?
    .sync_all()
}

/// Locks the file whose name is `path` with ".lock" added. Fails if another process holds it.
pub(super) fn lock_file(path: &Path) -> std::io::Result<Lock> {
    let mut name = path.as_os_str().to_owned();
    name.push(".lock");
    let lock = private().create(true).open(&name)?;
    lock.try_lock()
        .map_err(|e| std::io::Error::other(format!("cannot lock {}: {e}", path.display())))?;
    Ok(Lock(lock, name.into(), std::process::id()))
}

pub(super) struct Lock(File, PathBuf, u32);

impl Lock {
    /// Fails in a forked process, and after the file was removed or, on Unix, replaced.
    pub(super) fn held(&self) -> std::io::Result<()> {
        let (_mine, _there) = (self.0.metadata()?, fs::metadata(&self.1)?);
        #[cfg(unix)]
        if std::os::unix::fs::MetadataExt::ino(&_mine) != std::os::unix::fs::MetadataExt::ino(&_there) {
            return Err(ErrorKind::Other.into());
        }
        if self.2 == std::process::id() { Ok(()) } else { Err(ErrorKind::Other.into()) }
    }
}

/// Records hold secrets. Only their presence, their lengths and the verdict show.
pub(super) fn unchanged(now: Option<&[u8]>, old: Option<&[u8]>) -> bool {
    match (now, old) {
        (Some(a), Some(b)) => guarded(|| same(a, b)),
        _ => now.is_none() && old.is_none(),
    }
}

/// Values by name. A row of a database with a conditional update is one.
pub trait Store: Send + Sync {
    /// None only if there is no such value. A read that fails is an error.
    fn get(&self, name: &[u8]) -> Result<Option<Vec<u8>>>;
    /// Replaces the value, durably, if it still is `old`. Otherwise fails with `Conflict`.
    fn swap(&self, name: &[u8], old: Option<&[u8]>, new: Option<&[u8]>) -> Result<()>;
}

impl<S: Store> Store for Arc<S> {
    fn get(&self, name: &[u8]) -> Result<Option<Vec<u8>>> {
        (**self).get(name)
    }

    fn swap(&self, name: &[u8], old: Option<&[u8]>, new: Option<&[u8]>) -> Result<()> {
        (**self).swap(name, old, new)
    }
}

/// Forgets with the process. For tests.
#[derive(Default)]
pub struct Memory(Mutex<HashMap<Vec<u8>, Vec<u8>>>);

impl Store for Memory {
    fn get(&self, name: &[u8]) -> Result<Option<Vec<u8>>> {
        Ok(guarded(|| self.0.lock().expect("lock").get(name).cloned()))
    }

    fn swap(&self, name: &[u8], old: Option<&[u8]>, new: Option<&[u8]>) -> Result<()> {
        let mut map = self.0.lock().expect("lock");
        if !unchanged(map.get(name).map(|v| &v[..]), old) {
            return Err(Error::Conflict);
        }
        match new {
            Some(v) => map.insert(name.to_vec(), guarded(|| v.to_vec())),
            None => map.remove(name),
        };
        Ok(())
    }
}

/// Read in place of a missing file, so that both cases take about the same time. As long as the other names.
/// Without it the directory counts as lost.
const FILLER: &str = "0000000000000000000000000000000000000000000000000000000000filler";

/// One file per record, for one process at a time. All calls fail once the directory is removed or emptied. It does
/// not resist a rollback of the directory or the removal of single files.
pub struct Directory(PathBuf, Mutex<Lock>);

impl Directory {
    /// Makes the directory, for its owner alone on Unix. Fails if it is there.
    pub fn create(path: PathBuf) -> std::io::Result<Self> {
        #[allow(unused_mut)]
        let mut make = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut make, 0o700);
        make.create(&path)?;
        File::open(path.join(".."))?.sync_all()?;
        write_private(&path.join(FILLER), &[0; 256])?;
        Self::open(path)
    }

    /// Fails if the directory is missing, was emptied or, on Unix, is open to others. Removes what a crash left of
    /// unfinished writes.
    pub fn open(path: PathBuf) -> std::io::Result<Self> {
        fs::metadata(path.join(FILLER))?;
        #[cfg(unix)]
        if std::os::unix::fs::MetadataExt::mode(&path.metadata()?) & 0o77 != 0 {
            return Err(std::io::ErrorKind::PermissionDenied.into());
        }
        let lock = lock_file(&path.join("in-use"))?;
        for e in fs::read_dir(&path)? {
            let left = e?.path();
            if left.extension().is_some_and(|x| x == "tmp") {
                fs::remove_file(left)?;
            }
        }
        Ok(Directory(path, Mutex::new(lock)))
    }

    /// All stored values.
    pub fn values(&self) -> std::io::Result<impl Iterator<Item = std::io::Result<Vec<u8>>>> {
        fs::metadata(self.0.join(FILLER))?;
        let named = |e: &fs::DirEntry| e.file_name().len() == 64 && e.file_name() != FILLER;
        let all = fs::read_dir(&self.0)?.filter(move |e| e.as_ref().map_or(true, named));
        Ok(all.map(|e| fs::read(e?.path())))
    }

    fn path(&self, name: &[u8]) -> PathBuf {
        self.0.join(
            frame(b"file")
                .put(name)
                .hash(32)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>(),
        )
    }
}

impl Store for Directory {
    fn get(&self, name: &[u8]) -> Result<Option<Vec<u8>>> {
        let path = self.path(name);
        let there = path.try_exists().map_err(|_| Error::Storage)?;
        match fs::read(if there { path } else { self.0.join(FILLER) }) {
            Ok(v) => Ok(Some(v).filter(|_| there)),
            // The record was removed since the test, or the directory is lost.
            Err(e) if e.kind() == ErrorKind::NotFound => fs::metadata(self.0.join(FILLER)).map(|_| None).map_err(|_| Error::Storage),
            Err(_) => Err(Error::Storage),
        }
    }

    fn swap(&self, name: &[u8], old: Option<&[u8]>, new: Option<&[u8]>) -> Result<()> {
        let only = self.1.lock().expect("lock");
        only.held().map_err(|_| Error::Storage)?;
        if !unchanged(self.get(name)?.as_deref(), old) {
            return Err(Error::Conflict);
        }
        let path = self.path(name);
        let write = || match new {
            Some(v) => write_private(&path, v),
            None if old.is_some() => {
                let _ = fs::remove_file(path.with_extension("tmp"));
                fs::remove_file(&path).and_then(|()| File::open(&self.0)?.sync_all())
            }
            None => Ok(()),
        };
        write().map_err(|_| Error::Storage)
    }
}
