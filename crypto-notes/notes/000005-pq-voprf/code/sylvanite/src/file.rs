//! The client's record in a file (feature `std`).

use crate::Store;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Write};
use std::path::PathBuf;
use std::vec::Vec;

/// The file `record` in a directory of its own, which `lock` locks. It fails while the directory is missing, and in a
/// forked process, whose open sessions are copies. It does not resist a rollback or the removal of the file, and `open`
/// makes a missing directory anew. Only the application may have access to the directory: on Unix its mode is set or
/// checked, not its owner. Tested on Linux only.
pub struct FileStore(PathBuf, Option<File>, u32);

impl FileStore {
    pub fn open(dir: PathBuf) -> io::Result<Self> {
        let made = std::path::absolute(&dir)?.ancestors().take_while(|d| !d.exists()).count();
        let mut make = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut make, 0o700);
        make.recursive(true).create(&dir)?;
        let dir = dir.canonicalize()?;
        #[cfg(unix)]
        if std::os::unix::fs::MetadataExt::mode(&dir.metadata()?) & 0o77 != 0 {
            return Err(ErrorKind::PermissionDenied.into());
        }
        dir.ancestors().skip(1).take(made.max(1)).try_for_each(|d| File::open(d)?.sync_all())?;
        Ok(FileStore(dir, None, std::process::id()))
    }

    fn hold(&self) -> io::Result<File> {
        let dir = File::open(&self.0)?;
        dir.lock().map(|()| dir)
    }

    fn current(&self) -> Option<Vec<u8>> {
        if self.2 != std::process::id() {
            return None;
        }
        match fs::read(self.0.join("record")) {
            Err(e) if e.kind() == ErrorKind::NotFound => self.0.metadata().ok().map(|_| Vec::new()),
            r => r.ok().filter(|b| !b.is_empty()),
        }
    }

    fn replace(&self, record: &[u8]) -> io::Result<()> {
        // A new file, so that no link is followed.
        let _ = fs::remove_file(self.0.join("record.tmp"));
        let mut fresh = File::create_new(self.0.join("record.tmp"))?;
        fresh.write_all(record)?;
        fresh.sync_all()?;
        fs::rename(self.0.join("record.tmp"), self.0.join("record"))?;
        File::open(&self.0)?.sync_all()
    }
}

impl Store for FileStore {
    fn lock(&mut self) -> bool {
        self.release();
        self.1 = self.hold().ok();
        self.1.is_some()
    }

    fn read(&mut self) -> Option<Vec<u8>> {
        self.current()
    }

    fn swap(&mut self, old: &[u8], new: &[u8]) -> bool {
        self.1.is_some() && self.current().as_deref() == Some(old) && self.replace(new).is_ok()
    }

    fn release(&mut self) {
        // A forked process shares the lock, and must not lift it for its parent.
        self.1.take().filter(|_| self.2 == std::process::id()).map(|dir| dir.unlock());
    }
}
