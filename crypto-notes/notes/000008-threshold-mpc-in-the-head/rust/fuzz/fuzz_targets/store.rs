//! The store of tmqom.
#![no_main]

use mqom_fuzz::{Group, store::FileStore};
use mqom_threshold::{SOURCES, Sid};
use std::path::Path;
use tf_core::shake::tagged_hash;
use tf_fuzz::disk::Disk;

struct Ours(FileStore);

impl std::ops::Deref for Ours {
    type Target = FileStore;
    fn deref(&self) -> &FileStore {
        &self.0
    }
}

impl Disk for Ours {
    const SLOT: usize = 1024;

    fn open(path: &Path) -> tf_net::Result<Self> {
        FileStore::open(path, &Group::get(0).keys[0]).map(Self)
    }

    fn held(&self) -> Vec<Sid> {
        self.0.held()
    }

    fn discard(&self, sid: Sid) {
        let held = self.held().contains(&sid);
        assert_eq!(self.0.discard(sid).is_ok(), held);
    }

    fn checksum(body: &[u8]) -> [u8; 32] {
        let owner = Group::get(0).keys[0].fingerprint();
        tagged_hash("tmqom store slot", &[&owner, body, SOURCES.concat().as_bytes()]).bytes()
    }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| tf_fuzz::disk::run::<Ours>(&mut tf_fuzz::Input(data)));
