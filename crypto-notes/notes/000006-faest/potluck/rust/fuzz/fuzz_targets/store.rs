//! The store of tfaest.
#![no_main]

use std::path::Path;
use tf_core::shake::tagged_hash;
use tf_fuzz::{disk::Disk, group::Group, store::FileStore};
use tf_threshold::{SOURCE_CHECKSUM, Sid};

struct Ours(FileStore);

impl std::ops::Deref for Ours {
    type Target = FileStore;
    fn deref(&self) -> &FileStore {
        &self.0
    }
}

impl Disk for Ours {
    const SLOT: usize = 512;

    fn open(path: &Path) -> tf_net::Result<Self> {
        FileStore::open(path, &Group::get(0).keys[0]).map(Self)
    }

    fn held(&self) -> Vec<Sid> {
        self.0.held()
    }

    fn discard(&self, sid: Sid) {
        self.0.discard(&[sid]).unwrap();
    }

    fn checksum(body: &[u8]) -> [u8; 32] {
        let owner = Group::get(0).keys[0].fingerprint();
        tagged_hash("threshold-faest store slot", &[&owner, body, SOURCE_CHECKSUM.as_bytes()]).bytes()
    }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| tf_fuzz::disk::run::<Ours>(&mut tf_fuzz::Input(data)));
