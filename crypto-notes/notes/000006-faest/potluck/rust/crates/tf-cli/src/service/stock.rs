//! The coordinator's presignatures, one file each.

use super::lock;
use crate::Result;
use crate::home::{create, hex, read, unhex, write};
use faest::PublicKey;
use std::collections::VecDeque;
use std::fs::{self, File};
use std::path::PathBuf;
use std::sync::Mutex;
use tf_threshold::Sid;
use tf_threshold::potluck::Presignature;

pub struct Stock {
    directory: PathBuf,
    ready: Mutex<VecDeque<Sid>>,
}

impl Stock {
    /// Refuses a stock that was made under other `settings`, since every attempt to use it would waste it.
    pub fn open(directory: PathBuf, settings: &str) -> Result<Self> {
        fs::create_dir_all(&directory)?;
        let sid = |entry: fs::DirEntry| Sid::try_from(unhex(entry.file_name().to_str()?)?).ok();
        let entries = fs::read_dir(&directory)?.collect::<std::io::Result<Vec<_>>>()?;
        let ready: VecDeque<_> = entries.into_iter().filter_map(sid).collect();

        let note = directory.with_extension("settings");
        if ready.is_empty() {
            write(&note, settings.as_bytes())?;
            File::open(note)?.sync_all()?;
        } else if read(&note)? != settings.as_bytes() {
            let (directory, note) = (directory.display(), note.display());
            return Err(format!("the settings differ from {note}; restore them or delete {directory}").into());
        }
        Ok(Self { directory, ready: Mutex::new(ready) })
    }

    pub fn count(&self) -> usize {
        lock(&self.ready).len()
    }

    pub fn sids(&self) -> Vec<Sid> {
        lock(&self.ready).iter().copied().collect()
    }

    /// This does not wait for the disk, since losing a presignature only wastes it.
    pub fn add(&self, sid: Sid, encoding: &[u8]) -> Result<()> {
        create(&self.directory, &hex(&sid), encoding)?;
        lock(&self.ready).push_back(sid);
        Ok(())
    }

    /// Removes the first in the queue of those with the lowest `cost`, passing over those without one. If
    /// this is done `durably`, not even a crash can make the stock hand it out again.
    pub fn take(
        &self,
        key: &PublicKey,
        durably: bool,
        cost: impl Fn(&Sid) -> Option<usize>,
    ) -> Result<Option<Presignature>> {
        let next = || {
            let mut ready = lock(&self.ready);
            let cheapest =
                || Some(ready.iter().zip(0..).filter_map(|(sid, i)| Some((cost(sid)?, i))).min()?.1);
            let position = ready.iter().position(|sid| cost(sid) == Some(0)).or_else(cheapest)?;
            ready.remove(position)
        };
        while let Some(sid) = next() {
            let path = self.directory.join(hex(&sid));
            let encoding = read(&path)?;
            fs::remove_file(path)?;
            if durably {
                File::open(&self.directory)?.sync_all()?;
            }
            // A crash can leave an incomplete file.
            match Presignature::from_bytes(key, &encoding) {
                Ok(presignature) if presignature.sid() == sid => return Ok(Some(presignature)),
                _ => continue,
            }
        }
        Ok(None)
    }
}

#[test]
fn a_planted_link_is_not_followed() {
    let home = std::env::temp_dir().join(format!("tf-stock-{}", hex(&tf_core::prg::os_random::<16>())));
    let (stock, share) = (Stock::open(home.join("stock"), "").unwrap(), home.join("share.key"));
    write(&share, b"secret").unwrap();
    std::os::unix::fs::symlink(&share, home.join("stock").join(hex(&[1; 32]))).unwrap();
    assert!(stock.add([1; 32], b"public").is_err() && stock.add([2; 32], b"public").is_ok());
    assert_eq!(read(&share).unwrap(), b"secret");

    std::os::unix::fs::symlink(&home, home.join("linked")).unwrap();
    assert!(Stock::open(home.join("linked"), "").unwrap().add([3; 32], b"public").is_err());
    fs::remove_dir_all(home).unwrap();
}

#[test]
fn settings_and_durable_removals_reach_the_disk() {
    let home = std::env::temp_dir().canonicalize().unwrap().join(hex(&tf_core::prg::os_random::<16>()));
    let stock = Stock::open(home.join("stock"), "").unwrap();
    assert_eq!(crate::sync_tests::synced(&home), "stock.settings");
    let scheme = faest::Scheme { params: faest::EM_128F, variant: faest::Variant::Prime };
    for (durably, synced) in [(false, ""), (true, "stock")] {
        stock.add([1; 32], b"incomplete").unwrap();
        assert!(
            stock.take(&PublicKey::from_bytes(scheme, &[0; 32]), durably, |_| Some(0)).unwrap().is_none()
        );
        assert_eq!(crate::sync_tests::synced(&home), synced);
    }
    fs::remove_dir_all(home).unwrap();
}
