//! A store in memory. What is written is kept, so a restart loses nothing, and a sync can take a set time.
use crate::{cpu, fabric::Fabric};
use bytes::{Buf, BufMut};
use commonware_runtime::{BlobVersion, Error, Handle, IoBufs, IoBufsMut, ReadOptions, WriteOptions};
use commonware_utils::sync::Mutex;
use harness::hex;
use std::{
    collections::BTreeMap,
    ops::{Range, RangeInclusive},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering::SeqCst},
    },
};

/// What a name stands for. A handle keeps it after the name is removed.
struct File {
    version: BlobVersion,
    /// Whether a handle on it is alive.
    taken: AtomicBool,
    bytes: Mutex<Vec<u8>>,
}

type Partition = BTreeMap<Vec<u8>, Arc<File>>;

/// The store of one validator.
pub struct Store {
    fabric: Arc<Fabric>,
    sync: u64,
    partitions: Mutex<BTreeMap<String, Partition>>,
}

fn check(partition: &str) -> Result<(), Error> {
    let allowed = |byte: u8| byte.is_ascii_alphanumeric() || b"-_".contains(&byte);
    if partition.is_empty() || !partition.bytes().all(allowed) {
        return Err(Error::PartitionNameInvalid(partition.into()));
    }
    Ok(())
}

/// The places of this many bytes from an offset.
fn span(offset: u64, len: usize) -> Result<Range<usize>, Error> {
    let start = usize::try_from(offset).map_err(|_| Error::OffsetOverflow)?;
    Ok(start..start.checked_add(len).ok_or(Error::OffsetOverflow)?)
}

impl Store {
    /// An empty store, in which a sync takes this many nanoseconds.
    pub fn new(fabric: Arc<Fabric>, sync: u64) -> Arc<Self> {
        Arc::new(Self { fabric, sync, partitions: Mutex::default() })
    }

    pub(crate) fn open(
        self: &Arc<Self>,
        partition: &str,
        name: &[u8],
        versions: RangeInclusive<BlobVersion>,
    ) -> Result<(Blob, u64, BlobVersion), Error> {
        check(partition)?;
        let mut partitions = self.partitions.lock();
        let file = partitions.entry(partition.into()).or_default().entry(name.into()).or_insert_with(|| {
            Arc::new(File { version: *versions.end(), taken: false.into(), bytes: Mutex::default() })
        });
        if !versions.contains(&file.version) {
            return Err(Error::BlobVersionMismatch { expected: versions, found: file.version });
        }
        if file.taken.swap(true, SeqCst) {
            return Err(Error::BlobAlreadyOpen(partition.into(), hex(name)));
        }
        let len = file.bytes.lock().len() as u64;
        Ok((Blob { store: self.clone(), file: file.clone() }, len, file.version))
    }

    pub(crate) fn remove(&self, partition: &str, name: Option<&[u8]>) -> Result<(), Error> {
        check(partition)?;
        let missing = || Error::PartitionMissing(partition.into());
        let mut partitions = self.partitions.lock();
        let Some(name) = name else {
            return partitions.remove(partition).map(drop).ok_or_else(missing);
        };
        let file = partitions.get_mut(partition).ok_or_else(missing)?.remove(name);
        file.map(drop).ok_or_else(|| Error::BlobMissing(partition.into(), hex(name)))
    }

    pub(crate) fn scan(&self, partition: &str) -> Result<Vec<Vec<u8>>, Error> {
        check(partition)?;
        match self.partitions.lock().get(partition) {
            Some(files) => Ok(files.keys().cloned().collect()),
            None => Err(Error::PartitionMissing(partition.into())),
        }
    }

    /// Waits for the work of the task, and gives the time at which a sync that starts then ends.
    async fn begin_sync(&self) -> u64 {
        cpu::pay().await;
        self.fabric.now() + self.sync
    }

    async fn sync(&self) {
        let end = self.begin_sync().await;
        if self.sync > 0 {
            self.fabric.sleep_until(end).await;
        }
    }
}

/// The one handle on a blob.
pub struct Blob {
    store: Arc<Store>,
    file: Arc<File>,
}

impl Blob {
    /// Makes a call on this many bytes from an offset.
    fn view<T>(&self, offset: u64, len: usize, call: impl FnOnce(&[u8]) -> T) -> Result<T, Error> {
        let span = span(offset, len)?;
        self.file.bytes.lock().get(span).map(call).ok_or(Error::BlobInsufficientLength)
    }
}

impl Drop for Blob {
    fn drop(&mut self) {
        self.file.taken.store(false, SeqCst);
    }
}

/// Replaces what the buffers hold by these bytes.
fn fill(bufs: IoBufsMut, bytes: &[u8]) -> IoBufsMut {
    assert!(bytes.len() <= bufs.capacity(), "the buffers are too short for the read");
    match bufs.try_into_single() {
        Ok(mut one) => {
            one.clear();
            one.put_slice(bytes);
            one.into()
        }
        Err(mut many) => {
            let held = many.len();
            many.put_bytes(0, bytes.len().saturating_sub(held));
            many.advance(held.saturating_sub(bytes.len()));
            many.copy_from_slice(bytes);
            many
        }
    }
}

impl commonware_runtime::Blob for Blob {
    async fn read_at_buf(
        &self,
        offset: u64,
        len: usize,
        bufs: impl Into<IoBufsMut> + Send,
        _: ReadOptions,
    ) -> Result<IoBufsMut, Error> {
        self.view(offset, len, |bytes| fill(bufs.into(), bytes))
    }

    async fn read_at(&self, offset: u64, len: usize, _: ReadOptions) -> Result<IoBufsMut, Error> {
        self.view(offset, len, |bytes| bytes.to_vec().into())
    }

    async fn write_at(
        &self,
        offset: u64,
        bufs: impl Into<IoBufs> + Send,
        options: WriteOptions,
    ) -> Result<(), Error> {
        let mut bufs = bufs.into();
        let span = span(offset, bufs.len())?;
        cpu::charge(cpu::STORE, span.len());
        if !span.is_empty() {
            let mut bytes = self.file.bytes.lock();
            if bytes.len() < span.end {
                bytes.resize(span.end, 0);
            }
            bufs.copy_to_slice(&mut bytes[span]);
        }
        if options.contains(WriteOptions::SYNC) {
            self.store.sync().await;
        }
        Ok(())
    }

    async fn resize(&self, len: u64) -> Result<(), Error> {
        self.file.bytes.lock().resize(span(len, 0)?.end, 0);
        Ok(())
    }

    async fn sync(&self) -> Result<(), Error> {
        self.store.sync().await;
        Ok(())
    }

    async fn start_sync(&self) -> Handle<()> {
        let (end, fabric) = (self.store.begin_sync().await, self.store.fabric.clone());
        Handle::from_future(async move {
            fabric.sleep_until(end).await;
            Ok(())
        })
    }
}
