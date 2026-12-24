//! What the calls share: errors, threads and bytes.
use aggregate_verify::Check;
use aggregate_verify::Failure;
use aggregate_verify::Refusal;
use core::num::NonZeroUsize;
use rayon::ThreadPool;
use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;

/// The attempts at one proof. Each takes the next value of a counter that the proof holds.
const ATTEMPTS: u64 = 4;
/// The stack of a worker, in bytes.
const STACK: usize = 64 << 20;

/// A failure of set-up or of the prover, or an argument that no pinned system or shard serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The threads of the pools could not be started.
    Threads,
    /// No pinned system serves the call, or one failed its test at loading.
    System,
    /// The shard holds no key, or the key table was not built or does not lead to the header or the pin.
    KeyTable,
    /// The prover gave no proof.
    Prover,
    /// The check of an own proof failed.
    Refused,
    /// A call panicked, or the thread that waits for it could not start.
    Panic,
}

/// Why a call gave no proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// No input.
    Empty,
    /// Other headers, shards, sizes or messages; an index with two messages; a list number skipped or past 3.
    Mismatch,
    /// Two middle proofs share a signer in one tuple.
    Overlap,
    /// More inputs, message blocks, or inner proofs or signers in one tuple, than a proof takes.
    TooMany,
    /// The tree would pass its greatest depth.
    TooDeep,
    /// A fault: that of the last attempt, or one that arose outside the attempts.
    Fault(Fault),
}
fn pool(threads: NonZeroUsize) -> Result<ThreadPool, Fault> {
    let builder = rayon::ThreadPoolBuilder::new().num_threads(threads.get()).stack_size(STACK);
    builder.build().map_err(|_| Fault::Threads)
}
/// The result of f, with a panic turned into an error.
pub(super) fn caught<T, E>(panic: fn() -> E, f: impl FnOnce() -> Result<T, E>) -> Result<T, E> {
    catch_unwind(AssertUnwindSafe(f)).unwrap_or_else(|_| Err(panic()))
}
/// The first attempt that succeeds.
pub(super) fn attempts<T>(attempt: impl Fn(u64) -> Result<T, Fault>) -> Result<T, ProveError> {
    let mut last = Fault::Prover;
    for counter in 0..ATTEMPTS {
        match caught(|| Fault::Panic, || attempt(counter)) {
            Ok(x) => return Ok(x),
            Err(e) => last = e,
        }
    }
    Err(ProveError::Fault(last))
}
/// A pool that serves one call at a time. A call enters through a thread with a large stack.
pub(super) struct Threads {
    one: std::sync::Mutex<()>,
    door: ThreadPool,
    pool: ThreadPool,
}
impl Threads {
    pub(super) fn new(threads: NonZeroUsize) -> Result<Self, Fault> {
        Ok(Self { one: std::sync::Mutex::new(()), door: pool(NonZeroUsize::MIN)?, pool: pool(threads)? })
    }
    /// Runs f with the pool. A caller that is a worker of another pool waits on a plain thread, so that it takes no
    /// second call while it holds the lock.
    pub(super) fn call<T: Send, E: Send>(
        &self,
        panic: fn() -> E,
        f: impl FnOnce(&ThreadPool) -> Result<T, E> + Send,
    ) -> Result<T, E> {
        let _one = self.one.lock().unwrap_or_else(|e| e.into_inner());
        let enter = || self.door.install(|| caught(panic, || f(&self.pool)));
        if rayon::current_thread_index().is_none() {
            enter()
        } else {
            std::thread::scope(|scope| {
                let waiter = std::thread::Builder::new().stack_size(1 << 20);
                match waiter.spawn_scoped(scope, enter) {
                    Ok(w) => w.join().unwrap_or_else(|_| Err(panic())),
                    Err(_) => Err(panic()),
                }
            })
        }
    }
}
pub(super) fn put_words(b: &mut Vec<u8>, w: &[u64]) {
    b.extend(w.iter().flat_map(|x| x.to_le_bytes()))
}
pub(super) fn put_bitmap(b: &mut Vec<u8>, n: usize, bits: &[u64]) {
    b.extend((0..n.div_ceil(8)).map(|i| (bits[i / 8] >> (8 * (i % 8))) as u8))
}
pub(super) fn words(b: &[u8]) -> Vec<u64> {
    b.as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect()
}
/// The bitmap in these bytes. It refuses no set bit, and a set bit from n on.
pub(super) fn bitmap(b: &[u8], n: usize, words: usize) -> Result<Vec<u64>, Refusal> {
    let mut bits = vec![0u64; words];
    for (i, &x) in b.iter().enumerate() {
        bits[i / 8] |= u64::from(x) << (8 * (i % 8))
    }
    let set = |i: usize| bits[i / 64] >> (i % 64) & 1 == 1;
    if !(0..n).any(set) || (n..8 * b.len()).any(set) {
        return Err(Refusal::Bitmap);
    }
    Ok(bits)
}
/// The indices of the set bits, counted from first.
pub(super) fn indices_in(bits: &[u64], first: u32) -> impl Iterator<Item = u32> + '_ {
    let set = (0..64 * bits.len() as u32).filter(|&i| bits[i as usize / 64] >> (i % 64) & 1 == 1);
    set.map(move |i| first + i)
}
/// The refusal of a proof that a native verifier does not accept.
pub(super) fn refused(what: Check) -> Refusal {
    Refusal::Proof(Failure::Check(what))
}
