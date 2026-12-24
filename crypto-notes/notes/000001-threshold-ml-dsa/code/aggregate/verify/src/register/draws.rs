//! The values that a key's address expands to (extractable-digest.md, sections 2 and 7). The stream is cut
//! into integers of 6 bytes, each taken modulo 2^46, and those below P are kept.
use crate::oracle::Stream;
use crate::oracle::streams;
use crate::register::Runner;
use alloc::vec;
use alloc::vec::Vec;

/// Coefficients of each half of a pair.
pub(crate) const RING: usize = 4096;
/// The bytes of a pair's stream that are read.
const BYTES: usize = 51_600;
pub(crate) const DRAWS: usize = BYTES / 6;
/// The product of the two primes.
pub(crate) const BIG_P: u64 = 8_380_417 * 8_257_537;

/// A key's address: the first 8 bytes of its tr.
pub(crate) fn address(tr: &[u8; 64]) -> u64 {
    u64::from_le_bytes([tr[0], tr[1], tr[2], tr[3], tr[4], tr[5], tr[6], tr[7]])
}

/// The form of a stream: its label, its count of draws, and the count of values that a key needs.
#[derive(Clone, Copy)]
pub(crate) struct Draws {
    pub(crate) stream: Stream,
    pub(crate) draws: usize,
    pub(crate) need: usize,
}
const PAIRS: Draws = Draws { stream: Stream::RingPair, draws: DRAWS, need: 2 * RING };

/// The values of at most eight addresses, or the first of them that is short. from numbers the first.
fn eight(d: &Draws, addresses: &[u64], from: u32, out: &mut [u64]) -> Result<(), u32> {
    let n = addresses.len();
    assert!(n <= 8 && out.len() >= d.need * n);
    let lanes: [u64; 8] = core::array::from_fn(|k| addresses.get(k).copied().unwrap_or(0));
    let mut words = vec![[0u64; 8]; 8 * (6 * d.draws).div_ceil(64)];
    streams(d.stream, &lanes, n, &mut words);
    for k in 0..n {
        let byte = |i: usize| (words[i / 8][k] >> (8 * (i % 8))) as u8;
        if keep_n(byte, d.draws, &mut out[d.need * k..d.need * (k + 1)]) < d.need {
            return Err(from + k as u32);
        }
    }
    Ok(())
}
/// Counts the draws that are kept, and writes the first of them to out.
pub(crate) fn keep_n(byte: impl Fn(usize) -> u8, draws: usize, out: &mut [u64]) -> usize {
    let mut kept = 0;
    for d in 0..draws {
        let v = (0..6).fold(0u64, |v, b| v | u64::from(byte(6 * d + b)) << (8 * b)) % (1 << 46);
        if v < BIG_P {
            if let Some(o) = out.get_mut(kept) {
                *o = v
            }
            kept += 1
        }
    }
    kept
}

/// The pairs of these addresses, one after the other, or the least that is short.
pub(crate) fn pairs(addresses: &[u64], runner: &dyn Runner) -> Result<Vec<u64>, usize> {
    draw(&PAIRS, addresses, runner)
}
/// The pairs of these slots of a table under its salt.
pub(crate) fn pairs_under(
    sigma: &[u64; crate::oracle::SALT_WORDS],
    slots: &[u64],
    runner: &dyn Runner,
) -> Result<Vec<u64>, usize> {
    draw(&Draws { stream: Stream::AnyPair(*sigma), ..PAIRS }, slots, runner)
}
/// The values of these addresses, or the least that is short. Each job writes its own part, and the caller's
/// thread does each job that the runner left.
pub(crate) fn draw(d: &Draws, addresses: &[u64], runner: &dyn Runner) -> Result<Vec<u64>, usize> {
    let need = d.need;
    let n = addresses.len();
    let jobs = n.div_ceil(8);
    let out: Vec<[core::sync::atomic::AtomicU32; 2]> = (0..need * n).map(|_| Default::default()).collect();
    let short: Vec<core::sync::atomic::AtomicU32> =
        (0..jobs).map(|_| core::sync::atomic::AtomicU32::new(u32::MAX)).collect();
    let done: Vec<core::sync::atomic::AtomicBool> =
        (0..jobs).map(|_| core::sync::atomic::AtomicBool::new(false)).collect();
    let job = |j: usize| {
        let m = (n - 8 * j).min(8);
        let mut o = vec![0u64; need * m];
        let r = eight(d, &addresses[8 * j..][..m], (8 * j) as u32, &mut o);
        for (x, v) in out[need * 8 * j..].iter().zip(&o) {
            x[0].store(*v as u32, core::sync::atomic::Ordering::Relaxed);
            x[1].store((*v >> 32) as u32, core::sync::atomic::Ordering::Relaxed)
        }
        if let Err(i) = r {
            short[j].store(i, core::sync::atomic::Ordering::Relaxed)
        }
        done[j].store(true, core::sync::atomic::Ordering::Release)
    };
    runner.run(jobs, &|j| {
        if j < jobs {
            job(j)
        }
    });
    for (j, flag) in done.iter().enumerate() {
        if !flag.load(core::sync::atomic::Ordering::Acquire) {
            job(j)
        }
    }
    if let Some(i) =
        short.iter().map(|x| x.load(core::sync::atomic::Ordering::Relaxed)).find(|&i| i != u32::MAX)
    {
        return Err(i as usize);
    }
    Ok(out
        .into_iter()
        .map(|[low, high]| u64::from(low.into_inner()) | u64::from(high.into_inner()) << 32)
        .collect())
}

/// The 32 rows of a pair modulo one prime: coefficient u of part t is coefficient 16 u + t.
pub(crate) fn pair_rows(pair: &[u64], prime: u32) -> Vec<u32> {
    assert_eq!(pair.len(), 2 * RING);
    let mut rows = vec![0u32; 32 * 256];
    for (x, &v) in pair.iter().enumerate() {
        let (poly, c) = (x / RING, x % RING);
        rows[(16 * poly + c % 16) * 256 + c / 16] = (v % u64::from(prime)) as u32
    }
    rows
}
