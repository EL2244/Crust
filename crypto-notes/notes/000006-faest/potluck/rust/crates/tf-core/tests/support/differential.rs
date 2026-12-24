//! Common to all comparisons with another team's library: loading it, inputs and counts.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{CString, c_char, c_int, c_void};
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use tf_core::{Prg, shake::tagged_hash};

unsafe extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
}

/// The function `name` of the shared library at `path`.
///
/// # Safety
///
/// `F` must be the type of a pointer to that function.
pub unsafe fn function<F: Copy>(path: &str, name: &str) -> F {
    const RTLD_NOW: c_int = 2;
    let [c_path, c_name] = [path, name].map(|text| CString::new(text).unwrap());
    // SAFETY: both strings end in zero; the library is never unloaded; the caller vouches for `F`.
    unsafe {
        let library = dlopen(c_path.as_ptr(), RTLD_NOW);
        assert!(!library.is_null(), "cannot load {path}");
        let address = dlsym(library, c_name.as_ptr());
        assert!(!address.is_null(), "{path} has no {name}");
        std::mem::transmute_copy(&address)
    }
}

/// A number below `bound`.
pub fn below(prg: &mut Prg, bound: usize) -> usize {
    usize::from_le_bytes(prg.bytes()) % bound
}

/// A start for the search for a counter, between 2^16 and 2^32 - 2^24.
pub fn later(prg: &mut Prg) -> u32 {
    ((u32::from_le_bytes(prg.bytes()) | 1 << 31) >> below(prg, 16)).min(u32::MAX - (1 << 24))
}

/// Random bytes, except that on a quarter of calls they are all zero, all one, or have one bit set or clear.
pub fn edge<const N: usize>(prg: &mut Prg) -> [u8; N] {
    let (mut bytes, bit) = (prg.bytes(), below(prg, 8 * N));
    if let kind @ 0..4 = below(prg, 16) {
        bytes = [[0, 0xff][kind % 2]; N];
        bytes[bit / 8] ^= ((kind / 2) << (bit % 8)) as u8;
    }
    bytes
}

/// Message for the given round. Lengths run through three blocks of SHAKE128; every 64th message is up
/// to a megabyte long.
pub fn message(prg: &mut Prg, round: usize) -> Vec<u8> {
    let length = if round % 64 == 63 { below(prg, 1 << 20) >> below(prg, 10) } else { round % 512 };
    let mut message = vec![0; length];
    prg.fill(&mut message);
    message
}

/// A copy of `bytes` with one change in the field marked by `range`.
pub fn damage(prg: &mut Prg, bytes: &[u8], range: Range<usize>) -> Vec<u8> {
    let mut copy = bytes.to_vec();
    while copy == bytes {
        let field = &mut copy[range.clone()];
        match below(prg, 8) {
            0 => field.fill(0),
            1 => field.fill(0xff),
            2 => prg.fill(field),
            _ => field[below(prg, field.len())] ^= 1 << below(prg, 8),
        }
    }
    copy
}

/// Copies of `bytes` that are too short or too long.
pub fn resized(prg: &mut Prg, bytes: &[u8]) -> impl Iterator<Item = Vec<u8>> {
    let lengths = [0, below(prg, bytes.len()), bytes.len() - 1, bytes.len() + 1, bytes.len() + 16];
    lengths.into_iter().map(|length| bytes.iter().copied().chain([0; 16]).take(length).collect())
}

/// By kind of case, how often both sides said yes and how often both said no.
#[derive(Default)]
pub struct Counts(BTreeMap<&'static str, [usize; 2]>);

impl Counts {
    /// Counts one case. Panics if the sides differ, or differ from what the kind of case implies.
    pub fn add(&mut self, kind: &'static str, ours: bool, theirs: bool, expected: Option<bool>) {
        assert_eq!(ours, theirs, "{kind}: our verdict and theirs");
        assert_eq!(ours, expected.unwrap_or(ours), "{kind}: both verdicts and the expected one");
        self.0.entry(kind).or_default()[usize::from(!ours)] += 1;
    }
}

/// Runs `compare(set, prg, rounds)` on all cores, 16 rounds at a time. It returns its counts and a
/// digest of our code's output. Their sums are printed as a table with a column for each set.
pub fn run<S: Copy + Sync>(
    sets: &[(&str, S)],
    compare: impl Fn(S, &mut Prg, Range<usize>) -> (Counts, [u8; 4]) + Sync,
) {
    let rounds: usize = std::env::var("ROUNDS").map_or(2048, |rounds| rounds.parse().unwrap());
    let jobs = (0..rounds).step_by(16).flat_map(|first| (0..sets.len()).map(move |set| (set, first)));
    let (jobs, results) = (Mutex::new(jobs), sets.iter().map(|_| Mutex::default()).collect::<Vec<_>>());
    let failed = AtomicBool::new(false);
    let work = || {
        while let Some((set, first)) = { jobs.lock().unwrap().next() } {
            let seed = tagged_hash(sets[set].0, &[&first.to_le_bytes()]).bytes();
            let job = || compare(sets[set].1, &mut Prg::new(seed), first..rounds.min(first + 16));
            // The other jobs keep running, so that the differences found do not depend on the number of cores.
            let Ok((counts, digest)) = catch_unwind(AssertUnwindSafe(job)) else {
                failed.store(true, Ordering::Relaxed);
                continue;
            };
            let (total, sum): &mut (Counts, u32) = &mut results[set].lock().unwrap();
            *sum = sum.wrapping_add(u32::from_be_bytes(digest));
            for (kind, [yes, no]) in counts.0 {
                let entry = total.0.entry(kind).or_default();
                *entry = [entry[0] + yes, entry[1] + no];
            }
        }
    };
    let cores = std::thread::available_parallelism().unwrap().get();
    std::thread::scope(|scope| (0..cores).for_each(|_| drop(scope.spawn(work))));
    assert!(!failed.into_inner());

    let results: Vec<_> = results.into_iter().map(|result| result.into_inner().unwrap()).collect();
    let row = |head: &str, cells: Vec<String>| println!("| {head} | {} |", cells.join(" | "));
    row("Case", sets.iter().map(|(name, _)| name.to_string()).collect());
    row("---", vec!["--:".into(); sets.len()]);
    for kind in results.iter().flat_map(|(counts, _)| counts.0.keys()).collect::<BTreeSet<_>>() {
        let cell =
            |counts: &Counts| counts.0.get(kind).map_or("0 / 0".into(), |[yes, no]| format!("{yes} / {no}"));
        row(kind, results.iter().map(|(counts, _)| cell(counts)).collect());
    }
    row("digest of our signatures", results.iter().map(|(_, sum)| format!("{sum:08x}")).collect());
}
