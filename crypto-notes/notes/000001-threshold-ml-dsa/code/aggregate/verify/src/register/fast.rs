//! The tree over a key table. Each job takes a few cosets, hashes their rows eight at a time while they are
//! in cache, and climbs to the base level. The caller's thread then climbs to the cap.
use crate::Error;
use crate::inner_hash::MSG;
use crate::inner_hash::Salt;
use crate::inner_hash::dom;
use crate::inner_hash::hw;
use crate::inner_hash::iv_salted;
use crate::keccak::Wide;
use crate::keccak::permute_wide;
use crate::register::HB;
use crate::register::NP;
use crate::register::check_par;
use crate::register::fq::Q;
use crate::register::fq::SUB;
use crate::register::fq::SUB_LOG;
use crate::register::lanes;
use crate::register::lanes::BLK;
use crate::register::lanes::Msg;
use crate::register::mldsa::N;
use alloc::borrow::Cow;
use alloc::vec::Vec;
use core::sync::atomic::AtomicBool;
use core::sync::atomic::AtomicU32;
use core::sync::atomic::Ordering::Acquire;
use core::sync::atomic::Ordering::Relaxed;
use core::sync::atomic::Ordering::Release;

/// Cosets in one job.
const PER_JOB: usize = 4;
/// Rounds of Keccak-p in a call of the inner hash.
const ROUNDS: usize = 12;

/// Runs the jobs of a computation, on any threads and in any order. A runner that skips or repeats jobs
/// cannot change the result: jobs write the same values each time, and the computation does what is left.
pub trait Runner {
    /// Calls f(i) for each i below jobs.
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync));
}
/// Runs each job on the caller's thread, in order.
pub struct Serial;
impl Runner for Serial {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        (0..jobs).for_each(f)
    }
}

/// The level that jobs climb to: HB, rounded down to whole steps of the tree.
fn base_level(par: &[u64; 7]) -> usize {
    HB / par[5] as usize * par[5] as usize
}

/// The commitment and the base level under the ring digest, from the rows of all slots: the keys' rows, and
/// the pairs' rows modulo each prime. It refuses wrong lengths and values at or above their prime.
pub fn base_from_rows_ring<const D: usize>(
    par: &[u64; 7],
    salt: &Salt,
    data: &[u32],
    pairs: [&[u32]; 2],
    n_keys: usize,
    runner: &dyn Runner,
) -> Result<(Vec<u64>, Vec<u64>), Error> {
    base_from_rows::<D, { lanes::PAIR_ROWS }, 1>(par, salt, data, pairs, n_keys, runner)
}
/// The same under the module digest, with the entries of each matrix as rows.
pub fn base_from_rows_module<const D: usize>(
    par: &[u64; 7],
    salt: &Salt,
    data: &[u32],
    pairs: [&[u32]; 2],
    n_keys: usize,
    runner: &dyn Runner,
) -> Result<(Vec<u64>, Vec<u64>), Error> {
    base_from_rows::<D, { crate::register::matrix::ENTRIES }, 3>(par, salt, data, pairs, n_keys, runner)
}
fn base_from_rows<const D: usize, const PR: usize, const CODE: u64>(
    par: &[u64; 7],
    salt: &Salt,
    data: &[u32],
    pairs: [&[u32]; 2],
    n_keys: usize,
    runner: &dyn Runner,
) -> Result<(Vec<u64>, Vec<u64>), Error> {
    commit::<D, _>(par, salt, &columns_of::<PR, CODE>(par, data, pairs, n_keys)?, n_keys, runner)
}
/// The same for a table of pairs with no key (unregistered-keys.md, section 2).
pub fn base_from_pairs<const D: usize>(
    par: &[u64; 7],
    salt: &Salt,
    pairs: [&[u32]; 2],
    runner: &dyn Runner,
) -> Result<(Vec<u64>, Vec<u64>), Error> {
    check_par(par)?;
    let (keys, indices) = (alloc::vec![0; (NP * N) << par[0]], 1 << par[0]);
    commit::<D, _>(
        par,
        salt,
        &lanes::Keyless(columns_of::<{ lanes::PAIR_ROWS }, 1>(par, &keys, pairs, indices)?),
        indices,
        runner,
    )
}
fn columns_of<const PR: usize, const CODE: u64>(
    par: &[u64; 7],
    data: &[u32],
    pairs: [&[u32]; 2],
    n_keys: usize,
) -> Result<lanes::Columns<PR, CODE>, Error> {
    check_par(par)?;
    let ln = par[0] as usize;
    let len = (PR * N) << ln;
    if data.len() != (NP * N) << ln
        || data.iter().any(|&v| v >= Q)
        || pairs[0].len() != len
        || pairs[1].len() != len
        || pairs[0].iter().any(|&v| v >= Q)
        || pairs[1].iter().any(|&v| v >= crate::register::fq::P2)
        || n_keys == 0
        || n_keys > 1 << ln
    {
        return Err(Error::Encoding);
    }
    let mut msg = lanes::Columns::<PR, CODE>::new(Msg::new(data, ln));
    for (m, rows) in msg.pairs.iter_mut().zip(pairs) {
        for (i, r) in rows.chunks_exact(PR * N).enumerate() {
            m.put(i, r)
        }
    }
    Ok(msg)
}

/// The commitment and the base level of the tree over these columns.
pub(crate) fn commit<const D: usize, S: lanes::Cosets>(
    par: &[u64; 7],
    salt: &Salt,
    msg: &S,
    n_keys: usize,
    runner: &dyn Runner,
) -> Result<(Vec<u64>, Vec<u64>), Error> {
    let [ln, nc, _, _, cap_log, arity_log, _] = par.map(|x| x as usize);
    assert_eq!(ln, msg.ln(), "the columns of par's class");
    let (cols, kb, h, bl) = (msg.cols(), nc.trailing_zeros() as usize, hw::<D>(), base_level(par));
    // Each domain and initial state is checked here, so that nothing inside a job can fail.
    let dleaf = dom::registry(dom::KEY_ROW, ln as u64, HB as u64, msg.code())?;
    let dnode = dom::registry(dom::KEY_NODE, ln as u64, HB as u64, msg.code())?;
    let leaf_iv = iv_salted(par[6], dleaf, cols / 2, salt)?;
    let mut node_iv = [[0u64; 25]; 5];
    for (a, y) in node_iv.iter_mut().enumerate().skip(1).take(arity_log) {
        *y = iv_salted(par[6], dnode, h << a, salt)?
    }
    // A coset's digests at the base level are whole subtrees. Digest s of coset k takes the index of position
    // 2^bl s, shifted right by bl.
    let (per, rb, jobs) = (SUB >> bl, SUB_LOG - cap_log - bl, nc.div_ceil(PER_JOB));
    let place = |k: usize, s: usize| ((s >> rb) << kb | k) << rb | (s & ((1 << rb) - 1));
    // A job sets its flag with Release after its last store, so a job that was cut short is done again.
    let table: Vec<AtomicU32> = (0..2 * nc * per * h).map(|_| AtomicU32::new(0)).collect();
    let done: Vec<AtomicBool> = (0..jobs).map(|_| AtomicBool::new(false)).collect();
    // One step of the tree: the nodes over each 2^a digests of the level below.
    let step = |below: &[u64], a: usize, up: &mut Vec<u64>| {
        let len = h << a;
        hash_many::<D>(below.len() / len, &node_iv[a], |i, w| below[i * len + w], len, up);
    };
    let job = |j: usize| {
        let mut work = msg.work();
        let (mut a, mut b) = (Vec::with_capacity(BLK * h), Vec::with_capacity(BLK * h));
        for k in j * PER_JOB..nc.min((j + 1) * PER_JOB) {
            msg.coset(k, &mut work, &mut |s0, vals| {
                let word = |i: usize, w: usize| {
                    vals[i * cols + 2 * w] as u64 | (vals[i * cols + 2 * w + 1] as u64) << 32
                };
                hash_many::<D>(BLK, &leaf_iv, word, cols / 2, &mut a);
                for _ in 0..bl / arity_log {
                    step(&a, arity_log, &mut b);
                    core::mem::swap(&mut a, &mut b);
                }
                for (i, g) in a.chunks_exact(h).enumerate() {
                    let at = place(k, (s0 >> bl) + i) * h;
                    for (w, &x) in g.iter().enumerate() {
                        table[2 * (at + w)].store(x as u32, Relaxed);
                        table[2 * (at + w) + 1].store((x >> 32) as u32, Relaxed);
                    }
                }
            });
        }
        done[j].store(true, Release);
    };
    runner.run(jobs, &|j| {
        if j < jobs {
            job(j)
        }
    });
    // Each job that the runner did not finish.
    for (j, d) in done.iter().enumerate() {
        if !d.load(Acquire) {
            job(j)
        }
    }
    let base: Vec<u64> = table
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| p[0].load(Relaxed) as u64 | (p[1].load(Relaxed) as u64) << 32)
        .collect();
    drop(table);
    let top = SUB_LOG + kb - cap_log;
    let mut level = Cow::Borrowed(&base[..]);
    for l in (bl..top).step_by(arity_log) {
        let mut up = Vec::new();
        step(&level, arity_log.min(top - l), &mut up);
        level = Cow::Owned(up);
    }
    let com = [&[n_keys as u64], &level[..]].concat();
    Ok((com, base))
}

/// The digests of n messages of len words under one initial state. word(i, w) is word w of message i.
fn hash_many<const D: usize>(
    n: usize,
    y: &[u64; 25],
    word: impl Fn(usize, usize) -> u64,
    len: usize,
    out: &mut Vec<u64>,
) {
    let calls = len.div_ceil(MSG).max(1);
    out.clear();
    out.reserve(n * hw::<D>());
    for g in (0..n).step_by(8) {
        let m = (n - g).min(8);
        let mut s: Wide = core::array::from_fn(|l| [y[l]; 8]);
        for c in 0..calls {
            for (l, lane) in s.iter_mut().enumerate().take(MSG) {
                let at = c * MSG + l;
                for (k, x) in lane.iter_mut().enumerate() {
                    *x = if k < m && at < len { word(g + k, at) } else { 0 }
                }
            }
            s[MSG] = [0; 8];
            permute_wide(&mut s, (1u16 << m).wrapping_sub(1) as u8, ROUNDS);
        }
        for k in 0..m {
            out.extend(s[..hw::<D>()].iter().map(|lane| lane[k]))
        }
    }
}
