//! The prover's side of committing an oracle: it encodes columns of words with the code of
//! specs/aggregate-proof-system.md, section 4, and builds the Merkle tree over the rows of the codeword.
//! The trusted side lives in `circuits::boolean::commit`, whose items this module re-exports.
//! Its submodules open queried rows and hold the stages of the encoder.
pub use circuits::boolean::commit::*;

use crate::boolean::field::*;

use crate::boolean::merkle::*;

use crate::boolean::simd::*;

use rayon::prelude::*;

use std::sync::LazyLock;

use crate::boolean::ntt::View;
use crate::boolean::ntt::{self};
use crate::boolean::transcript::Prover;
use crate::outer::hash::Salt;

/// The most layers of the encoder that one pass of the upper stage takes.
const UPPER_MAX: usize = 12;
/// The fewest words in a row of an upper-stage tile; a tile of fewer layers is up to eight times as wide.
const WIDTH: usize = 16;
/// Under `commit_strided`, a codeword of at most this many words keeps its final rows for openings.
const KEEP_MAX: usize = 1 << 22;
/// The log2 of the rows of a chunk: small enough to stay in cache, yet leaving chunks enough for each thread.
fn chunk_log(s: &OracleShape) -> usize {
    let fit = (65536 / s.ncols.max(1)).max(64).ilog2() as usize;
    let share = s.log_len().saturating_sub((4 * rayon::current_num_threads()).ilog2() as usize);
    fit.min(share).clamp(6, 11).min(s.log_msg)
}
/// The most words that a commitment's buffer may hold, so that its bytes fit an `isize`.
const MAX_WORDS: usize = isize::MAX as usize / 8;
/// Whether the sizes of a shape can be computed without wrapping and its buffer fits `MAX_WORDS`.
/// It requires `log_msg` from 6 to 32 and `log_inv_rate` at most `32 - log_msg`, compared one term at a time.
/// It also requires `ncols << log_len()` to fit a `usize`.
fn shape_fits(s: &OracleShape) -> bool {
    (6..=32).contains(&s.log_msg)
        && s.log_inv_rate <= 32 - s.log_msg
        && s.log_msg + s.log_inv_rate < usize::BITS as usize
        && s.ncols <= usize::MAX >> (s.log_msg + s.log_inv_rate)
        && layout_words(s).is_some_and(|w| w <= MAX_WORDS)
}
/// The most words that the stage and the tree of `s` take in the encoder on words, each level rounded up to
/// 8, or `None` if a sum wraps. Call it only when `ncols << log_len()` does not wrap.
fn layout_words(s: &OracleShape) -> Option<usize> {
    let t = s.tree();
    let mut words = (s.ncols << s.log_len()).checked_next_multiple_of(8)?;
    for h in 0..=t.log_leaves {
        let len = 1usize.checked_shl(u32::try_from(t.log_leaves - h).ok()?)?;
        words = words.checked_add(DIG.checked_mul(len)?.checked_next_multiple_of(8)?)?;
    }
    Some(words)
}
/// Panics unless `shape_fits(s)`.
fn check_shape(s: &OracleShape) {
    assert!(
        shape_fits(s),
        "commit: the shape must have log_msg at least 6, log_msg + log_inv_rate at most 32, ncols << log_len within a usize, and its stage and tree at most MAX_WORDS = {MAX_WORDS} words ({s:?})"
    );
}

// This thread's scratch memory: a buffer of words and the twiddle tables of the encoder.
thread_local! { static SCRATCH: core::cell::RefCell<(Buf<u64>, Vec<Vec<ntt::Pat>>)> = core::cell::RefCell::new((Buf::zeroed(0), Vec::new())); }
/// Runs `f` on this thread's scratch memory: at least `words` words and `tabs` twiddle tables.
/// `f` must not call into rayon, which could run another user of the scratch on this thread.
fn with_scratch<T>(words: usize, tabs: usize, f: impl FnOnce(*mut u64, &mut [Vec<ntt::Pat>]) -> T) -> T {
    SCRATCH.with(|s| {
        let s = &mut *s.borrow_mut();
        if s.0.len() < words {
            s.0 = Buf::zeroed(words.next_multiple_of(1 << 18));
        }
        if s.1.len() < tabs {
            s.1.resize(tabs, Vec::new());
        }
        f(s.0.as_mut_ptr(), &mut s.1[..tabs])
    })
}
/// The prover's oracle of one commitment: the encoded rows and their Merkle tree, from which it opens rows.
/// Its shape is private, since reads of the stage are sized by it.
pub struct ProverOracle {
    /// The Merkle root of the committed rows.
    pub root: Digest,
    shape: OracleShape,
    /// The level and the salt of the tree's hashes.
    tag: Tag,
    /// The log2 of the rows of a chunk of the encoder.
    chunk_log: usize,
    /// The log2 of the words between the starts of two columns in `inter`.
    log_stride: usize,
    /// The buffer that holds the stage or the message, and then the tree.
    inter: Buf<u64>,
    /// The levels of the Merkle tree within `inter`.
    levels: Vec<Level>,
    /// The tail `(b, t)` of the message, as `commit_tail` describes it, if the upper layers used it.
    tail: Option<(usize, usize)>,
    /// Whether the final rows were kept: in `fin` if it is not empty, else in place of the stage.
    kept: bool,
    /// The kept final rows, when the stage does not hold them.
    fin: Buf<u64>,
    /// Whether `commit_in_bands` made this oracle, so that an opening rebuilds each chunk that it reads.
    bands: bool,
    /// The plan of `commit_planes`, if it made this oracle; `inter` then holds the message as planes.
    planes: Option<Plan>,
}
/// Where the stage of a chunk of rows lies: in the full stage, or in chunks rebuilt for one opening.
struct Stage<'a> {
    /// The full stage, if the oracle holds it.
    full: Option<&'a [u64]>,
    /// The chunks rebuilt for this opening; for an oracle on planes, the groups of eight rows.
    chunks: Vec<usize>,
    /// The words of the rebuilt chunks; for an oracle on planes, the final rows of the groups.
    store: Buf<u64>,
}
/// For word `y` of a chunk of `2^a` words: the word that stands for it, if the upper layers skipped it.
#[inline(always)]
fn tail_rep(tail: Option<(usize, usize)>, a: usize, y: usize) -> Option<usize> {
    let (b, t) = tail?;
    if a >= b {
        (y & ((1 << b) - 1) >= t).then(|| y | ((1 << b) - 1))
    } else {
        (y >= t).then(|| (1 << a) - 1)
    }
}

/// A shape with the salt of its tree and an optional start of the tree's hash calls.
#[derive(Clone, Copy)]
pub struct Salted(pub OracleShape, pub Salt, pub Option<[u64; 8]>);
impl Salted {
    /// The tag of the tree's hashes, from the shape's level, the salt and the start.
    fn tag(&self) -> Tag {
        Tag { level: self.0.level, salt: self.1, start: self.2 }
    }
}
/// Commits the columns, each of `2^log_msg` words, under the salted shape.
/// Panics unless the shape fits and the columns match it.
pub fn commit(cols: &[&[u64]], salted: Salted) -> ProverOracle {
    commit_tail(cols, salted, None)
}
/// As `commit`, for columns with a tail `(b, t)`: a word whose position has low `b` bits `t` or more
/// equals the word with the same high bits and all low bits set.
/// The commitment is the same, and the encoder on words skips the repeated work.
pub(crate) fn commit_tail(cols: &[&[u64]], salted: Salted, tail: Option<(usize, usize)>) -> ProverOracle {
    let shape = salted.0;
    check_shape(&shape);
    let (c, l) = (shape.ncols, shape.log_msg);
    assert!(c > 0 && cols.len() == c && cols.iter().all(|x| x.len() == 1 << l));
    let ptrs: Vec<SyncPtr<u64>> = cols.iter().map(|x| SyncPtr(x.as_ptr() as *mut u64)).collect();
    // SAFETY: each pointer is a column of exactly `2^log_msg` words read with stride 1.
    // `check_shape` holds, the filter below passes a tail only as `commit_strided` needs,
    // and the plan comes from `Plan::of` on this shape.
    unsafe {
        if let Some(plan) = Plan::of(&shape) {
            return commit_planes(&ptrs, 1, salted, plan);
        }
        commit_strided(
            &ptrs,
            1,
            salted,
            tail.filter(|t| t.0 >= 3 && t.0 <= l && t.1 % 64 == 0 && t.1 < 1 << t.0),
        )
    }
}
/// Encodes and commits columns whose `k`-th group of eight words starts `8 vs k` words after their pointer.
///
/// # Safety
///
/// `cols` has `shape.ncols` pointers. For each pointer and each `k` below `2^log_msg / 8`, the eight words
/// from `8 vs k` words after it are readable and not written while this runs. `shape_fits(&shape)` holds.
/// A tail with `t.0 >= 3` has `t.0` at most `log_msg` and `t.1` a multiple of 64 below `2^t.0`.
unsafe fn commit_strided(
    cols: &[SyncPtr<u64>],
    vs: usize,
    salted: Salted,
    tail: Option<(usize, usize)>,
) -> ProverOracle {
    let (shape, tag) = (salted.0, salted.tag());
    let (c, l, ll) = (shape.ncols, shape.log_msg, shape.log_len());
    let a = chunk_log(&shape);
    // The upper layers use the tail only when they form one group, whose columns are the words of a chunk.
    // The stages take one representative for each vector of eight words, so a tail needs three low bits.
    let tail = tail.filter(|t| t.0 >= 3 && a < l && (l - a).div_ceil(UPPER_MAX) == 1);
    let log_stride = if a == l { l } else { ll };
    let (levels, total) = layout(shape.tree(), BASE_HEIGHT, c << log_stride);
    let mut inter = Buf::pooled(total);
    if a == l {
        inter[..c << l]
            .par_chunks_mut(1 << l)
            .zip(cols)
            // SAFETY: `to_tower` reads the eight words `8 vs k` after each column's pointer for
            // `k < 2^(l - 3)`, which the contract makes readable, and writes the `2^l` words of `d` in a
            // pooled buffer, with `l >= 6`.
            .for_each(|(d, s)| unsafe { to_tower(s.get(), vs, 6, d.as_mut_ptr(), 8, 1 << (l - 3)) });
    } else {
        let all = Band::whole(&shape, &inter);
        // SAFETY: the columns and the shape meet the contract, `6 <= a < l`, and `inter` holds the stage of
        // `c << ll` words, since `layout` starts with them.
        unsafe { upper_layers(cols, vs, all, shape, a, tail) };
    }
    let kept = c << ll <= KEEP_MAX;
    let fin = if kept && log_stride != ll { Buf::pooled(c << ll) } else { Buf::zeroed(0) };
    // Take the pointer from `Buf::ptr`: one made through a mutable slice would lose its access
    // when `final_stage` borrows `inter` again.
    let keep = kept.then(|| SyncPtr(if log_stride != ll { fin.ptr() } else { inter.ptr() }));
    let stage = Band { log_stride, ..Band::whole(&shape, &inter) };
    // SAFETY: `inter` and `levels` come from `layout` over `c << log_stride` words and hold the stage just
    // computed; `keep` points at `fin` of `c << ll` words, or at the stage in `inter` when `log_stride = ll`.
    let done = unsafe { final_stage(&mut inter, &levels, salted, a, stage, tail, keep) };
    build_up(&mut inter, &levels, done, tag);
    ProverOracle {
        root: levels.last().unwrap().get(&inter, 0),
        shape,
        tag,
        chunk_log: a,
        log_stride,
        inter,
        levels,
        tail,
        kept,
        fin,
        bands: false,
        planes: None,
    }
}
/// A run of cosets of the codeword and the memory of its stage.
/// Column `c` of the stage starts at word `c << log_stride`.
#[derive(Clone, Copy)]
struct Band {
    /// The first coset of the band.
    first: usize,
    /// The log2 of the cosets in the band.
    log_cosets: usize,
    /// The memory that holds the band's stage.
    mem: SyncPtr<u64>,
    /// The log2 of the words between the starts of two columns of the stage.
    log_stride: usize,
    /// Whether the columns to encode are in the tower basis already.
    tower: bool,
}
impl Band {
    /// All cosets, with the stage at the start of `mem`.
    fn whole(shape: &OracleShape, mem: &Buf<u64>) -> Self {
        Self {
            first: 0,
            log_cosets: shape.log_inv_rate,
            mem: SyncPtr(mem.ptr()),
            log_stride: shape.log_len(),
            tower: false,
        }
    }
}
/// The most words of a band's stage, unless one coset needs more.
const BAND_WORDS: usize = 1 << 24;
/// As `commit_strided` with no tail, but it encodes and hashes one band of cosets at a time in one buffer.
/// The commitment is the same. It runs `commit_strided` if the codeword has at most `band_words` words,
/// needs no upper layer, or needs more than one pass of them.
///
/// # Safety
///
/// The caller meets the contract of `commit_strided`.
unsafe fn commit_in_bands(
    cols: &[SyncPtr<u64>],
    vs: usize,
    salted: Salted,
    band_words: usize,
) -> ProverOracle {
    let shape = salted.0;
    let (c, l, ll) = (shape.ncols, shape.log_msg, shape.log_len());
    let a = chunk_log(&shape);
    if a == l || l - a > UPPER_MAX || c << ll <= band_words {
        // SAFETY: this function's contract is that of `commit_strided`.
        return unsafe { commit_strided(cols, vs, salted, None) };
    }
    let (levels, total) = layout(shape.tree(), BASE_HEIGHT, c << l);
    let mut inter = Buf::<u64>::pooled(total);
    inter[..c << l]
        .par_chunks_mut(1 << l)
        .zip(cols)
        // SAFETY: as the same call in `commit_strided`, under the same contract.
        .for_each(|(d, s)| unsafe { to_tower(s.get(), vs, 6, d.as_mut_ptr(), 8, 1 << (l - 3)) });
    // SAFETY: `k < c`, so column `k`'s `2^l` words lie in the first `c << l` words of `inter`.
    let message: Vec<SyncPtr<u64>> = (0..c).map(|k| SyncPtr(unsafe { inter.ptr().add(k << l) })).collect();
    let log_cosets = (band_words / (c << l)).max(1).ilog2() as usize;
    let stage = Buf::<u64>::pooled(c << (l + log_cosets));
    let mut done = 0;
    for first in (0..1usize << shape.log_inv_rate).step_by(1 << log_cosets) {
        let band =
            Band { first, log_cosets, mem: SyncPtr(stage.ptr()), log_stride: l + log_cosets, tower: true };
        // SAFETY: `log_cosets` is at most `log_inv_rate`, since `c << ll` exceeds `band_words` or
        // `log_cosets` is 0. Both counts are powers of two, so each band lies in the codeword. `stage` holds
        // its `c << log_stride` words. `final_stage` writes only the tree of `inter`, after the message that
        // `upper_layers` reads. `6 <= a < l`, and `l - a` is at most `UPPER_MAX`.
        unsafe {
            upper_layers(&message, 1, band, shape, a, None);
            done = final_stage(&mut inter, &levels, salted, a, band, None, None)
        }
    }
    build_up(&mut inter, &levels, done, salted.tag());
    ProverOracle {
        root: levels.last().unwrap().get(&inter, 0),
        shape,
        tag: salted.tag(),
        chunk_log: a,
        log_stride: l,
        inter,
        levels,
        tail: None,
        kept: false,
        fin: Buf::zeroed(0),
        bands: true,
        planes: None,
    }
}
/// As `commit`, but it holds only the message, the tree and one band of cosets where it can.
/// Panics unless the shape fits and the columns match it.
pub fn commit_banded(cols: &[&[u64]], salted: Salted) -> ProverOracle {
    let shape = salted.0;
    check_shape(&shape);
    let (c, l) = (shape.ncols, shape.log_msg);
    assert!(c > 0 && cols.len() == c && cols.iter().all(|x| x.len() == 1 << l));
    let ptrs: Vec<SyncPtr<u64>> = cols.iter().map(|x| SyncPtr(x.as_ptr() as *mut u64)).collect();
    // SAFETY: each pointer is a column of exactly `2^log_msg` words read with stride 1, and `check_shape`
    // holds.
    unsafe { commit_in_bands(&ptrs, 1, salted, BAND_WORDS) }
}

/// Builds the GFNI matrices of an F2-linear map on words.
/// Entry `8 q + s` maps input byte `s` to output byte `q`.
fn map_matrices(f: impl Fn(u64) -> u64) -> [u64; 64] {
    crate::boolean::arr::from_fn(|i| {
        let (q, s) = (i >> 3, i & 7);
        gfni_matrix(crate::boolean::arr::from_fn(|b| (f(1 << (8 * s + b)) >> (8 * q)) as u8))
    })
}
/// The matrices of `phi`, as `map_matrices` lays them out.
pub static PHI_M: LazyLock<[u64; 64]> = LazyLock::new(|| map_matrices(|w| phi(w).0));
/// The matrices of `phi_inv`, as `map_matrices` lays them out.
pub static PHI_INV_M: LazyLock<[u64; 64]> = LazyLock::new(|| map_matrices(|w| phi_inv(K(w))));
/// Applies the linear map whose matrices are `m` to the 64 words in `w`.
#[inline(always)]
pub fn map64(m: &[u64; 64], w: [V; 8]) -> [V; 8] {
    planes_to_words(crate::boolean::ntt_planes::map_planes(m, words_to_planes(w)))
}
/// Whether `n` values split into `2^f` codewords of equal power-of-two length: `n = 2^k` with `k >= f`.
fn e_length_fits(n: usize, f: usize) -> bool {
    n.is_power_of_two() && n.ilog2() as usize >= f
}
/// Commits the `2^f` codewords held in `v`, each with a tail as `commit_tail` describes.
/// Panics unless `v.len()` is a power of two and `8 v.len() = 2^k` with `k >= f`.
#[cfg(feature = "wide")]
pub(crate) fn commit_e8_tail(
    v: &[E8],
    f: usize,
    log_inv_rate: usize,
    tag: impl Into<Tag>,
    tail: Option<(usize, usize)>,
) -> ProverOracle {
    commit_e8_as(v, f, usize::MAX, log_inv_rate, tag.into(), tail, false)
}
/// As `commit_e8_tail` with no tail, in the memory that `commit_banded` takes.
/// Only the first `listed` of the `2^f` codewords are committed, or all of them if there are fewer.
pub(crate) fn commit_e8_banded(
    v: &[E8],
    f: usize,
    listed: usize,
    log_inv_rate: usize,
    tag: impl Into<Tag>,
) -> ProverOracle {
    commit_e8_as(v, f, listed, log_inv_rate, tag.into(), None, true)
}
/// Commits the first `listed` codewords of `v`, each as `LIMBS` columns, in bands or with a tail as asked.
#[allow(clippy::too_many_arguments)]
fn commit_e8_as(
    v: &[E8],
    f: usize,
    listed: usize,
    log_inv_rate: usize,
    tag: Tag,
    tail: Option<(usize, usize)>,
    bands: bool,
) -> ProverOracle {
    assert!(
        v.len().is_power_of_two() && e_length_fits(8 * v.len(), f),
        "commit_e8: the length {} must be a power of two 2^k with k + 3 >= f = {f}",
        v.len()
    );
    let l = (8 * v.len()).ilog2() as usize - f;
    let listed = listed.min(1 << f);
    assert!(listed >= 1, "commit_e8: at least one codeword must be listed");
    let shape = OracleShape { ncols: LIMBS * listed, log_msg: l, log_inv_rate, level: tag.level };
    check_shape(&shape);
    // Each column's pointer comes from the pointer of the whole slice,
    // since the encoder reads the column across later elements of `v`.
    let base = v.as_ptr();
    let ptrs: Vec<SyncPtr<u64>> = (0..shape.ncols)
        .map(|c| {
            // SAFETY: `c / LIMBS < 2^f`, so element `(c / LIMBS) << (l - 3)` lies in `v` of length
            // `2^(f + l - 3)`; `c % LIMBS` is a limb of it, and `addr_of!` makes no reference.
            let p = unsafe { core::ptr::addr_of!((*base.add((c / LIMBS) << (l - 3))).0[c % LIMBS]) };
            SyncPtr(p as *mut u64)
        })
        .collect();
    // SAFETY: for each `k < 2^(l - 3)`, column `c` reads the eight words of limb `c % LIMBS` of element
    // `((c / LIMBS) << (l - 3)) + k` of `v`, which exists. `check_shape` holds, the filter below passes a
    // tail only as `commit_strided` needs, which `commit_in_bands` needs too, and the plan comes from
    // `Plan::of`.
    unsafe {
        if bands {
            return commit_in_bands(&ptrs, LIMBS, Salted(shape, tag.salt, tag.start), BAND_WORDS);
        }
        if let Some(plan) = Plan::of(&shape) {
            return commit_planes(&ptrs, LIMBS, Salted(shape, tag.salt, tag.start), plan);
        }
        commit_strided(
            &ptrs,
            LIMBS,
            Salted(shape, tag.salt, tag.start),
            tail.filter(|t| t.0 >= 3 && t.0 <= l && t.1 % 64 == 0 && t.1 < 1 << t.0),
        )
    }
}

mod open;
mod planes;
mod stages;

use planes::*;
use stages::*;

#[cfg(test)]
mod tests {
    use super::*;

    /// Bands of one coset give the tree of the whole codeword, and rows that are built again from the message.
    #[test]
    fn small_bands_give_the_same_tree_and_rows() {
        let shape = OracleShape { ncols: 5, log_msg: 12, log_inv_rate: 2, level: 1 };
        let message = crate::boolean::tests::words(6, 5 << 12);
        let cols: Vec<&[u64]> = message.chunks(1 << 12).collect();
        let ptrs: Vec<_> = cols.iter().map(|x| SyncPtr(x.as_ptr() as *mut u64)).collect();
        let salted = Salted(shape, [0; 7], None);
        // SAFETY: each pointer leads to a column of 2^12 words that outlives the call, and the shape fits.
        let banded = unsafe { commit_in_bands(&ptrs, 1, salted, 5 << 12) };
        assert!(banded.bands);
        let opened = [banded, commit(&cols, salted)].map(|oracle| {
            let mut tr = Prover::salted(1, &[0; 7]);
            oracle.open_dedup(&[9000, 3, 4, 16383], &mut tr);
            (oracle.cap(3), tr.proof)
        });
        assert_eq!(opened[0], opened[1]);
    }
}
