//! The aarch64 routines of FrodoKEM, and their only entries.
//!
//! `frodo/asm/gen_frodo_aarch64.py` writes the assembly. Each function panics unless the lengths
//! and counts are those that `crate::frodo::kernel` requires, which imply the bounds on them in its
//! routine's theorems; the sampler's upper bound is not checked. Rust's references keep what a
//! routine writes apart.
//!
//! `lean/Challenge.lean` states four theorems on the bytes of each routine. `_CONTRACT` says that
//! they meet the contract in `crate::frodo::kernel`.
//! `tests::linked_bytes_are_the_proved_ones` compares the linked bytes with `lean/kernels.toml`.
//!
//! [`Layout::Dot`] needs SDOT, and its functions panic unless the build enables `dotprod`.
//! [`squeeze_rows`] with two or three states checks the processor for the SHA-3 instructions. Arm's
//! list of instructions with data-independent timing under `PSTATE.DIT` has SDOT only in releases
//! after 2024-03, so `detect` chooses it only on Neoverse N1, which has no DIT.
//!
//! Each function clears what its routine leaves in the frame and, after Keccak, in general
//! registers. Vector registers are left to the caller's `secret::Operation`, and the table to its
//! owner.

#![allow(unsafe_code, reason = "the raw routines")]

use super::Layout;
use super::Squeeze;
use crate::keccak::ROUND_CONSTANTS;
use crate::kernels::scrub;

/// Bytes of stack that the routines of [`sa_tile`] and [`as_tile`] take.
const TILE_FRAME: usize = 464;
/// Bytes of stack that the routine of [`table_rows_as`] takes with [`Layout::Dot`].
const ROWS_AS_DOT_FRAME: usize = 64;
/// Bytes of stack that the routine of [`squeeze_rows`] takes with two states.
const SQUEEZE2_FRAME: usize = 224;
/// Bytes of stack that the routine of [`squeeze_rows`] takes with three states.
const SQUEEZE3_FRAME: usize = 224;
/// Bytes of stack that the routine of [`squeeze_rows`] takes with four states.
const SQUEEZE4_FRAME: usize = 624;

/// Words of a Keccak state.
const LANES: usize = 25;
/// Bytes of a block of SHAKE128.
const RATE: usize = 168;
/// The greatest distance between two stored rows.
const MAX_STRIDE: usize = 4096;

mod raw {
    #[cfg(target_arch = "aarch64")]
    mod carried {
        crate::kernels::carry!("fastfrodo_frodo_as_dot", "../../frodo/asm/aarch64/as_dot.s");
        crate::kernels::carry!("fastfrodo_frodo_as_mla", "../../frodo/asm/aarch64/as_mla.s");
        crate::kernels::carry!("fastfrodo_frodo_prep_dot", "../../frodo/asm/aarch64/prep_dot.s");
        crate::kernels::carry!("fastfrodo_frodo_prep_mla", "../../frodo/asm/aarch64/prep_mla.s");
        crate::kernels::carry!("fastfrodo_frodo_rows_as_dot", "../../frodo/asm/aarch64/rows_as_dot.s");
        crate::kernels::carry!("fastfrodo_frodo_rows_as_mla", "../../frodo/asm/aarch64/rows_as_mla.s");
        crate::kernels::carry!("fastfrodo_frodo_rows_sa_dot", "../../frodo/asm/aarch64/rows_sa_dot.s");
        crate::kernels::carry!("fastfrodo_frodo_rows_sa_mla", "../../frodo/asm/aarch64/rows_sa_mla.s");
        crate::kernels::carry!("fastfrodo_frodo_sa_dot", "../../frodo/asm/aarch64/sa_dot.s");
        crate::kernels::carry!("fastfrodo_frodo_sa_mla", "../../frodo/asm/aarch64/sa_mla.s");
        crate::kernels::carry!("fastfrodo_frodo_sample", "../../frodo/asm/aarch64/sample.s");
        crate::kernels::carry!("fastfrodo_frodo_squeeze2", "../../frodo/asm/aarch64/squeeze2.s");
        crate::kernels::carry!("fastfrodo_frodo_squeeze3", "../../frodo/asm/aarch64/squeeze3.s");
        crate::kernels::carry!("fastfrodo_frodo_squeeze4", "../../frodo/asm/aarch64/squeeze4.s");
    }

    /// A Rust item in front of each assembled symbol, which on x86-64 refuses the call.
    /// Besides what each states, a caller keeps `n` and the counts in the ranges of the safe
    /// functions, and each written array apart from the others. `tab` has `32 n + 256` bytes, `rk`
    /// 176 and `rc` 24 words. The routines named `_dot` need a processor with SDOT.
    macro_rules! routines {
        ($($(#[$attr:meta])* $name:ident = $symbol:ident($($arg:ident: $ty:ty),* $(,)?);)*) => {
            #[cfg(target_arch = "aarch64")]
            unsafe extern "C" {
                $(
                    #[cfg_attr(not(kani), link_name = concat!(stringify!($symbol), "_entry"))]
                    pub(super) fn $symbol($($arg: $ty),*);
                )*
            }
            $(
                $(#[$attr])*
                #[inline(always)]
                #[allow(clippy::too_many_arguments, reason = "the routine's own arguments")]
                pub(super) unsafe fn $name($($arg: $ty),*) {
                    // SAFETY: forwarded whole to the caller.
                    #[cfg(target_arch = "aarch64")]
                    unsafe {
                        $symbol($($arg),*)
                    }
                    #[cfg(not(target_arch = "aarch64"))]
                    {
                        let _ = ($($arg),*);
                        crate::error::refuse("kernels::frodo", "the routine is for aarch64")
                    }
                }
            )*
        };
    }

    routines! {
        /// # Safety
        ///
        /// `x` is valid for reads and writes of `len` bytes, and `cdf` for reads of 24.
        #[cfg(target_arch = "aarch64")]
        sample = fastfrodo_frodo_sample(x: *mut u8, len: u64, cdf: *const u8);
        /// # Safety
        ///
        /// `tab` is valid for reads and writes, `s` for reads of `16 n` bytes, and `rk` for reads.
        prep_mla =
            fastfrodo_frodo_prep_mla(tab: *mut u8, s: *const u8, rk: *const u8, n: u64, step: u64);
        /// # Safety
        ///
        /// As for [`prep_mla`].
        prep_dot =
            fastfrodo_frodo_prep_dot(tab: *mut u8, s: *const u8, rk: *const u8, n: u64, step: u64);
        /// # Safety
        ///
        /// `out`, `tab` and `states` are valid for reads and writes, of 128 bytes at `out` and
        /// `25 count` words at `states`, and `rk` and `rc` for reads.
        sa_mla = fastfrodo_frodo_sa_mla(
            out: *mut u8, tab: *mut u8, rk: *const u8, n: u64, first: u64,
            states: *mut u64, count: u64, rc: *const u64,
        );
        /// # Safety
        ///
        /// As for [`sa_mla`].
        sa_dot = fastfrodo_frodo_sa_dot(
            out: *mut u8, tab: *mut u8, rk: *const u8, n: u64, first: u64,
            states: *mut u64, count: u64, rc: *const u64,
        );
        /// # Safety
        ///
        /// As for [`sa_mla`], except that `tab` is only read.
        as_mla = fastfrodo_frodo_as_mla(
            out: *mut u8, tab: *const u8, rk: *const u8, n: u64, first: u64,
            states: *mut u64, count: u64, rc: *const u64,
        );
        /// # Safety
        ///
        /// As for [`as_mla`], with 64 bytes at `out`.
        as_dot = fastfrodo_frodo_as_dot(
            out: *mut u8, tab: *const u8, rk: *const u8, n: u64, first: u64,
            states: *mut u64, count: u64, rc: *const u64,
        );
        /// # Safety
        ///
        /// `out` is valid for reads and writes of 64 bytes, `rows` for reads of `4 stride`, and
        /// `tab` for reads.
        rows_as_mla = fastfrodo_frodo_rows_as_mla(
            out: *mut u8, rows: *const u8, stride: u64, tab: *const u8, n: u64,
        );
        /// # Safety
        ///
        /// As for [`rows_as_mla`].
        rows_as_dot = fastfrodo_frodo_rows_as_dot(
            out: *mut u8, rows: *const u8, stride: u64, tab: *const u8, n: u64,
        );
        /// # Safety
        ///
        /// `out` is valid for reads and writes of `16 n` bytes, `rows` for reads of `count stride`,
        /// and `part` is `32 first` bytes into a table that is valid for reads, where `first` is a
        /// multiple of 4 and `first + count <= n`.
        rows_sa_mla = fastfrodo_frodo_rows_sa_mla(
            out: *mut u8, rows: *const u8, stride: u64, part: *const u8, n: u64, count: u64,
        );
        /// # Safety
        ///
        /// As for [`rows_sa_mla`].
        rows_sa_dot = fastfrodo_frodo_rows_sa_dot(
            out: *mut u8, rows: *const u8, stride: u64, part: *const u8, n: u64, count: u64,
        );
        /// # Safety
        ///
        /// `out` is valid for reads and writes of `2 stride` bytes, `states` for reads of 50 words
        /// and `rc` for reads, and the processor has the SHA-3 instructions.
        squeeze2 = fastfrodo_frodo_squeeze2(
            out: *mut u8, stride: u64, states: *const u64, blocks: u64, rc: *const u64,
        );
        /// # Safety
        ///
        /// `out` is valid for reads and writes of `3 stride` bytes, `states` for reads of 75 words
        /// and `rc` for reads, and the processor has the SHA-3 instructions.
        squeeze3 = fastfrodo_frodo_squeeze3(
            out: *mut u8, stride: u64, states: *const u64, blocks: u64, rc: *const u64,
        );
        /// # Safety
        ///
        /// `out` is valid for reads and writes of `4 stride` bytes, `states` for reads of 100 words
        /// and `rc` for reads.
        squeeze4 = fastfrodo_frodo_squeeze4(
            out: *mut u8, stride: u64, states: *const u64, blocks: u64, rc: *const u64,
        );
    }
}

/// Whether this is an aarch64 processor with the SHA-3 instructions.
#[inline]
fn has_sha3() -> bool {
    #[cfg(target_arch = "aarch64")]
    return crate::cpu::aarch64::Sha3::get().is_some();
    #[cfg(not(target_arch = "aarch64"))]
    false
}

/// Whether this build is for aarch64 processors with SDOT.
#[inline(always)]
fn has_dot() -> bool {
    cfg!(all(target_arch = "aarch64", target_feature = "dotprod"))
}

/// The variants to use on this processor. The first use checks the crate's floor.
#[cfg(target_arch = "aarch64")]
#[must_use]
pub(super) fn detect() -> super::Form {
    choose(crate::cpu::aarch64::features(), has_dot())
}

/// The variants for a processor with the features `cpu`, and with SDOT if `dot`.
#[cfg(target_arch = "aarch64")]
fn choose(cpu: crate::cpu::aarch64::Features, dot: bool) -> super::Form {
    let layout = if cpu.is_neoverse_n1() && dot && !cpu.dit() { Layout::Dot } else { Layout::Mla };
    // One port of Neoverse V1 and V2 runs the SHA-3 instructions, so a scalar state fits. V3 was not timed.
    let squeeze = match (cpu.sha3(), cpu.is_neoverse_v()) {
        (true, false) => Squeeze::Two,
        (true, true) => Squeeze::Three,
        (false, _) => Squeeze::Four,
    };
    super::Form::arm(layout, squeeze)
}

/// Selections that cover every routine that this processor runs.
#[cfg(all(test, target_arch = "aarch64"))]
pub(super) fn all() -> std::vec::Vec<super::Form> {
    let sha3 = has_sha3().then_some([(Layout::Mla, Squeeze::Two), (Layout::Mla, Squeeze::Three)]);
    let layout = if has_dot() { Layout::Dot } else { Layout::Mla };
    [(Layout::Mla, Squeeze::Four), (layout, Squeeze::Four)]
        .into_iter()
        .chain(sha3.into_iter().flatten())
        .map(|(layout, squeeze)| super::Form::arm(layout, squeeze))
        .collect()
}

/// Panics unless `holds`, through `error::refuse`, the only panic that the Kani harnesses accept.
#[inline(always)]
fn require(holds: bool) {
    if !holds {
        crate::error::refuse("kernels::frodo", "a length or a count is out of range");
    }
}

/// Panics unless the build has the instructions of `layout`, `n` is a dimension of FrodoKEM and
/// `table` has the length of its table.
#[inline(always)]
fn require_table(layout: Layout, table: &[u8], n: usize) {
    if layout == Layout::Dot && !has_dot() {
        crate::error::refuse("kernels::frodo", "the build does not enable dotprod");
    }
    require(matches!(n, 640 | 976 | 1344) && table.len() == 32 * n + 256);
}

/// Panics unless `rows` is `count` rows of `n` words at the distance `stride`. `n` is a dimension
/// and `count` is at most 24.
#[inline(always)]
fn require_rows(rows: &[u8], stride: usize, n: usize, count: usize) {
    require((2 * n..=MAX_STRIDE).contains(&stride) && rows.len() == count * stride);
}

/// The number of states in `states`, which has to be at most `most`.
#[inline(always)]
fn state_count(states: &[u64], most: usize) -> u64 {
    require(states.len().is_multiple_of(LANES) && states.len() <= most * LANES);
    (states.len() / LANES) as u64
}

/// Clears what a routine that permutes Keccak states leaves outside the vector registers.
#[inline(always)]
fn clear_after_keccak<const FRAME: usize>() {
    scrub::below_stack_pointer::<FRAME>();
    scrub::scratch_registers();
}

/// The routine of `kernel::sample`.
#[cfg(target_arch = "aarch64")]
#[inline]
pub(crate) fn sample(x: &mut [u8], cdf: &[u8; 24]) {
    #[cfg(all(test, target_arch = "aarch64"))]
    watch::product();
    require(!x.is_empty() && x.len().is_multiple_of(128));
    // SAFETY: the arrays have the extents, and the length is a multiple of 128 above zero.
    unsafe { raw::sample(x.as_mut_ptr(), x.len() as u64, cdf.as_ptr()) }
}

/// The routines of `kernel::prepare`.
#[inline]
pub(crate) fn prepare(
    layout: Layout,
    table: &mut [u8],
    s: &[u8],
    rk: &[u8; 176],
    n: usize,
    by_column: bool,
) {
    #[cfg(all(test, target_arch = "aarch64"))]
    watch::product();
    require_table(layout, table, n);
    require(s.len() == 16 * n);
    // The row index is the first 16 bits of an AES input and the column index the next 16.
    let step = if by_column { 1 << 16 } else { 1 };
    let (table, s, rk, n) = (table.as_mut_ptr(), s.as_ptr(), rk.as_ptr(), n as u64);
    // SAFETY: the arrays have the extents, `n` is a dimension, and the build has the layout.
    unsafe {
        match layout {
            Layout::Mla => raw::prep_mla(table, s, rk, n, step),
            Layout::Dot => raw::prep_dot(table, s, rk, n, step),
        }
    }
}

/// The routines of `kernel::sa_tile`.
#[inline]
pub(crate) fn sa_tile(
    layout: Layout,
    out: &mut [u8],
    table: &mut [u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    states: &mut [u64],
) {
    #[cfg(all(test, target_arch = "aarch64"))]
    watch::product();
    require_table(layout, table, n);
    require(out.len() == 128 && first.is_multiple_of(8) && first < n);
    #[cfg(fastfrodo_bench)]
    let states = super::bench::left_for_tile(states);
    let count = state_count(states, 2);
    let (out, table, rk) = (out.as_mut_ptr(), table.as_mut_ptr(), rk.as_ptr());
    let (n, first, states) = (n as u64, first as u64, states.as_mut_ptr());
    let rc = ROUND_CONSTANTS.0.as_ptr();
    // SAFETY: the arrays have the extents, `n` and the counts are in range, and the build has the
    // layout.
    unsafe {
        match layout {
            Layout::Mla => raw::sa_mla(out, table, rk, n, first, states, count, rc),
            Layout::Dot => raw::sa_dot(out, table, rk, n, first, states, count, rc),
        }
    }
    clear_after_keccak::<{ scrub::frame_depth(TILE_FRAME) }>();
}

/// The routines of `kernel::as_tile`.
#[inline]
pub(crate) fn as_tile(
    layout: Layout,
    out: &mut [u8],
    table: &[u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    states: &mut [u64],
) {
    #[cfg(all(test, target_arch = "aarch64"))]
    watch::product();
    let rows = match layout {
        Layout::Mla => 8,
        Layout::Dot => 4,
    };
    require_table(layout, table, n);
    require(out.len() == 16 * rows && first <= n - rows);
    #[cfg(fastfrodo_bench)]
    let states = super::bench::left_for_tile(states);
    let count = state_count(states, rows / 4);
    let (out, table, rk) = (out.as_mut_ptr(), table.as_ptr(), rk.as_ptr());
    let (n, first, states) = (n as u64, first as u64, states.as_mut_ptr());
    let rc = ROUND_CONSTANTS.0.as_ptr();
    // SAFETY: the arrays have the extents, `n` and the counts are in range, and the build has the
    // layout.
    unsafe {
        match layout {
            Layout::Mla => raw::as_mla(out, table, rk, n, first, states, count, rc),
            Layout::Dot => raw::as_dot(out, table, rk, n, first, states, count, rc),
        }
    }
    clear_after_keccak::<{ scrub::frame_depth(TILE_FRAME) }>();
}

/// The routines of `kernel::table_rows_as`.
#[inline]
pub(crate) fn table_rows_as(
    layout: Layout,
    out: &mut [u8],
    rows: &[u8],
    stride: usize,
    table: &[u8],
    n: usize,
) {
    #[cfg(all(test, target_arch = "aarch64"))]
    watch::product();
    require_table(layout, table, n);
    require_rows(rows, stride, n, 4);
    require(out.len() == 64);
    let (out, rows, table) = (out.as_mut_ptr(), rows.as_ptr(), table.as_ptr());
    let (stride, n) = (stride as u64, n as u64);
    match layout {
        // SAFETY: the arrays have the extents, and `n` and the distance are in range.
        Layout::Mla => unsafe { raw::rows_as_mla(out, rows, stride, table, n) },
        Layout::Dot => {
            // SAFETY: as above, and the build has the layout.
            unsafe { raw::rows_as_dot(out, rows, stride, table, n) };
            scrub::below_stack_pointer::<{ scrub::frame_depth(ROWS_AS_DOT_FRAME) }>();
        }
    }
}

/// The routines of `kernel::table_rows_sa`.
#[inline]
#[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
pub(crate) fn table_rows_sa(
    layout: Layout,
    out: &mut [u8],
    rows: &[u8],
    stride: usize,
    table: &[u8],
    first: usize,
    n: usize,
    count: usize,
) {
    #[cfg(all(test, target_arch = "aarch64"))]
    watch::product();
    require_table(layout, table, n);
    require((4..=24).contains(&count) && count.is_multiple_of(4));
    require(first.is_multiple_of(4) && first <= n - count);
    require_rows(rows, stride, n, count);
    require(out.len() == 16 * n);
    // In both layouts, four columns of `S` take 128 bytes of the table. The pointer comes from the
    // whole table, because that is the region that the theorems give.
    let part = table.as_ptr().wrapping_add(32 * first);
    let (out, rows) = (out.as_mut_ptr(), rows.as_ptr());
    let (stride, n, count) = (stride as u64, n as u64, count as u64);
    // SAFETY: the arrays have the extents, `part` is inside the table, `n`, the distance and the
    // counts are in range, and the build has the layout.
    unsafe {
        match layout {
            Layout::Mla => raw::rows_sa_mla(out, rows, stride, part, n, count),
            Layout::Dot => raw::rows_sa_dot(out, rows, stride, part, n, count),
        }
    }
}

/// The routines of `kernel::squeeze_rows`.
#[inline]
pub(crate) fn squeeze_rows(
    form: Squeeze,
    out: &mut [u8],
    stride: usize,
    states: &[u64],
    blocks: usize,
) {
    let lanes = match form {
        Squeeze::Two => 2,
        Squeeze::Three => 3,
        Squeeze::Four => 4,
    };
    require((1..=16).contains(&blocks) && (RATE * blocks..=MAX_STRIDE).contains(&stride));
    require(states.len() == LANES * lanes && out.len() == lanes * stride);
    let (out, states, rc) = (out.as_mut_ptr(), states.as_ptr(), ROUND_CONSTANTS.0.as_ptr());
    let (stride, blocks) = (stride as u64, blocks as u64);
    if form != Squeeze::Four && !has_sha3() {
        crate::error::refuse("kernels::frodo", "the processor has no SHA-3 instructions");
    }
    match form {
        Squeeze::Two => {
            // SAFETY: the arrays have the extents, the counts are in range, and the processor has
            // the instructions.
            unsafe { raw::squeeze2(out, stride, states, blocks, rc) };
            clear_after_keccak::<{ scrub::frame_depth(SQUEEZE2_FRAME) }>();
        }
        Squeeze::Three => {
            // SAFETY: as above.
            unsafe { raw::squeeze3(out, stride, states, blocks, rc) };
            clear_after_keccak::<{ scrub::frame_depth(SQUEEZE3_FRAME) }>();
        }
        Squeeze::Four => {
            // SAFETY: the arrays have the extents, and the counts are in range.
            unsafe { raw::squeeze4(out, stride, states, blocks, rc) };
            clear_after_keccak::<{ scrub::frame_depth(SQUEEZE4_FRAME) }>();
        }
    }
}

#[cfg(all(kani, target_arch = "aarch64"))]
mod kani_proofs;
#[cfg(all(test, target_arch = "aarch64"))]
mod tests;

/// What a test reads of the mode that the routines on secrets ran in.
#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) mod watch {
    use core::cell::Cell;

    std::thread_local! {
        static CALLS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    }

    /// `PSTATE.DIT`, where the processor has it.
    pub(crate) fn mode() -> Option<bool> {
        crate::cpu::aarch64::features().dit().then(|| {
            let value: u64;
            // SAFETY: reads `DIT`, which the processor has, by its number.
            unsafe { core::arch::asm!("mrs {}, s3_3_c4_c2_5", out(reg) value, options(nostack)) };
            value >> 24 & 1 == 1
        })
    }

    pub(crate) fn product() {
        let (all, unsteady) = CALLS.get();
        CALLS.set((all + 1, unsteady + usize::from(mode() == Some(false))));
    }

    /// The calls that this thread has made since the last time it asked, and how many of them
    /// with `DIT` clear.
    pub(crate) fn take() -> (usize, usize) {
        CALLS.take()
    }
}
