//! Models of the routines, which check the extents and the ranges that the theorems assume, and
//! the harnesses that run each function of `frodo::kernel` against them on any counts and features
//! of the processor, and lengths up to `2^20`.
//!
//! A harness checks that the function makes the call of the claim on its variant (`kani_calls.rs`)
//! and clears the claim's frame if its arguments meet the requirements of `crate::frodo::kernel` on
//! lengths and counts and the variant's instructions are there, and that it calls `error::refuse`
//! otherwise. Any other panic fails the harness. The models do not check that the arrays are apart,
//! which the references and the statics give. A model has the symbol of its routine, and Kani fails
//! a call of a symbol whose model the harness does not name.

use super::*;
use crate::cpu::aarch64::{Features, bit};
use crate::frodo::trusted as kernel;
use crate::keccak::kani_proofs::RC;
use crate::kernels::frodo::{Form, Runs};
use crate::kernels::kani_model::*;
use alloc::vec::Vec;

/// The capability word of the harness's processor.
static mut WORD: u32 = 0;
/// Whether the build has SDOT.
static mut DOT: bool = false;

fn harness_features() -> Features {
    // SAFETY: a harness has one thread.
    Features::from_words([unsafe { WORD }])
}

fn has_sha3_model() -> bool {
    // SAFETY: a harness has one thread.
    unsafe { WORD & bit::SHA3 != 0 }
}

fn has_dot_model() -> bool {
    // SAFETY: a harness has one thread.
    unsafe { DOT }
}

fn bytes() -> Vec<u8> {
    any_vec()
}

fn words() -> Vec<u64> {
    any_vec()
}

fn layout(dot: bool) -> Runs<Layout> {
    Runs(if dot { Layout::Dot } else { Layout::Mla })
}

fn dimension(n: u64) -> bool {
    n == 640 || n == 976 || n == 1344
}

/// Chooses whether the build has SDOT, and gives whether the layout runs and the table fits.
fn table_fits(dot: bool, table: &[u8], n: usize) -> bool {
    // SAFETY: a harness has one thread.
    unsafe { DOT = kani::any() };
    (!dot || has_dot_model()) && dimension(n as u64) && table.len() == 32 * n + 256
}

fn dot_runs(dot: bool) {
    assert!(!dot || has_dot_model(), "the routine runs only where the instructions are");
}

fn sample_check((): (), x: *mut u8, len: u64, cdf: *const u8) {
    assert!(len > 0 && len % 128 == 0 && writable(x, len) && readable(cdf, 24));
}

fn prep(dot: bool, tab: *mut u8, s: *const u8, rk: *const u8, n: u64, step: u64) {
    dot_runs(dot);
    assert!(dimension(n) && (step == 1 || step == 0x1_0000));
    assert!(writable(tab, 32 * n + 256) && readable(s, 16 * n) && readable(rk, 176));
}

fn sa(
    dot: bool, out: *mut u8, tab: *mut u8, rk: *const u8, n: u64, first: u64,
    states: *mut u64, count: u64, rc: *const u64,
) {
    dot_runs(dot);
    assert!(dimension(n) && first % 8 == 0 && first < n && count <= 2);
    assert!(writable(out, 128) && writable(tab, 32 * n + 256) && readable(rk, 176));
    assert!(writable(states, 25 * count) && rc == ROUND_CONSTANTS.0.as_ptr());
}

fn r#as(
    dot: bool, out: *mut u8, tab: *const u8, rk: *const u8, n: u64, first: u64,
    states: *mut u64, count: u64, rc: *const u64,
) {
    dot_runs(dot);
    let rows = if dot { 4 } else { 8 };
    assert!(dimension(n) && first <= n - rows && count <= rows / 4);
    assert!(writable(out, 16 * rows) && readable(tab, 32 * n + 256) && readable(rk, 176));
    assert!(writable(states, 25 * count) && rc == ROUND_CONSTANTS.0.as_ptr());
}

fn rows_as(dot: bool, out: *mut u8, rows: *const u8, stride: u64, tab: *const u8, n: u64) {
    dot_runs(dot);
    assert!(dimension(n) && 2 * n <= stride && stride <= 4096);
    assert!(writable(out, 64) && readable(rows, 4 * stride) && readable(tab, 32 * n + 256));
}

/// The column that the part of the table begins at.
static mut FIRST: u64 = 0;

fn rows_sa(
    dot: bool, out: *mut u8, rows: *const u8, stride: u64, part: *const u8, n: u64, count: u64,
) {
    dot_runs(dot);
    assert!(dimension(n) && 2 * n <= stride && stride <= 4096);
    assert!(4 <= count && count <= 24 && count % 4 == 0);
    assert!(writable(out, 16 * n) && readable(rows, count * stride));
    // SAFETY: a harness has one thread.
    let first = unsafe { FIRST };
    assert!(first % 4 == 0 && first <= n - count);
    assert!(readable(part.wrapping_sub(32 * first as usize), 32 * n + 256));
}

fn squeeze(
    lanes: u64, out: *mut u8, stride: u64, states: *const u64, blocks: u64, rc: *const u64,
) {
    assert!(lanes == 4 || has_sha3_model(), "the routine runs only where the instructions are");
    assert!(1 <= blocks && blocks <= 16 && 168 * blocks <= stride && stride <= 4096);
    assert!(writable(out, lanes * stride) && readable(states, 25 * lanes));
    assert!(rc == ROUND_CONSTANTS.0.as_ptr());
}

mod model {
    use super::*;

    models! { "fastfrodo_frodo_", sample_check, (x: *mut u8, len: u64, cdf: *const u8):
        sample = ()
    }
    models! { "fastfrodo_frodo_", prep, (tab: *mut u8, s: *const u8, rk: *const u8, n: u64, step: u64):
        prep_mla = false, prep_dot = true
    }
    models! { "fastfrodo_frodo_", sa, (
        out: *mut u8, tab: *mut u8, rk: *const u8, n: u64, first: u64,
        states: *mut u64, count: u64, rc: *const u64
    ):
        sa_mla = false, sa_dot = true
    }
    models! { "fastfrodo_frodo_", r#as, (
        out: *mut u8, tab: *const u8, rk: *const u8, n: u64, first: u64,
        states: *mut u64, count: u64, rc: *const u64
    ):
        as_mla = false, as_dot = true
    }
    models! { "fastfrodo_frodo_", rows_as, (
        out: *mut u8, rows: *const u8, stride: u64, tab: *const u8, n: u64
    ):
        rows_as_mla = false, rows_as_dot = true
    }
    models! { "fastfrodo_frodo_", rows_sa, (
        out: *mut u8, rows: *const u8, stride: u64, part: *const u8, n: u64, count: u64
    ):
        rows_sa_mla = false, rows_sa_dot = true
    }
    models! { "fastfrodo_frodo_", squeeze, (
        out: *mut u8, stride: u64, states: *const u64, blocks: u64, rc: *const u64
    ):
        squeeze2 = 2, squeeze3 = 3, squeeze4 = 4
    }
}

#[deny(dead_code)]
mod calls {
    use super::*;
    include!("kani_calls.rs");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
fn sample_passes_the_extents() {
    let (mut x, cdf) = (bytes(), [0; 24]);
    let valid = !x.is_empty() && x.len() % 128 == 0;
    accepted_if(valid);
    calls::sample(&mut x, &cdf);
    returned();
    kani::cover!(x.len() == 1 << 20, "the function returns");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(has_dot, has_dot_model)]
fn prepare_passes_the_extents() {
    let (dot, n, by_column): (bool, usize, bool) = kani::any();
    let (mut table, s, rk) = (bytes(), bytes(), [0; 176]);
    let valid = table_fits(dot, &table, n) && s.len() == 16 * n;
    accepted_if(valid);
    calls::prepare(layout(dot), &mut table, &s, &rk, n, by_column);
    returned();
    kani::cover!(dot && n == 1344, "one form returns at the largest dimension");
    kani::cover!(!dot && n == 1344, "the other form does");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(has_dot, has_dot_model)]
fn sa_tile_passes_the_extents() {
    let (dot, n, first): (bool, usize, usize) = kani::any();
    let (mut out, mut table, rk, mut states) = (bytes(), bytes(), [0; 176], words());
    let valid = table_fits(dot, &table, n)
        && out.len() == 128
        && first % 8 == 0
        && first < n
        && matches!(states.len(), 0 | 25 | 50);
    let count = states.len() / 25;
    accepted_if(valid);
    calls::sa_tile(layout(dot), &mut out, &mut table, &rk, n, first, &mut states);
    returned();
    kani::cover!(dot && first == 1336 && count == 2, "one form returns at the largest counts");
    kani::cover!(!dot && first == 1336 && count == 2, "the other form does");
    kani::cover!(count == 0, "the function returns without a state");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(has_dot, has_dot_model)]
fn as_tile_passes_the_extents() {
    let (dot, n, first): (bool, usize, usize) = kani::any();
    let (mut out, table, rk, mut states) = (bytes(), bytes(), [0; 176], words());
    let rows = if dot { 4 } else { 8 };
    let valid = table_fits(dot, &table, n)
        && out.len() == 16 * rows
        && first.checked_add(rows).is_some_and(|end| end <= n)
        && (matches!(states.len(), 0 | 25) || (states.len() == 50 && !dot));
    let count = states.len() / 25;
    accepted_if(valid);
    calls::as_tile(layout(dot), &mut out, &table, &rk, n, first, &mut states);
    returned();
    kani::cover!(dot && first == 1340 && count == 1, "one form returns at the largest counts");
    kani::cover!(!dot && first == 1336 && count == 2, "the other form does");
    kani::cover!(count == 0, "the function returns without a state");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(has_dot, has_dot_model)]
fn table_rows_as_passes_the_extents() {
    let (dot, stride, n): (bool, usize, usize) = kani::any();
    let (mut out, rows, table) = (bytes(), bytes(), bytes());
    let valid = table_fits(dot, &table, n)
        && out.len() == 64
        && 2 * n <= stride
        && stride <= 4096
        && rows.len() == 4 * stride;
    accepted_if(valid);
    calls::table_rows_as(layout(dot), &mut out, &rows, stride, &table, n);
    returned();
    kani::cover!(dot && n == 1344 && stride == 4096, "one form returns at the largest counts");
    kani::cover!(!dot && n == 1344 && stride == 4096, "the other form does");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(has_dot, has_dot_model)]
fn table_rows_sa_passes_the_extents() {
    let (dot, stride, first, n, count): (bool, usize, usize, usize, usize) = kani::any();
    let (mut out, rows, table) = (bytes(), bytes(), bytes());
    let valid = table_fits(dot, &table, n)
        && out.len() == 16 * n
        && first % 4 == 0
        && count % 4 == 0
        && 4 <= count
        && count <= 24
        && first.checked_add(count).is_some_and(|end| end <= n)
        && 2 * n <= stride
        && stride <= 4096
        && rows.len() == count * stride;
    // SAFETY: a harness has one thread.
    unsafe { FIRST = first as u64 };
    accepted_if(valid);
    calls::table_rows_sa(layout(dot), &mut out, &rows, stride, &table, first, n, count);
    returned();
    let largest = first == 1320 && count == 24 && stride == 4096;
    kani::cover!(dot && largest, "one form returns at the largest counts");
    kani::cover!(!dot && largest, "the other form does");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(crate::cpu::aarch64::features, harness_features)]
fn squeeze_rows_passes_the_extents() {
    let (word, stride, blocks): (u32, usize, usize) = kani::any();
    let lanes: usize = kani::any_where(|lanes| (2..=4).contains(lanes));
    // SAFETY: a harness has one thread.
    unsafe { WORD = word };
    let (mut out, states) = (bytes(), words());
    let valid = (lanes == 4 || has_sha3_model())
        && 1 <= blocks
        && blocks <= 16
        && 168 * blocks <= stride
        && stride <= 4096
        && states.len() == 25 * lanes
        && out.len() == lanes * stride;
    accepted_if(valid);
    let form = [Squeeze::Two, Squeeze::Three, Squeeze::Four][lanes - 2];
    calls::squeeze_rows(Runs(form), &mut out, stride, &states, blocks);
    returned();
    let largest = blocks == 16 && stride == 4096;
    kani::cover!(lanes == 2 && largest, "one form returns at the largest counts");
    kani::cover!(lanes == 3 && largest, "the second does");
    kani::cover!(lanes == 4 && largest, "the third does");
}

/// The processor and the build have the instructions of the variants chosen for them.
#[kani::proof]
fn the_choice_runs_on_the_processor() {
    let (word, dot): (u32, bool) = kani::any();
    let form = choose(Features::from_words([word]), dot);
    let Form::Arm { layout, squeeze } = form else { panic!("an aarch64 form") };
    assert!(layout.get() == Layout::Mla || (dot && word & bit::DIT == 0));
    assert!(squeeze.get() == Squeeze::Four || word & bit::SHA3 != 0);
    kani::cover!(layout.get() == Layout::Dot, "the dot products are chosen");
    kani::cover!(squeeze.get() == Squeeze::Three, "a routine with the SHA-3 instructions is chosen");
}
