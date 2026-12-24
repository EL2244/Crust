//! Models of the routines, which check the extents and the ranges that the theorems assume, and
//! the harnesses that run each function of `frodo::kernel` against them on any counts and features
//! of the processor, and lengths up to `2^20`.
//!
//! A harness checks that the function makes the call of the claim on its variant (`kani_calls.rs`)
//! and clears the claim's frame if its arguments meet the requirements of `frodo::kernel` on
//! lengths and counts and the processor has the variant's features, and that it calls
//! `error::refuse` otherwise. Any other panic fails the harness. The models do not check that the
//! arrays are apart, which the references and the statics give. The sampler also takes lengths
//! above the bound of its contract, as its theorems do. A model has the symbol of its routine, and
//! Kani fails a call of a symbol whose model the harness does not name.

use super::*;
use crate::cpu::x86_64::bit;
use crate::frodo::trusted as kernel;
use crate::keccak::kani_proofs::{RC, RHO};
use crate::kernels::frodo::{Runs, Sponge2};
use crate::kernels::kani_model::*;

/// The features that a routine needs above the floor, as bits `W2_*` and `W3_*`.
type Needs = (u32, u32);
const FLOOR: Needs = (0, 0);
const VL: Needs = (bit::W2_AVX512F | bit::W2_AVX512VL, 0);
const VNNI: Needs = (VL.0 | bit::W2_AVX512BW, bit::W3_VNNI);
const VAES: Needs = (bit::W2_AVX2, bit::W3_VAES);

const fn with_vaes(needs: Needs) -> Needs {
    (needs.0 | VAES.0, needs.1 | VAES.1)
}

/// The capability words of the harness's processor.
static mut WORDS: [u32; 4] = [0; 4];

fn harness_features() -> Features {
    // SAFETY: a harness has one thread.
    Features::from_words(unsafe { WORDS })
}

fn has(needs: Needs) -> bool {
    let [.., w2, w3] = harness_features().words();
    w2 & needs.0 == needs.0 && w3 & needs.1 == needs.1
}

/// Chooses the features. The call is accepted if it is `valid` and they have `needs`.
fn any_processor(valid: bool, needs: Needs) {
    // SAFETY: a harness has one thread.
    unsafe { WORDS = kani::any() };
    accepted_if(valid && has(needs));
}

fn runs(needs: Needs) {
    assert!(has(needs), "the processor has the routine's instructions");
}

fn bytes() -> alloc::vec::Vec<u8> {
    any_vec()
}

fn valid_n(n: u64) -> bool {
    n == 640 || n == 976 || n == 1344
}

fn riding_blocks(n: u64) -> u64 {
    if n == 640 { 46 } else if n == 976 { 116 } else { 159 }
}

/// Whether `len = a b`, for `a` and `b` below `2^16`.
fn is_product(len: usize, a: usize, b: usize) -> bool {
    a < 1 << 16 && b < 1 << 16 && len == a * b
}

/// `sponge2_table` of `lean/Spec/X86Statements.lean`.
const SPONGE2: [u64; 136] = {
    let (mut table, mut i) = ([0; 136], 0);
    while i < 136 {
        let (x, y) = (i / 4 % 5, 2 * (i / 20) + i % 2);
        table[i] = match (i < 40, i % 2) {
            (true, _) => RHO[(x + 3 * y) % 5 + 5 * x],
            (false, 0) => RC[(i - 40) / 4],
            _ => 0,
        };
        i += 1;
    }
    table
};

fn sample_check(f: Needs, x: *mut u8, table: *const u8, len: u64) {
    runs(f);
    assert!(0 < len && len % 128 == 0 && writable(x, len) && readable(table, 24));
}

fn rows_as_check(f: Needs, o: *mut u8, s: *const u8, r: *const u8, n: u64, step: u64, count: u64) {
    runs(f);
    assert!(valid_n(n) && (count == 4 || count == 8) && 2 * n <= step && step <= 4096);
    assert!(writable(o, 16 * count) && readable(s, 16 * n) && readable(r, count * step));
}

/// The first column of the harness's call of `rows_sa`, which the routine is not given.
static mut FIRST: usize = 0;

fn rows_sa_check<const L: u64>(f: Needs, o: *mut u8, c: *const u8, r: *const u8, n: u64, step: u64) {
    runs(f);
    // SAFETY: a harness has one thread.
    let first = unsafe { FIRST };
    assert!(valid_n(n) && first as u64 + L <= n && 2 * n <= step && step <= 4096);
    assert!(writable(o, 16 * n) && readable(c.wrapping_sub(2 * first), 16 * n));
    assert!(readable(r, L * step));
}

fn shake_check<const L: u64>(
    f: Needs,
    o: *mut u8,
    d: *const u8,
    rc: *const u64,
    i: u64,
    nb: u64,
    step: u64,
) {
    runs(f);
    assert!(1 <= nb && nb <= 16 && 168 * nb + 8 <= step && step <= 4096 && i + L <= 0x1_0000);
    assert!(writable(o, L * step) && readable(d, 16) && rc == ROUND_CONSTANTS.0.as_ptr());
}

fn sponge2_check(f: Needs, s: *mut u64, t: *const u64, i: *const u8, o: *mut u8, nb: u64, r: u64) {
    runs(f);
    let (rate_in, rate_out) = (r % (1 << 16), r >> 16);
    let rate = |r: u64| r == 0 || r == 136 || r == 168;
    assert!(1 <= nb && nb <= 1024 && rate(rate_in) && rate(rate_out));
    assert!(writable(s, 50) && t == SPONGE_TABLE.0.as_ptr());
    assert!(readable(i, nb * rate_in) && writable(o, nb * rate_out));
}

fn aes_check(f: Needs, o: *mut u8, s: *const u8, k: *const u8, x: *mut u8, t: *mut u8, w: u64) {
    runs(f);
    let (n, blocks, rate) = (w % (1 << 16), (w >> 16) % (1 << 16), w >> 32);
    assert!(valid_n(n) && (rate == 136 || rate == 168) && blocks <= riding_blocks(n));
    assert!(writable(o, 16 * n) && readable(s, 16 * n) && readable(k, 176));
    assert!(writable(x, blocks * rate) && writable(t, 30_976 + 16 * n));
}

mod model {
    use super::*;

    models! { "fastfrodo_frodo_", sample_check, (x: *mut u8, table: *const u8, len: u64):
        sample = FLOOR,
    }
    models! { "fastfrodo_frodo_", rows_as_check, (o: *mut u8, s: *const u8, r: *const u8, n: u64, step: u64, count: u64):
        rows_as_vnni = VNNI,
        rows_as_vl = VNNI,
        rows_as_avx2 = FLOOR,
    }
    models! { "fastfrodo_frodo_", rows_sa_check::<8>, (o: *mut u8, c: *const u8, r: *const u8, n: u64, step: u64):
        rows_sa_vnni = VNNI,
        rows_sa_vl = VNNI,
    }
    models! { "fastfrodo_frodo_", rows_sa_check::<4>, (o: *mut u8, c: *const u8, r: *const u8, n: u64, step: u64):
        rows_sa_avx2 = FLOOR,
    }
    models! { "fastfrodo_frodo_", shake_check::<8>, (o: *mut u8, d: *const u8, rc: *const u64, i: u64, nb: u64, step: u64):
        shake_rows8 = VL,
    }
    models! { "fastfrodo_frodo_", shake_check::<4>, (o: *mut u8, d: *const u8, rc: *const u64, i: u64, nb: u64, step: u64):
        shake_rows4_vl = VL,
        shake_rows4_avx2 = FLOOR,
    }
    models! { "fastfrodo_frodo_", sponge2_check, (s: *mut u64, t: *const u64, i: *const u8, o: *mut u8, nb: u64, r: u64):
        sponge2 = VL,
    }
    models! { "fastfrodo_frodo_", aes_check, (o: *mut u8, s: *const u8, k: *const u8, x: *mut u8, t: *mut u8, w: u64):
        aes_as_vnni = with_vaes(VNNI),
        aes_as_wino = with_vaes(VNNI),
        aes_as_vl = with_vaes(VNNI),
        aes_as_vaes = VAES,
        aes_as_aesni = FLOOR,
        aes_sa_vnni = with_vaes(VNNI),
        aes_sa_wino = with_vaes(VNNI),
        aes_sa_vl = with_vaes(VNNI),
        aes_sa_vaes = VAES,
        aes_sa_aesni = FLOOR,
    }
}

#[deny(dead_code)]
mod calls {
    use super::*;
    include!("kani_calls.rs");
}

fn any_rows_form() -> (RowsForm, u8, Needs) {
    let i: u8 = kani::any_where(|i| *i < 3);
    let (form, needs) = [
        (RowsForm::Vnni, VNNI),
        (RowsForm::VnniYmm, VNNI),
        (RowsForm::Avx2, FLOOR),
    ][usize::from(i)];
    (form, i, needs)
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
fn sample_passes_the_extents() {
    let (mut x, table) = (bytes(), [0; 24]);
    let len = x.len() as u64;
    any_processor(len > 0 && len % 128 == 0, FLOOR);
    calls::sample(&mut x, &table);
    returned();
    kani::cover!(len == 1 << 20, "the function returns");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(crate::cpu::x86_64::detected, harness_features)]
fn rows_as_passes_the_extents() {
    let ((form, i, needs), (n, stride, count)) = (any_rows_form(), kani::any());
    let (mut out, st, rows) = (bytes(), bytes(), bytes());
    let valid = valid_n(n as u64) && (count == 4 || count == 8) && 2 * n <= stride;
    let valid = valid && stride <= 4096 && out.len() == 16 * count && st.len() == 16 * n;
    any_processor(valid && is_product(rows.len(), count, stride), needs);
    calls::rows_as(Runs(form), &mut out, &st, &rows, n, stride, count);
    returned();
    kani::cover!(i == 0 && n == 1344 && stride == 4096 && count == 8, "the largest call returns");
    kani::cover!(i == 1, "the second form returns");
    kani::cover!(i == 2, "the third form returns");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(crate::cpu::x86_64::detected, harness_features)]
fn rows_sa_passes_the_extents() {
    let ((form, i, needs), (first, n, stride)) = (any_rows_form(), kani::any());
    let (mut out, s, rows) = (bytes(), bytes(), bytes());
    let count = if i == 2 { 4 } else { 8 };
    let valid = valid_n(n as u64) && first <= n && first + count <= n && 2 * n <= stride;
    let valid = valid && stride <= 4096 && out.len() == 16 * n && s.len() == 16 * n;
    // SAFETY: a harness has one thread.
    unsafe { FIRST = first };
    any_processor(valid && is_product(rows.len(), count, stride), needs);
    calls::rows_sa(Runs(form), &mut out, &s, first, &rows, n, stride);
    returned();
    kani::cover!(i == 0 && first == 1336 && stride == 4096, "the largest call returns");
    kani::cover!(i == 1, "the second form returns");
    kani::cover!(i == 2 && first == 1340, "the third form returns");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(crate::cpu::x86_64::detected, harness_features)]
fn shake_rows_passes_the_extents() {
    let i: u8 = kani::any_where(|i| *i < 3);
    let (form, needs, lanes) =
        [(ShakeRows::Zmm, VL, 8), (ShakeRows::Vl, VL, 4), (ShakeRows::Avx2, FLOOR, 4)][usize::from(i)];
    let (first, blocks, stride): (usize, usize, usize) = kani::any();
    let (mut out, seed) = (bytes(), [0; 16]);
    let valid = 1 <= blocks && blocks <= 16 && 168 * blocks + 8 <= stride && stride <= 4096;
    let valid = valid && out.len() == lanes * stride;
    let valid = valid && first < 0x1_0000 && first + lanes <= 0x1_0000;
    any_processor(valid, needs);
    calls::shake_rows(Runs(form), &mut out, &seed, first, blocks, stride);
    // The rows of `A` are public, and the function leaves the frame.
    returned_public();
    kani::cover!(i == 0 && blocks == 16 && stride == 4096, "the largest call returns");
    kani::cover!(i == 1 && first == 0xfffc, "the second form returns");
    kani::cover!(i == 2, "the third form returns");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(crate::cpu::x86_64::detected, harness_features)]
fn sponge2_passes_the_extents() {
    let (blocks, rate_in, rate_out): (usize, usize, usize) = kani::any();
    let (mut states, input, mut out) = ([0; 50], bytes(), bytes());
    let rate = |r: usize| r == 0 || r == 136 || r == 168;
    let valid = 1 <= blocks && blocks <= 1024 && rate(rate_in) && rate(rate_out);
    let valid = valid && is_product(input.len(), blocks, rate_in);
    any_processor(valid && is_product(out.len(), blocks, rate_out), VL);
    calls::sponge2(Runs(Sponge2), &mut states, &input, &mut out, blocks, rate_in, rate_out);
    returned();
    kani::cover!(blocks == 1024 && rate_in == 168 && rate_out == 168, "the largest call returns");
    kani::cover!(rate_in == 0 && rate_out == 0, "a call without data returns");
}

type AesProduct =
    fn(Runs<AesForm>, &mut [u8], &[u8], &[u8; 176], &mut [u8], &mut [u8], usize, usize, usize);

fn aes_harness(product: AesProduct) {
    let i: u8 = kani::any_where(|i| *i < 5);
    let (form, needs) = [
        (AesForm::Vnni, with_vaes(VNNI)),
        (AesForm::Wino, with_vaes(VNNI)),
        (AesForm::VnniYmm, with_vaes(VNNI)),
        (AesForm::Vaes, VAES),
        (AesForm::Aesni, FLOOR),
    ][usize::from(i)];
    let (n, blocks, rate): (usize, usize, usize) = kani::any();
    let (mut out, s, rk) = (bytes(), bytes(), [0; 176]);
    let (mut stream, mut scratch) = (bytes(), bytes());
    let valid = valid_n(n as u64) && (rate == 136 || rate == 168);
    let valid = valid && blocks as u64 <= riding_blocks(n as u64) && out.len() == 16 * n;
    let valid = valid && s.len() == 16 * n && scratch.len() == 30_976 + 16 * n;
    any_processor(valid && is_product(stream.len(), blocks, rate), needs);
    product(Runs(form), &mut out, &s, &rk, &mut stream, &mut scratch, n, blocks, rate);
    returned();
    kani::cover!(i == 0 && n == 1344 && blocks == 159 && rate == 168, "the largest call returns");
    kani::cover!(i == 1 && blocks == 0, "the second form returns");
    kani::cover!(i == 2, "the third form returns");
    kani::cover!(i == 3, "the fourth form returns");
    kani::cover!(i == 4, "the fifth form returns");
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(crate::cpu::x86_64::features, harness_features)]
fn aes_as_passes_the_extents() {
    aes_harness(calls::aes_as);
}

#[kani::proof]
#[kani::stub(crate::error::refuse, refused)]
#[kani::stub(crate::cpu::x86_64::features, harness_features)]
fn aes_sa_passes_the_extents() {
    aes_harness(calls::aes_sa);
}

/// The processor has the instructions of the variants chosen for it.
#[kani::proof]
fn the_choice_runs_on_the_processor() {
    any_processor(true, FLOOR);
    let core = [Microarch::Intel, Microarch::Other, Microarch::GraniteRapids];
    let form = select(&harness_features(), core[kani::any_where(|i: &usize| *i < 3)]);
    let Form::X86 { aes, rows, shake, sponge2, .. } = form else { panic!("an x86-64 form") };
    assert!(has(match aes.get() {
        AesForm::Vnni | AesForm::Wino | AesForm::VnniYmm => with_vaes(VNNI),
        AesForm::Vaes => VAES,
        AesForm::Aesni => FLOOR,
    }));
    assert!(has(if rows.get() == RowsForm::Avx2 { FLOOR } else { VNNI }));
    assert!(has(if shake.get() == ShakeRows::Avx2 { FLOOR } else { VL }));
    assert!(sponge2.is_none() || has(VL));
    kani::cover!(aes.get() == AesForm::Wino && sponge2.is_some(), "a choice above the floor");
    kani::cover!(aes.get() == AesForm::Aesni && shake.get() == ShakeRows::Avx2, "the floor");
}
