//! The x86-64 routines of FrodoKEM, which `frodo/asm/gen_frodo_x86_64.py` writes.
//!
//! Each function below panics unless the lengths and counts are those that its routine's theorems
//! assume and the processor has the instructions of the variant. Of the four theorems on the bytes
//! of each routine, `FRODO_<NAME>_SUBROUTINE_CONTRACT` gives the contract in `frodo/kernel.rs`.
//! `FRODO_<NAME>_SUBROUTINE_SAFE` says that, besides the load of the return address, the loads and
//! stores are inside the arguments and the frame, and the addresses and branches are a function of
//! the pointers, the counts and the place of the call. Both assume that what a call writes is apart
//! from the code, the return address and the other arguments. No theorem is about time or the
//! features of the processor.
//!
//! # Time
//!
//! That an instruction takes the same time on any operands is assumed of the processor. Intel's
//! list of such instructions has those that the routines run on secret data, except `VPDPWSSD`,
//! `RORX`, `VPBROADCASTD` and `VPBROADCASTQ`. `VPMULLW` is on it for one value of MXCSR, which
//! [`SteadyMultiply`] loads.
//!
//! On Zen 3 and Zen 4 a load can transiently return a different word, and time can follow it. No
//! routine lets a word that it loads into a general register reach an address, a jump or a register
//! of the caller (`tools/reload`).
//!
//! # What a call leaves
//!
//! Secret data stays in vector registers 0 to 15, which the caller's `secret::Operation` clears,
//! and in `scratch`, which the caller wipes. A routine with EVEX encodings clears registers 16 to
//! 31. The products with the `A` of AES also leave words of a Keccak state in general registers,
//! and the caller's registers in their 144-byte frame. Their functions clear both.

#![allow(unsafe_code, reason = "the raw routines")]

use super::{AesForm, Form, RowsForm, ShakeRows};
use crate::cpu::x86_64::{Avx512Vl, Avx512Vnni, Features, Microarch, Vaes256, detected, features};
use crate::keccak::ROUND_CONSTANTS;
use crate::kernels::scrub;
use core::marker::PhantomData;

mod raw {
    // Each routine has a section of its own, which a linker drops if nothing calls it.
    core::arch::global_asm!(
        r#".pushsection .text.fastfrodo_frodo_sample,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/sample.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_rows_as_avx2,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/rows_as_avx2.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_rows_as_vl,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/rows_as_vl.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_rows_as_vnni,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/rows_as_vnni.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_rows_sa_avx2,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/rows_sa_avx2.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_rows_sa_vl,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/rows_sa_vl.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_rows_sa_vnni,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/rows_sa_vnni.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_shake_rows4_avx2,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/shake_rows4_avx2.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_shake_rows4_vl,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/shake_rows4_vl.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_shake_rows8,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/shake_rows8.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_sponge2,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/sponge2.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_as_aesni,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_as_aesni.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_as_vaes,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_as_vaes.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_as_vl,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_as_vl.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_as_vnni,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_as_vnni.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_as_wino,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_as_wino.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_sa_aesni,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_sa_aesni.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_sa_vaes,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_sa_vaes.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_sa_vl,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_sa_vl.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_sa_vnni,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_sa_vnni.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_frodo_aes_sa_wino,"ax",@progbits"#,
        include_str!("../../frodo/asm/x86_64/aes_sa_wino.s"),
        ".popsection",
        options(att_syntax, raw)
    );

    /// Puts a Rust item in front of each routine, which makes the call.
    macro_rules! routines {
        ($($(#[$attr:meta])* $first:literal [$($name:ident = $symbol:ident),*] $args:tt;)*) => {
            $(routines!(@each [$(#[$attr])*] $first [$($name $symbol)*] $args);)*

            /// Each routine's symbol by its name, its address and its text.
            #[cfg(test)]
            pub(super) fn all() -> std::vec::Vec<(&'static str, *const (), &'static str)> {
                std::vec![$($((
                    concat!("fastfrodo_frodo_", stringify!($name)),
                    linked::$symbol as *const (),
                    include_str!(concat!("../../frodo/asm/x86_64/", stringify!($name), ".s")),
                ),)*)*]
            }

            mod linked {
                $($(routines!(@symbol $symbol $args);)*)*
            }
        };
        (@each $attrs:tt $first:literal [$($name:ident $symbol:ident)*] $args:tt) => {
            $(routines!(@one $attrs $first $name $symbol $args);)*
        };
        (@one [$(#[$attr:meta])*] $first:literal $name:ident $symbol:ident ($($arg:ident: $ty:ty),*)) => {
            $(#[$attr])*
            #[inline(always)]
            pub(super) unsafe fn $name($($arg: $ty),*) {
                // SAFETY: forwarded whole to the caller.
                unsafe { crate::kernels::call!($first, linked::$symbol: $($arg),*) }
            }
        };
        (@symbol $symbol:ident ($($arg:ident: $ty:ty),*)) => {
            unsafe extern "C" {
                pub(super) fn $symbol($($arg: $ty),*);
            }
        };
    }

    routines! {
        /// # Safety
        ///
        /// The hypotheses of `sample_safe` (these names are of `lean/Spec/X86Statements.lean`).
        "lfence" [sample = fastfrodo_frodo_sample]
            (x: *mut u8, table: *const u8, len: u64);
        /// # Safety
        ///
        /// The hypotheses of `rows_as_safe`, and the processor runs the variant.
        "" [
            rows_as_avx2 = fastfrodo_frodo_rows_as_avx2,
            rows_as_vl = fastfrodo_frodo_rows_as_vl,
            rows_as_vnni = fastfrodo_frodo_rows_as_vnni
        ] (out: *mut u8, s: *const u8, rows: *const u8, n: u64, stride: u64, count: u64);
        /// # Safety
        ///
        /// The hypotheses of `rows_sa_safe`, and the processor runs the variant.
        "" [
            rows_sa_avx2 = fastfrodo_frodo_rows_sa_avx2,
            rows_sa_vl = fastfrodo_frodo_rows_sa_vl,
            rows_sa_vnni = fastfrodo_frodo_rows_sa_vnni
        ] (out: *mut u8, column: *const u8, rows: *const u8, n: u64, stride: u64);
        /// # Safety
        ///
        /// The hypotheses of `shake_rows_safe`, and the processor runs the variant.
        "" [
            shake_rows4_avx2 = fastfrodo_frodo_shake_rows4_avx2,
            shake_rows4_vl = fastfrodo_frodo_shake_rows4_vl,
            shake_rows8 = fastfrodo_frodo_shake_rows8
        ] (out: *mut u8, seed: *const u8, rc: *const u64, first: u64, blocks: u64, stride: u64);
        /// # Safety
        ///
        /// The hypotheses of `sponge2_safe`, and the processor has AVX512F and AVX512VL.
        "lfence" [sponge2 = fastfrodo_frodo_sponge2]
            (st: *mut u64, table: *const u64, input: *const u8, out: *mut u8, blocks: u64, rates: u64);
        /// # Safety
        ///
        /// The hypotheses of `aes_safe`, and the processor runs the variant.
        "lfence" [
            aes_as_aesni = fastfrodo_frodo_aes_as_aesni,
            aes_as_vaes = fastfrodo_frodo_aes_as_vaes,
            aes_as_vl = fastfrodo_frodo_aes_as_vl,
            aes_as_vnni = fastfrodo_frodo_aes_as_vnni,
            aes_as_wino = fastfrodo_frodo_aes_as_wino,
            aes_sa_aesni = fastfrodo_frodo_aes_sa_aesni,
            aes_sa_vaes = fastfrodo_frodo_aes_sa_vaes,
            aes_sa_vl = fastfrodo_frodo_aes_sa_vl,
            aes_sa_vnni = fastfrodo_frodo_aes_sa_vnni,
            aes_sa_wino = fastfrodo_frodo_aes_sa_wino
        ] (out: *mut u8, s: *const u8, rk: *const u8, stream: *mut u8, scratch: *mut u8, shape: u64);
    }
}

impl AesForm {
    /// Whether a processor at the crate's floor with the features `f` runs the variant.
    fn runs_on(self, f: &Features) -> bool {
        match self {
            Self::Vnni | Self::Wino | Self::VnniYmm => {
                Vaes256::available_in(f) && Avx512Vnni::available_in(f)
            }
            Self::Vaes => Vaes256::available_in(f),
            Self::Aesni => true,
        }
    }
}

impl RowsForm {
    /// Whether a processor at the crate's floor with the features `f` runs the variant.
    fn runs_on(self, f: &Features) -> bool {
        match self {
            Self::Vnni | Self::VnniYmm => Avx512Vnni::available_in(f),
            Self::Avx2 => true,
        }
    }
}

impl ShakeRows {
    /// Whether a processor at the crate's floor with the features `f` runs the variant.
    fn runs_on(self, f: &Features) -> bool {
        self == Self::Avx2 || Avx512Vl::available_in(f)
    }
}

/// The variants for a processor of the family `core` with the features `f`.
fn select(f: &Features, core: Microarch) -> Form {
    let zmm = !f.avoid_zmm_registers();
    let best = if f.is_intel() { AesForm::Vnni } else { AesForm::Wino };
    Form::x86(
        if zmm && best.runs_on(f) {
            best
        } else if AesForm::VnniYmm.runs_on(f) {
            AesForm::VnniYmm
        } else if AesForm::Vaes.runs_on(f) {
            AesForm::Vaes
        } else {
            AesForm::Aesni
        },
        if !AesForm::Vnni.runs_on(f) {
            RowsForm::Avx2
        } else if zmm {
            RowsForm::Vnni
        } else {
            RowsForm::VnniYmm
        },
        if zmm && ShakeRows::Zmm.runs_on(f) {
            ShakeRows::Zmm
        } else if ShakeRows::Vl.runs_on(f) {
            ShakeRows::Vl
        } else {
            ShakeRows::Avx2
        },
        Avx512Vl::available_in(f),
        // Granite Rapids lowers its clock during and after a product with the interleaved Keccak.
        core != Microarch::GraniteRapids,
    )
}

/// The variants to use on this processor.
#[must_use]
#[inline]
pub(super) fn detect() -> Form {
    select(&features(), Microarch::get())
}

/// Selections that cover every routine that this processor runs.
#[cfg(test)]
pub(super) fn all() -> std::vec::Vec<Form> {
    let f = features();
    let vl = Avx512Vl::available_in(&f);
    let mut forms = std::vec![detect()];
    for (aes, rows, shake, sponge2, ride) in [
        (AesForm::Vnni, RowsForm::Vnni, ShakeRows::Zmm, true, true),
        (AesForm::Vnni, RowsForm::Vnni, ShakeRows::Zmm, true, false),
        (AesForm::Wino, RowsForm::Vnni, ShakeRows::Vl, false, true),
        (AesForm::VnniYmm, RowsForm::VnniYmm, ShakeRows::Vl, true, true),
        (AesForm::Vaes, RowsForm::Avx2, ShakeRows::Zmm, true, true),
        (AesForm::Aesni, RowsForm::Avx2, ShakeRows::Avx2, false, true),
        (AesForm::Aesni, RowsForm::Avx2, ShakeRows::Vl, false, false),
    ] {
        let form = Form::x86(
            if aes.runs_on(&f) { aes } else { AesForm::Aesni },
            if rows.runs_on(&f) { rows } else { RowsForm::Avx2 },
            if shake.runs_on(&f) { shake } else { ShakeRows::Avx2 },
            sponge2 && vl,
            ride,
        );
        if !forms.contains(&form) {
            forms.push(form);
        }
    }
    forms
}

/// While a value lives, MXCSR is `0x1FBF`. On some Intel processors the time of a vector
/// multiplication depends on its operands under any other value (Intel, "MXCSR Configuration
/// Dependent Timing"). Every product runs under the guard.
///
/// The value has the control bits that compiled Rust assumes, and all six status flags set. Only a
/// load of the register clears a flag. The global allocator runs under the guard, and is assumed
/// not to load it. The operating system is assumed to restore it after a signal or a switch of
/// threads.
pub(crate) struct SteadyMultiply {
    saved: u32,
    /// The register belongs to a thread.
    thread: PhantomData<*const ()>,
}

impl SteadyMultiply {
    const STEADY: u32 = 0x1fbf;

    #[inline]
    pub(crate) fn begin() -> Self {
        #[cfg_attr(kani, allow(unused_mut))]
        let mut saved = 0u32;
        // SAFETY: stores four bytes to `saved` and loads four of a constant with no reserved bit
        // set. The control bits become those that Rust assumes, and a block without
        // `preserves_flags` may change the status flags. The block is not `nomem`, so the
        // compiler keeps the calls of the routines after it.
        #[cfg(not(kani))]
        unsafe {
            core::arch::asm!(
                "vstmxcsr [{saved}]",
                "vldmxcsr [{steady}]",
                "lfence",
                saved = in(reg) &raw mut saved,
                steady = in(reg) &Self::STEADY,
                options(nostack),
            );
        }
        Self { saved, thread: PhantomData }
    }
}

impl Drop for SteadyMultiply {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: loads the value that `begin` read from the register of this thread.
        #[cfg(not(kani))]
        unsafe {
            core::arch::asm!(
                "lfence",
                "vldmxcsr [{saved}]",
                saved = in(reg) &raw const self.saved,
                options(nostack),
            );
        }
    }
}

/// The table of `sponge2`, on whole cache lines.
#[repr(align(64))]
struct SpongeTable([u64; 136]);

/// `sponge2_table` of `lean/Spec/X86Statements.lean`: ten vectors of rotation counts, and a vector
/// for each round.
static SPONGE_TABLE: SpongeTable = {
    const RHO: [u64; 25] = [
        0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
    ];
    let mut table = [0; 136];
    let mut i = 0;
    while i < 40 {
        let (x, y) = (i / 4 % 5, 2 * (i / 20) + i % 2);
        table[i] = RHO[(x + 3 * y) % 5 + 5 * x];
        i += 1;
    }
    while i < 136 {
        table[i] = ROUND_CONSTANTS.0[(i - 40) / 4];
        i += 2;
    }
    SpongeTable(table)
};

/// Panics unless `holds`, through `error::refuse`, the only panic that the Kani harnesses accept.
#[inline(always)]
fn require(holds: bool) {
    if !holds {
        crate::error::refuse(
            "kernels::frodo",
            "a length or a count is out of range, or the processor lacks the instructions",
        );
    }
}

/// Whether `n` is a dimension and `stride` holds a row of it.
#[inline(always)]
fn holds_rows(n: usize, stride: usize) -> bool {
    matches!(n, 640 | 976 | 1344) && (2 * n..=4096).contains(&stride)
}

/// The routine of `frodo::kernel::sample`.
#[inline]
pub(crate) fn sample(x: &mut [u8], table: &[u8; 24]) {
    require(!x.is_empty() && x.len().is_multiple_of(128));
    // SAFETY: `FRODO_SAMPLE_SUBROUTINE_SAFE`: the length is in range and is that of `x`. Every
    // build assumes AVX2.
    unsafe { raw::sample(x.as_mut_ptr(), table.as_ptr(), x.len() as u64) };
}

/// The bytes below the stack pointer that a product with the `A` of AES writes.
const AES_FRAME: usize = 144;

/// Defines the function of a product with the `A` of AES.
macro_rules! aes_product {
    ($(#[$attr:meta])* $name:ident:
        $vnni:ident, $wino:ident, $vl:ident, $vaes:ident, $aesni:ident) => {
        $(#[$attr])*
        #[inline]
        #[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
        pub(crate) fn $name(
            form: AesForm,
            out: &mut [u8],
            s: &[u8],
            rk: &[u8; 176],
            stream: &mut [u8],
            scratch: &mut [u8],
            n: usize,
            blocks: usize,
            rate: usize,
        ) {
            let most = match n {
                640 => 46,
                976 => 116,
                _ => 159,
            };
            require(matches!(n, 640 | 976 | 1344) && matches!(rate, 136 | 168) && blocks <= most);
            require(out.len() == 16 * n && s.len() == 16 * n && scratch.len() == 30_976 + 16 * n);
            require(stream.len() == blocks * rate && form.runs_on(&features()));
            #[cfg(test)]
            watch::product();
            let (o, s, k) = (out.as_mut_ptr(), s.as_ptr(), rk.as_ptr());
            let (x, t) = (stream.as_mut_ptr(), scratch.as_mut_ptr());
            let shape = (n | blocks << 16 | rate << 32) as u64;
            // SAFETY: `FRODO_AES_*_SUBROUTINE_SAFE`: the counts are in range, the slices have the
            // extents, and the frame is below the stack pointer. Detection checked the crate's
            // floor, and `runs_on` the rest of the variant's instructions.
            unsafe {
                match form {
                    AesForm::Vnni => raw::$vnni(o, s, k, x, t, shape),
                    AesForm::Wino => raw::$wino(o, s, k, x, t, shape),
                    AesForm::VnniYmm => raw::$vl(o, s, k, x, t, shape),
                    AesForm::Vaes => raw::$vaes(o, s, k, x, t, shape),
                    AesForm::Aesni => raw::$aesni(o, s, k, x, t, shape),
                }
            }
            scrub::below_stack_pointer::<{ scrub::frame_depth(AES_FRAME) }>();
            scrub::scratch_registers();
        }
    };
}

aes_product! {
    /// The routine of `frodo::kernel::aes_as`.
    aes_as: aes_as_vnni, aes_as_wino, aes_as_vl, aes_as_vaes, aes_as_aesni
}

aes_product! {
    /// The routine of `frodo::kernel::aes_sa`.
    aes_sa: aes_sa_vnni, aes_sa_wino, aes_sa_vl, aes_sa_vaes, aes_sa_aesni
}

/// The routine of `frodo::kernel::sponge2`.
#[inline(always)]
pub(crate) fn sponge2(
    states: &mut [u64; 50],
    input: &[u8],
    out: &mut [u8],
    blocks: usize,
    rate_in: usize,
    rate_out: usize,
) {
    require((1..=1024).contains(&blocks));
    require(matches!(rate_in, 0 | 136 | 168) && matches!(rate_out, 0 | 136 | 168));
    require(input.len() == blocks * rate_in && out.len() == blocks * rate_out);
    require(Avx512Vl::available_in(&detected()));
    let (st, table) = (states.as_mut_ptr(), SPONGE_TABLE.0.as_ptr());
    let rates = (rate_in | rate_out << 16) as u64;
    // SAFETY: `FRODO_SPONGE2_SUBROUTINE_SAFE`: the counts are in range, the slices and the table
    // have the extents, and `available_in` shows the instructions.
    unsafe { raw::sponge2(st, table, input.as_ptr(), out.as_mut_ptr(), blocks as u64, rates) };
}

/// The routine of `frodo::kernel::shake_rows`.
#[inline(always)]
pub(crate) fn shake_rows(
    form: ShakeRows,
    out: &mut [u8],
    seed: &[u8; 16],
    first: usize,
    blocks: usize,
    stride: usize,
) {
    let lanes = if form == ShakeRows::Zmm { 8 } else { 4 };
    require((1..=16).contains(&blocks) && first <= 0x1_0000 - lanes);
    require((168 * blocks + 8..=4096).contains(&stride) && out.len() == lanes * stride);
    require(form.runs_on(&detected()));
    let (out, seed, rc) = (out.as_mut_ptr(), seed.as_ptr(), crate::kernels::address!(ROUND_CONSTANTS));
    let (first, blocks, stride) = (first as u64, blocks as u64, stride as u64);
    // SAFETY: `FRODO_SHAKE_ROWS*_SUBROUTINE_SAFE`: the counts are in range, `out` and the table
    // have the extents, a frame is below the stack pointer, and `runs_on` shows the instructions.
    unsafe {
        match form {
            ShakeRows::Zmm => raw::shake_rows8(out, seed, rc, first, blocks, stride),
            ShakeRows::Vl => raw::shake_rows4_vl(out, seed, rc, first, blocks, stride),
            ShakeRows::Avx2 => raw::shake_rows4_avx2(out, seed, rc, first, blocks, stride),
        }
    }
}

/// The routine of `frodo::kernel::rows_as`.
#[inline(always)]
pub(crate) fn rows_as(
    form: RowsForm,
    out: &mut [u8],
    st: &[u8],
    rows: &[u8],
    n: usize,
    stride: usize,
    count: usize,
) {
    require(holds_rows(n, stride) && matches!(count, 4 | 8) && form.runs_on(&detected()));
    require(out.len() == 16 * count && st.len() == 16 * n && rows.len() == count * stride);
    #[cfg(test)]
    watch::product();
    let (o, s, r) = (out.as_mut_ptr(), st.as_ptr(), rows.as_ptr());
    let (n, stride, count) = (n as u64, stride as u64, count as u64);
    // SAFETY: `FRODO_ROWS_AS_*_SUBROUTINE_SAFE`: the counts are in range, the slices have the
    // extents, and `runs_on` shows the instructions.
    unsafe {
        match form {
            RowsForm::Vnni => raw::rows_as_vnni(o, s, r, n, stride, count),
            RowsForm::VnniYmm => raw::rows_as_vl(o, s, r, n, stride, count),
            RowsForm::Avx2 => raw::rows_as_avx2(o, s, r, n, stride, count),
        }
    }
}

/// The routine of `frodo::kernel::rows_sa`.
#[inline(always)]
pub(crate) fn rows_sa(
    form: RowsForm,
    out: &mut [u8],
    s: &[u8],
    first: usize,
    rows: &[u8],
    n: usize,
    stride: usize,
) {
    let count = if form == RowsForm::Avx2 { 4 } else { 8 };
    require(holds_rows(n, stride) && first <= n - count && form.runs_on(&detected()));
    require(out.len() == 16 * n && s.len() == 16 * n && rows.len() == count * stride);
    #[cfg(test)]
    watch::product();
    let (o, s, r) = (out.as_mut_ptr(), s.as_ptr().wrapping_add(2 * first), rows.as_ptr());
    let (n, stride) = (n as u64, stride as u64);
    // SAFETY: `FRODO_ROWS_SA_*_SUBROUTINE_SAFE`: the counts are in range, the slices have the
    // extents, the second argument is the address of column `first`, and `runs_on` shows the
    // instructions.
    unsafe {
        match form {
            RowsForm::Vnni => raw::rows_sa_vnni(o, s, r, n, stride),
            RowsForm::VnniYmm => raw::rows_sa_vl(o, s, r, n, stride),
            RowsForm::Avx2 => raw::rows_sa_avx2(o, s, r, n, stride),
        }
    }
}

#[cfg(kani)]
mod kani_proofs;
#[cfg(test)]
mod tests;

/// What a test reads of the mode that the products ran in.
#[cfg(test)]
pub(crate) mod watch {
    use core::cell::Cell;

    std::thread_local! {
        static CALLS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    }

    /// The value of MXCSR.
    pub(crate) fn mode() -> u32 {
        let mut value = 0u32;
        // SAFETY: stores four bytes to `value`.
        unsafe { core::arch::asm!("vstmxcsr [{}]", in(reg) &raw mut value, options(nostack)) };
        value
    }

    pub(super) fn product() {
        let (all, unsteady) = CALLS.get();
        CALLS.set((all + 1, unsteady + usize::from(mode() != 0x1fbf)));
    }

    /// The products that this thread has called since the last time it asked, and how many of
    /// them outside a `SteadyMultiply`.
    pub(crate) fn take() -> (usize, usize) {
        CALLS.take()
    }
}
