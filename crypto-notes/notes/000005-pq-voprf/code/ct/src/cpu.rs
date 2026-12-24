//! Vector instructions chosen at run time. On x86-64, [`avx2!`](crate::avx2) compiles the body of a function twice, for the
//! baseline and for AVX2, and runs the second where the processor has it. What the body calls must be inlined to gain.
//! Elsewhere, and with `--cfg sylvanite_plain` (the translation to Lean), the macro is the body itself.
//! tools/extract.py compares the two expansions, as text and as MIR.

use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// x86-64 microarchitecture levels: V3 has AVX2, V4 has AVX-512. Other processors are `Base`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    Base = 1,
    V3 = 2,
    V4 = 3,
}

/// `--cfg sylvanite_no_avx2` and `--cfg sylvanite_no_avx512` lower the limit from the start.
static LIMIT: AtomicU8 = AtomicU8::new(if cfg!(sylvanite_no_avx2) { 1 } else if cfg!(sylvanite_no_avx512) { 2 } else { 3 });
static FOUND: AtomicU8 = AtomicU8::new(0);

#[inline]
fn from_u8(x: u8) -> Level {
    match x {
        3 => Level::V4,
        2 => Level::V3,
        _ => Level::Base,
    }
}

/// The best level that this processor and operating system support.
#[inline]
fn found() -> Level {
    let mut found = FOUND.load(Relaxed);
    if found == 0 {
        found = detect() as u8;
        FOUND.store(found, Relaxed);
    }
    from_u8(found)
}

/// The best level that this processor and operating system support, up to the limit set by [`limit`].
#[inline]
pub fn level() -> Level {
    found().min(from_u8(LIMIT.load(Relaxed)))
}

/// Sets the cap on what [`level`] returns, in place of any earlier one and of the one from `--cfg`. For tests and benchmarks.
pub fn limit(max: Level) {
    LIMIT.store(max as u8, Relaxed)
}

#[cfg(not(target_arch = "x86_64"))]
fn detect() -> Level {
    Level::Base
}

#[cfg(target_arch = "x86_64")]
#[cold]
#[inline(never)]
fn detect() -> Level {
    use core::arch::x86_64::{__cpuid, __cpuid_count, _xgetbv};
    let has = |reg: u32, bits: &[u32]| bits.iter().all(|b| reg >> b & 1 == 1);
    if __cpuid(0).eax < 7 || __cpuid(0x8000_0000).eax < 0x8000_0001 {
        return Level::Base;
    }
    let (one, seven, ext) = (__cpuid(1), __cpuid_count(7, 0), __cpuid(0x8000_0001));
    // SSE3, SSSE3, FMA, SSE4.1, SSE4.2, MOVBE, POPCNT, XSAVE, OSXSAVE, AVX, F16C; BMI1, AVX2, BMI2; LZCNT.
    if !has(one.ecx, &[0, 9, 12, 19, 20, 22, 23, 26, 27, 28, 29]) || !has(seven.ebx, &[3, 5, 8]) || !has(ext.ecx, &[5]) {
        return Level::Base;
    }
    // SAFETY: OSXSAVE is set, so XGETBV is available.
    let saved = unsafe { _xgetbv(0) } as u32;
    if !has(saved, &[1, 2]) {
        Level::Base
    } else if has(saved, &[5, 6, 7]) && has(seven.ebx, &[16, 17, 28, 30, 31]) {
        Level::V4 // AVX-512 F, DQ, CD, BW, VL, and the system saves their registers
    } else {
        Level::V3
    }
}

/// Apart, so that the caller's stack frame does not hold this form's variables while another runs.
#[cfg(target_arch = "x86_64")]
#[inline(never)]
fn on_base<A, R>(f: impl FnOnce(A) -> R, a: A) -> R {
    f(a)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,bmi1,bmi2,lzcnt,movbe,popcnt")]
fn on_avx2<A, R>(f: impl FnOnce(A) -> R, a: A) -> R {
    f(a)
}

#[cfg(all(target_arch = "x86_64", sylvanite_wide))]
#[target_feature(enable = "avx2,bmi1,bmi2,lzcnt,movbe,popcnt,avx512f,avx512bw,avx512cd,avx512dq,avx512vl")]
#[inline(never)]
fn on_avx512<A, R>(f: impl FnOnce(A) -> R, a: A) -> R {
    f(a)
}

/// Returns `f(a)`.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn avx2<A, R>(f: impl FnOnce(A) -> R, a: A) -> R {
    // SAFETY: the processor has the features.
    if level() >= Level::V3 { unsafe { on_avx2(f, a) } } else { on_base(f, a) }
}

/// Returns `f(a)`. For the four-lane Keccak only: memcheck cannot run AVX-512, and tools/ct/wide.py checks that function.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn avx512<A, R>(f: impl FnOnce(A) -> R, a: A) -> R {
    #[cfg(sylvanite_wide)]
    if level() == Level::V4 {
        // SAFETY: the processor has the features.
        return unsafe { on_avx512(f, a) };
    }
    avx2(f, a)
}

/// `avx2! { a => .. }` is the whole body of a function, and `a` the parameter that it writes to, if any, else `_`.
/// As an argument `a` is known not to overlap what the closure captures, which vector code needs.
#[cfg(all(target_arch = "x86_64", not(sylvanite_plain)))]
#[macro_export]
macro_rules! avx2 {
    (_ => $($body:tt)*) => { $crate::cpu::avx2(#[inline(always)] move |()| { $($body)* }, ()) };
    ($a:ident => $($body:tt)*) => { $crate::cpu::avx2(#[inline(always)] move |$a| { $($body)* }, $a) };
}
#[cfg(not(all(target_arch = "x86_64", not(sylvanite_plain))))]
#[macro_export]
macro_rules! avx2 { ($a:tt => $($body:tt)*) => {{ $($body)* }} }

/// As [`avx2!`] with a named parameter, and with a third form for AVX-512.
#[cfg(all(target_arch = "x86_64", not(sylvanite_plain)))]
#[macro_export]
macro_rules! avx512 { ($a:ident => $($body:tt)*) => { $crate::cpu::avx512(#[inline(always)] move |$a| { $($body)* }, $a) } }
#[cfg(not(all(target_arch = "x86_64", not(sylvanite_plain))))]
#[macro_export]
macro_rules! avx512 { ($a:tt => $($body:tt)*) => {{ $($body)* }} }
