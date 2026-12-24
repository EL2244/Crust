//! Processor state around work on secrets. Best effort: the system may have saved registers elsewhere.

use core::hint::black_box;
use core::mem::MaybeUninit;

#[cfg(any(
    all(target_arch = "x86_64", not(target_feature = "sse2")),
    all(target_arch = "aarch64", not(target_feature = "neon"))
))]
compile_error!("targets without vector registers (kernels) are not supported");

#[cfg(not(any(
    target_arch = "wasm32",
    all(any(target_arch = "x86_64", target_arch = "aarch64"), target_pointer_width = "64", target_endian = "little"),
    sylvanite_unchecked_target
)))]
compile_error!("constant time is not checked on this target; --cfg sylvanite_unchecked_target builds it anyway");

#[cfg(all(any(target_feature = "avx512f", target_feature = "sve"), not(sylvanite_unchecked_target)))]
compile_error!("constant time is not checked with AVX-512 or SVE in the target-cpu; --cfg sylvanite_unchecked_target builds it anyway");

/// Bytes of stack that [`guarded`] overwrites. Unoptimised builds have larger frames.
pub const WIPED_STACK: usize = if cfg!(debug_assertions) { 128 << 10 } else { 64 << 10 };

/// Runs `f`, then overwrites [`WIPED_STACK`] bytes of stack below the caller and, on x86-64 and aarch64,
/// the scratch registers, also if `f` unwinds, but not if it aborts. On aarch64, `f` runs with data-independent
/// timing (DIT) if Linux, Android or Apple's system reports it, or if the build has the target feature dit.
/// On x86-64, `f` starts after [`drain`] and runs with MXCSR = 0x1fbf (default rounding, exceptions masked),
/// which Intel asks for around vector multiplications of secrets (MCDT).
#[inline(always)]
pub fn guarded<R>(f: impl FnOnce() -> R) -> R {
    #[inline(never)]
    fn apart<R>(f: impl FnOnce() -> R) -> R {
        f()
    }
    /// The frames of the erasing functions begin where this one does, and they do not write all their bytes.
    #[inline(never)]
    fn lower<R>(f: impl FnOnce() -> R) -> R {
        black_box(&mut [0u64; 16]);
        apart(f)
    }
    if cfg!(target_arch = "x86_64") {
        drain();
    }
    let _guard = Guard(arch::enter());
    if cfg!(target_arch = "wasm32") {
        return apart(f);
    } else if size_of::<R>() == 0 || size_of::<R>() > 8 {
        return lower(f);
    }
    // Natively, a small result would come back in a register, whose unused bits can hold what was there before.
    let mut out = MaybeUninit::uninit();
    lower(|| {
        out.write(f());
    });
    // SAFETY: written just above.
    unsafe { out.assume_init() }
}

struct Guard(arch::Saved);

impl Drop for Guard {
    #[inline(always)]
    fn drop(&mut self) {
        // Registers first: a signal during the stack wipe would save them below the wiped part.
        arch::registers();
        stack();
        arch::leave(self.0);
    }
}

#[inline(never)]
fn stack() {
    let mut pad = [0u64; WIPED_STACK / 8];
    black_box(&mut pad);
}

/// On x86-64, stores zero 64 times. Zen 3 and Zen 4 at times hand a load the word of an older store, and the time then follows
/// that word. The zeros push the caller's copies of secrets out of the queue of stores.
#[inline(never)]
pub fn drain() {
    // SAFETY: the block may use the stack below the pointer.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!(".rept 64", "mov qword ptr [rsp - 8], 0", ".endr", options(preserves_flags))
    };
}

/// Whether data-independent timing is on for this thread. Always false outside aarch64.
pub fn dit_is_on() -> bool {
    arch::dit_is_on()
}

/// Runs `f` with speculative store bypass disabled (SSBD) for this thread, re-enabling it afterwards even if `f` unwinds. It does
/// so on Linux and Android, on aarch64 and on Intel's cores except Skylake-SP, Cascade Lake and Sapphire Rapids; on Zen 3 and Zen
/// 4 the setting would enlarge differences in time. Elsewhere, or if the system refuses, `f` runs unchanged, which [`ssbd_is_on`]
/// reports. Since this needs up to three system calls (prctl), [`guarded`] leaves it to the program, which calls it around guarded
/// calls. Threads that `f` starts keep the setting; threads already running are not covered.
pub fn ssbd<R>(f: impl FnOnce() -> R) -> R {
    struct Enable;
    impl Drop for Enable {
        fn drop(&mut self) {
            bypass::set(bypass::ENABLED);
        }
    }
    let _back = (arch::gains_by_ssbd() && bypass::get() == bypass::CHOSEN | bypass::ENABLED).then(|| {
        bypass::set(bypass::DISABLED);
        Enable
    });
    f()
}

/// Whether the system reports speculative store bypass as disabled for this thread. False also where it reports no bypass, as
/// Linux on aarch64 does when it disables the bypass for all.
pub fn ssbd_is_on() -> bool {
    let state = bypass::get();
    state > 0 && state & bypass::ENABLED == 0
}

/// PR_SPEC_STORE_BYPASS of prctl(2). The state is negative after an error; it is zero when the system reports no bypass.
mod bypass {
    use core::ffi::{c_int, c_ulong};

    pub const CHOSEN: c_int = 1;
    pub const ENABLED: c_int = 2;
    pub const DISABLED: c_int = 4;

    #[cfg(all(any(target_os = "linux", target_os = "android"), any(target_arch = "x86_64", target_arch = "aarch64")))]
    fn control(option: c_int, state: c_ulong) -> c_int {
        unsafe extern "C" {
            fn prctl(option: c_int, ...) -> c_int;
        }
        const ZERO: c_ulong = 0;
        // SAFETY: these two options take numbers only.
        unsafe { prctl(option, ZERO, state, ZERO, ZERO) }
    }

    #[cfg(not(all(any(target_os = "linux", target_os = "android"), any(target_arch = "x86_64", target_arch = "aarch64"))))]
    fn control(_: c_int, _: c_ulong) -> c_int {
        -1
    }

    pub fn get() -> c_int {
        control(52, 0)
    }

    pub fn set(state: c_int) {
        control(53, state as c_ulong);
    }
}

#[cfg(target_arch = "x86_64")]
mod arch {
    use core::arch::asm;
    use core::arch::x86_64::{__cpuid, __cpuid_count};
    use core::sync::atomic::{AtomicU8, Ordering::*};

    /// The caller's MXCSR.
    pub type Saved = u32;

    pub fn dit_is_on() -> bool {
        false
    }

    #[inline(always)]
    pub fn enter() -> u32 {
        let mut x = [0u32, 0x1fbf];
        // SAFETY: 0x1fbf is the default floating-point mode with all status flags set.
        unsafe { asm!("stmxcsr [{0}]", "ldmxcsr [{0} + 4]", "lfence", in(reg) x.as_mut_ptr(), options(nostack)) };
        x[0]
    }

    #[inline(always)]
    pub fn leave(saved: u32) {
        // The second fence is for a caller that is itself guarded.
        // SAFETY: restores the value that `enter` read.
        unsafe { asm!("lfence", "ldmxcsr [{}]", "lfence", in(reg) &saved, options(readonly, nostack)) };
    }

    /// "GenuineIntel", and neither model 0x55 nor model 0x8f of family 6.
    pub fn gains_by_ssbd() -> bool {
        static FOUND: AtomicU8 = AtomicU8::new(0);
        if FOUND.load(Relaxed) == 0 {
            let gains = __cpuid(0).ebx == 0x756e_6547 && !matches!(__cpuid(1).eax & 0x0fff_0ff0, 0x5_0650 | 0x8_06f0);
            FOUND.store(1 + gains as u8, Relaxed);
        }
        FOUND.load(Relaxed) == 2
    }

    /// Which vector registers exist: AVX, AVX-512 F, AVX-512 VL. The C library's memcpy uses them whatever the level of
    /// our own code is.
    fn width() -> [bool; 3] {
        static FOUND: [AtomicU8; 4] = [const { AtomicU8::new(0) }; 4];
        if FOUND[3].load(Acquire) == 0 {
            FOUND[0].store(saved(1, 3) as u8, Relaxed);
            FOUND[1].store((saved(1, 3) && saved(5, 7) && seven(16)) as u8, Relaxed);
            FOUND[2].store(seven(31) as u8, Relaxed);
            FOUND[3].store(1, Release);
        }
        [0, 1, 2].map(|i| FOUND[i].load(Relaxed) != 0)
    }

    /// Whether there is AVX and the system saves the registers that these bits of XCR0 name.
    #[inline(never)]
    fn saved(at: u32, bits: u32) -> bool {
        // OSXSAVE and AVX.
        if __cpuid(1).ecx >> 27 & 3 != 3 {
            return false;
        }
        let x: u32;
        // SAFETY: OSXSAVE is set, so XGETBV is available.
        unsafe { asm!("xgetbv", in("ecx") 0, out("eax") x, out("edx") _, options(nomem, nostack, preserves_flags)) };
        x >> at & bits == bits
    }

    #[inline(never)]
    fn seven(bit: u32) -> bool {
        __cpuid(0).eax >= 7 && __cpuid_count(7, 0).ebx >> bit & 1 == 1
    }

    #[inline(never)]
    pub fn registers() {
        let [avx, wide, vl] = width();
        // SAFETY: only registers declared as clobbered are written, with instructions that `width` reports.
        unsafe {
            if wide && vl {
                asm!(".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "vpxord %xmm\\r,%xmm\\r,%xmm\\r", ".endr",
                    clobber_abi("sysv64"), options(att_syntax, nomem, nostack));
            } else if wide {
                asm!(".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "vpxord %zmm\\r,%zmm\\r,%zmm\\r", ".endr",
                    clobber_abi("sysv64"), options(att_syntax, nomem, nostack));
            }
            if wide {
                asm!(".irp r,0,1,2,3,4,5,6,7", "kxorw %k\\r,%k\\r,%k\\r", ".endr",
                    clobber_abi("sysv64"), options(att_syntax, nomem, nostack));
            }
            if avx {
                asm!("vzeroall", clobber_abi("sysv64"), options(nomem, nostack));
            } else {
                asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15", "pxor %xmm\\r,%xmm\\r", ".endr",
                    clobber_abi("sysv64"), options(att_syntax, nomem, nostack));
            }
            asm!(".irp r,eax,ecx,edx,esi,edi,r8d,r9d,r10d,r11d", "xor %\\r,%\\r", ".endr",
                clobber_abi("sysv64"), options(att_syntax, nomem, nostack));
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod arch {
    use core::arch::asm;
    use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

    /// Whether to turn DIT off afterwards.
    pub type Saved = bool;

    const DIT: u8 = 1;
    const SB: u8 = 2;
    const KNOWN: u8 = 4;

    fn features() -> u8 {
        static FOUND: AtomicU8 = AtomicU8::new(0);
        let mut f = FOUND.load(Relaxed);
        if f == 0 {
            let built = cfg!(target_feature = "dit") as u8 * DIT | cfg!(target_feature = "sb") as u8 * SB;
            f = KNOWN | built | ask_system();
            FOUND.store(f, Relaxed);
        }
        f
    }

    #[cfg(any(target_os = "linux", target_os = "android"))]
    fn ask_system() -> u8 {
        unsafe extern "C" {
            safe fn getauxval(kind: core::ffi::c_ulong) -> core::ffi::c_ulong;
        }
        let caps = getauxval(16); // AT_HWCAP
        (caps >> 24 & 1) as u8 * DIT | (caps >> 29 & 1) as u8 * SB
    }

    #[cfg(target_vendor = "apple")]
    fn ask_system() -> u8 {
        use core::ffi::{CStr, c_char, c_int, c_void};
        unsafe extern "C" {
            fn sysctlbyname(name: *const c_char, old: *mut c_void, len: *mut usize, new: *mut c_void, n: usize) -> c_int;
        }
        let has = |name: &CStr| {
            let (mut value, mut len) = (0u32, 4usize);
            // SAFETY: the system writes at most `len` bytes to `value`.
            let rc = unsafe { sysctlbyname(name.as_ptr(), (&raw mut value).cast(), &mut len, core::ptr::null_mut(), 0) };
            (rc == 0 && value != 0) as u8
        };
        has(c"hw.optional.arm.FEAT_DIT") * DIT | has(c"hw.optional.arm.FEAT_SB") * SB
    }

    /// Other systems: only what the build's target features promise.
    #[cfg(not(any(target_os = "linux", target_os = "android", target_vendor = "apple")))]
    fn ask_system() -> u8 {
        0
    }

    /// Later instructions do not run, even speculatively, before earlier ones are complete.
    fn barrier() {
        // SAFETY: SB (given by its encoding) is used only where it exists.
        unsafe {
            if features() & SB != 0 {
                asm!(".inst 0xd50330ff", options(nostack, preserves_flags));
            } else {
                asm!("dsb nsh", "isb sy", options(nostack, preserves_flags));
            }
        }
    }

    pub fn dit_is_on() -> bool {
        if features() & DIT == 0 {
            return false;
        }
        let x: u64;
        // SAFETY: the DIT register exists.
        unsafe { asm!("mrs {}, s3_3_c4_c2_5", out(reg) x, options(nomem, nostack, preserves_flags)) };
        x >> 24 & 1 == 1
    }

    pub fn gains_by_ssbd() -> bool {
        true
    }

    /// Turns DIT on. Returns whether to turn it off afterwards.
    #[inline(never)]
    pub fn enter() -> bool {
        if features() & DIT == 0 || dit_is_on() {
            return false;
        }
        // SAFETY: MSR DIT, #1, and DIT exists.
        unsafe { asm!(".inst 0xd503415f", options(nostack, preserves_flags)) };
        barrier();
        true
    }

    #[inline(never)]
    pub fn registers() {
        // SAFETY: only registers declared as clobbered are written. Systems other than Linux reserve x18.
        unsafe {
            #[cfg(target_os = "linux")]
            asm!("mov x18, xzr", out("x18") _, options(nomem, nostack, preserves_flags));
            asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
                "movi v\\r\\().16b, #0", ".endr",
                ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17", "mov x\\r, xzr", ".endr",
                out("v8") _, out("v9") _, out("v10") _, out("v11") _, out("v12") _, out("v13") _, out("v14") _,
                out("v15") _, clobber_abi("C"), options(nomem, nostack, preserves_flags));
        }
    }

    #[inline(never)]
    pub fn leave(turn_off: bool) {
        if turn_off {
            barrier();
            // SAFETY: MSR DIT, #0; `enter` found that DIT exists.
            unsafe { asm!(".inst 0xd503405f", options(nostack, preserves_flags)) };
        }
    }
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
mod arch {
    pub type Saved = bool;
    pub fn dit_is_on() -> bool {
        false
    }
    pub fn gains_by_ssbd() -> bool {
        false
    }
    pub fn enter() -> bool {
        false
    }
    pub fn registers() {}
    pub fn leave(_: bool) {}
}
