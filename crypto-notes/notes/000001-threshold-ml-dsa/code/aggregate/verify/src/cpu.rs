//! The vector instructions that the kernels may use, read once from CPUID.
use core::arch::x86_64::*;
use core::sync::atomic::AtomicU8;
use core::sync::atomic::Ordering::Relaxed;

/// 0 before detection, then the level.
pub(crate) static LEVEL: AtomicU8 = AtomicU8::new(0);
/// The widest path that the processor allows: 3 for AVX-512, 2 for AVX2, each with VPCLMULQDQ, and 1
/// otherwise.
pub fn level() -> u8 {
    if !crate::clmul::hw() {
        return 1;
    }
    match LEVEL.load(Relaxed) {
        0 => {
            let l = detect();
            LEVEL.compare_exchange(0, l, Relaxed, Relaxed).err().unwrap_or(l)
        }
        l => l,
    }
}
/// The level that these words of CPUID and XCR0 allow.
#[doc(hidden)]
pub fn decide(max_leaf: u32, l1_ecx: u32, l7_ebx: u32, l7_ecx: u32, xcr0: u64) -> u8 {
    // Leaf 1: SSE3, PCLMULQDQ, SSSE3, SSE4.1, SSE4.2, OSXSAVE and AVX.
    const LEVEL2: u32 = 1 | 1 << 1 | 1 << 9 | 1 << 19 | 1 << 20 | 1 << 27 | 1 << 28;
    // FMA and F16C, which AVX-512 F implies. A virtual machine may mask one of them.
    const LEVEL3: u32 = 1 << 12 | 1 << 29;
    if l1_ecx & LEVEL2 != LEVEL2 {
        return 1;
    }
    if max_leaf < 7 {
        return 1;
    }
    let (ymm, zmm) = (xcr0 & 0x6 == 0x6, xcr0 & 0xe6 == 0xe6);
    let vpclmul = l7_ecx >> 10 & 1 == 1;
    let (avx2, f, bw, vl) =
        (l7_ebx >> 5 & 1 == 1, l7_ebx >> 16 & 1 == 1, l7_ebx >> 30 & 1 == 1, l7_ebx >> 31 & 1 == 1);
    if zmm && vpclmul && f && bw && vl && avx2 && l1_ecx & LEVEL3 == LEVEL3 {
        3
    } else if ymm && vpclmul && avx2 {
        2
    } else {
        1
    }
}
/// Reads each feature that the kernels enable or imply, and whether the system saves the vector registers.
pub(crate) fn detect() -> u8 {
    /// # Safety
    /// The processor must have XGETBV: CPUID leaf 1 must report XSAVE and OSXSAVE.
    #[target_feature(enable = "xsave")]
    unsafe fn xcr0() -> u64 {
        // SAFETY: called only after CPUID has reported XSAVE and OSXSAVE, which make XGETBV available.
        unsafe { _xgetbv(0) }
    }
    // SAFETY: CPUID exists on every x86_64 processor; leaf 7 is read only when leaf 0 reports it; XGETBV is
    // executed only when XSAVE and OSXSAVE say it may be.
    unsafe {
        let (max, l1) = (__cpuid(0).eax, __cpuid(1));
        if l1.ecx >> 27 & 1 == 0 || l1.ecx >> 26 & 1 == 0 {
            return 1;
        }
        let x = xcr0();
        let (b7, c7) = if max >= 7 {
            let l7 = __cpuid_count(7, 0);
            (l7.ebx, l7.ecx)
        } else {
            (0, 0)
        };
        decide(max, l1.ecx, b7, c7, x)
    }
}
/// Whether leaf 7 reports AVX-512 VBMI and GFNI.
#[doc(hidden)]
pub fn decide_bytes(l7_ecx: u32) -> bool {
    const BOTH: u32 = 1 << 1 | 1 << 8;
    l7_ecx & BOTH == BOTH
}
/// 0 before detection, 1 without the instructions on bytes, 2 with them.
pub(crate) static BYTES: AtomicU8 = AtomicU8::new(0);
/// Whether the processor has level 3 and the instructions on bytes.
pub(crate) fn bytes() -> bool {
    if level() != 3 {
        return false;
    }
    if BYTES.load(Relaxed) == 0 {
        // SAFETY: level 3 means that detect has run CPUID and found leaf 7.
        #[allow(unused_unsafe)]
        let c7 = unsafe { __cpuid_count(7, 0).ecx };
        let _ = BYTES.compare_exchange(0, 1 + u8::from(decide_bytes(c7)), Relaxed, Relaxed);
    }
    BYTES.load(Relaxed) == 2
}
/// The path for a whole term list: AVX-512 where it exists, and otherwise the portable one.
pub fn path() -> u8 {
    if level() == 3 { 3 } else { 1 }
}
