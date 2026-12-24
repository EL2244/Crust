//! Scrubbing the dead stack frame an assembly routine leaves behind, and clearing registers.
//!
//! A routine leaves its stack frame as it was when it returns, with whatever secret-derived
//! words it parked there. This crate zero-fills that region after such a call, and the
//! FrodoKEM operations use [`below_stack_pointer`] to clear the Rust frames of a whole
//! operation (`SECRET_OP_SCRUB_DEPTH`).
//!
//! The scrub is an inline-assembly block, expanded through `#[inline(always)]` functions into
//! the frame that called the routine, so that the stack pointer it reads is that frame's and
//! the routine's dead frame lies below it. It stores below the stack pointer, which it may do
//! because it does not claim `nostack`: the compiler then keeps nothing live there. A routine's
//! depth is its worst-case frame measured from the caller's stack pointer at the `call`/`bl`.
//!
//! A routine also returns with secrets in the vector registers it used, and the C library's
//! `memcpy`/`memset` may work in ymm/zmm16-31 on AVX-512 hardware. So every public operation
//! that handles secret material ends, after its result is in place and its locals are wiped,
//! with [`scratch_registers`] and [`vector_registers`]; the policy point is
//! `secret::Operation`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Scrub depths are multiples of this (one store pair / vector store).
pub(crate) const GRANULE: usize = 16;

/// The distance between the stores of the probe that [`below_stack_pointer`] makes before a deep
/// scrub: no more than the smallest page of a supported target, so that no guard page is stepped
/// over.
const PROBE_STEP: usize = 4096;

/// Overwrites the `DEPTH` bytes of stack immediately below the current stack
/// pointer with zeros. `DEPTH` is a multiple of [`GRANULE`]; zero is a no-op.
///
/// Must be expanded into the function that called the routine, after the call, so every function
/// between the two is `#[inline(always)]`: the routine's frame was then directly below the
/// current stack pointer. Memory there is dead.
///
/// A scrub deeper than `PROBE_STEP` first zeroes a byte every `PROBE_STEP` bytes
/// on the way down: the scrub stores from its low end upward, and on a thread
/// with less than `DEPTH` bytes of stack left its first store would otherwise
/// land beyond the guard page. The probe faults on that page instead. A stack
/// without a guard page has no such fault, and what lies below it is zeroed.
#[inline(always)]
pub(crate) fn below_stack_pointer<const DEPTH: usize>() {
    const { assert!(DEPTH.is_multiple_of(GRANULE)) };
    if DEPTH == 0 {
        return;
    }
    if DEPTH > PROBE_STEP {
        imp::probe_below_sp(DEPTH / PROBE_STEP);
    }
    imp::zero_below_sp(DEPTH);
}

/// Rounds a worst-case frame depth up to a scrub depth.
pub(crate) const fn depth(bytes: usize) -> usize {
    bytes.next_multiple_of(GRANULE)
}

/// The scrub depth for a routine whose theorems let it use `bytes` bytes below the stack pointer
/// at its entry. On x86_64 that is after `call` pushed the return address, so the dead region
/// reaches 8 bytes further from the caller's stack pointer; on aarch64 `bl` pushes nothing.
pub(crate) const fn frame_depth(bytes: usize) -> usize {
    #[cfg(target_arch = "x86_64")]
    const LINK: usize = 8;
    #[cfg(target_arch = "aarch64")]
    const LINK: usize = 0;
    depth(bytes + LINK)
}

/// Zeroes every vector register. On x86_64: xmm0-15 and, through them, all of ymm/zmm0-15 (a
/// VEX-encoded 128-bit write clears the register to its full width), plus zmm16-31 and k0-7
/// where the hardware has them. That is decided by
/// [`ExtendedVectorFile`](crate::cpu::x86_64::ExtendedVectorFile), the probed hardware and not
/// the dispatch override, because the C library uses that bank whether or not this crate does.
/// On aarch64: v0-v31 (an AdvSIMD write also zeroes the rest of the SVE `z` register).
#[inline(always)]
pub(crate) fn vector_registers() {
    imp::zero_vector_registers();
    #[cfg(all(target_arch = "x86_64", not(kani)))]
    if let Some(t) = crate::cpu::x86_64::ExtendedVectorFile::get() {
        imp::zero_extended_vector_registers(t);
    }
}

/// Zeroes the general registers that a call may leave changed (`rax`, `rcx`, `rdx`, `rsi`, `rdi`
/// and `r8`-`r11`; `x0`-`x18`), and sets the flags to a fixed value: compiled code does not
/// overwrite a register it has no use for, and a variadic call or a signal then stores it.
#[inline(always)]
pub(crate) fn scratch_registers() {
    imp::zero_scratch_registers();
}

/// A pending [`below_stack_pointer`], for an entry point that must scrub however it ends:
/// the drop scrubs. Bind it after the [`Operation`](crate::secret::Operation) and before the first
/// secret.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use = "bind the guard to a named local, because dropping it scrubs at once"]
pub(crate) struct PendingScrub<const DEPTH: usize>;

// Trusted by the Verus proofs, which do not read it: nothing is claimed of it.
#[cfg_attr(verus_keep_ghost, verus_verify(external))]
impl<const DEPTH: usize> Drop for PendingScrub<DEPTH> {
    #[inline(always)]
    fn drop(&mut self) {
        below_stack_pointer::<DEPTH>();
    }
}

#[cfg(all(target_arch = "x86_64", not(kani)))]
mod imp {
    /// Zeroes one byte at `rsp - PROBE_STEP * k` for `k` from 1 to `steps`, in that order. `steps`
    /// is not 0.
    #[inline(always)]
    pub(super) fn probe_below_sp(steps: usize) {
        // SAFETY: stores only below the stack pointer, to bytes of the region that the fill is
        // about to zero. The steps start at the stack pointer and are no longer than a page, so
        // each store is to this thread's stack or faults on its guard page. Clobbers only the
        // declared scratch registers and flags.
        unsafe {
            core::arch::asm!(
                "mov {p}, rsp",
                "2:",
                "sub {p}, {step}",
                "mov byte ptr [{p}], 0",
                "dec {n}",
                "jnz 2b",
                step = const super::PROBE_STEP,
                n = inout(reg) steps => _,
                p = out(reg) _,
            );
        }
    }

    /// Not `nomem`, for the reason given at [`zero_vector_registers`].
    #[inline(always)]
    pub(super) fn zero_scratch_registers() {
        // SAFETY: register-only; every register written is declared clobbered.
        unsafe {
            core::arch::asm!(
                "xor eax, eax", "xor ecx, ecx", "xor edx, edx", "xor esi, esi", "xor edi, edi",
                "xor r8d, r8d", "xor r9d, r9d", "xor r10d, r10d", "xor r11d, r11d",
                out("rax") _, out("rcx") _, out("rdx") _, out("rsi") _, out("rdi") _,
                out("r8") _, out("r9") _, out("r10") _, out("r11") _,
                options(nostack),
            );
        }
    }

    /// 16-byte stores from `rsp - depth` up to `rsp`: `depth mod 64` bytes, then 64 bytes per
    /// iteration. VEX-encoded 128-bit stores leave the AVX upper state clean.
    #[inline(always)]
    pub(super) fn zero_below_sp(depth: usize) {
        // SAFETY: writes only to [rsp - depth, rsp), which is below the stack
        // pointer and therefore not live: the block does not declare
        // `nostack`, so the compiler keeps no red-zone data across it. The
        // head loop advances `p` from `rsp - depth` by `depth mod 64`, after
        // which `rsp - p` is a multiple of 64 and the 64-byte loop ends
        // exactly at `rsp` (either loop is skipped when its count is zero).
        // The region is this thread's stack: for the scrub of a frame, the
        // routine ran in it a moment ago (a few KiB at most; the stack cannot
        // have shrunk). An entry point's whole-operation fill may be deeper
        // than the operation went: `below_stack_pointer` has just probed
        // down to within `PROBE_STEP` of its low end, so the first store is
        // to that stack or faults on its guard page. Reads nothing; clobbers
        // only the declared scratch registers and flags.
        unsafe {
            core::arch::asm!(
                "vpxor {zero}, {zero}, {zero}",
                "mov {p}, rsp",
                "sub {p}, {depth}",
                "test {head}, {head}",
                "jz 3f",
                "2:",
                "vmovdqu xmmword ptr [{p}], {zero}",
                "add {p}, 16",
                "sub {head}, 16",
                "jnz 2b",
                "3:",
                "cmp {p}, rsp",
                "jnb 5f",
                "4:",
                "vmovdqu xmmword ptr [{p}], {zero}",
                "vmovdqu xmmword ptr [{p} + 16], {zero}",
                "vmovdqu xmmword ptr [{p} + 32], {zero}",
                "vmovdqu xmmword ptr [{p} + 48], {zero}",
                "add {p}, 64",
                "cmp {p}, rsp",
                "jb 4b",
                "5:",
                depth = in(reg) depth,
                head = inout(reg) depth % 64 => _,
                p = out(reg) _,
                zero = out(xmm_reg) _,
            );
        }
    }

    /// VEX.128 zeroes bits 128 and up of the destination as well, and does not dirty the AVX
    /// upper state.
    ///
    /// Not `nomem`, so that the compiler must keep the clear after the operation's result
    /// stores and buffer wipes.
    #[inline(always)]
    pub(super) fn zero_vector_registers() {
        // SAFETY: register-only: accesses no memory (the missing `nomem` only
        // withholds that fact from the optimizer), no flags, no stack; every
        // register written is declared clobbered.
        unsafe {
            core::arch::asm!(
                "vpxor xmm0, xmm0, xmm0",
                "vpxor xmm1, xmm1, xmm1",
                "vpxor xmm2, xmm2, xmm2",
                "vpxor xmm3, xmm3, xmm3",
                "vpxor xmm4, xmm4, xmm4",
                "vpxor xmm5, xmm5, xmm5",
                "vpxor xmm6, xmm6, xmm6",
                "vpxor xmm7, xmm7, xmm7",
                "vpxor xmm8, xmm8, xmm8",
                "vpxor xmm9, xmm9, xmm9",
                "vpxor xmm10, xmm10, xmm10",
                "vpxor xmm11, xmm11, xmm11",
                "vpxor xmm12, xmm12, xmm12",
                "vpxor xmm13, xmm13, xmm13",
                "vpxor xmm14, xmm14, xmm14",
                "vpxor xmm15, xmm15, xmm15",
                out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _,
                out("xmm4") _, out("xmm5") _, out("xmm6") _, out("xmm7") _,
                out("xmm8") _, out("xmm9") _, out("xmm10") _, out("xmm11") _,
                out("xmm12") _, out("xmm13") _, out("xmm14") _, out("xmm15") _,
                options(nostack, preserves_flags),
            );
        }
    }

    /// An EVEX.256 write zeroes the destination through bit 511, so this clears zmm16-31 without
    /// a 512-bit operation, which lowers the clock on some processors. A 16-bit mask write
    /// zeroes the mask register's upper bits too. Masks can hold the results of comparisons and,
    /// from the C library's tail copies, the shape of a length.
    /// Not `nomem`, for the reason given at [`zero_vector_registers`].
    #[inline(always)]
    pub(super) fn zero_extended_vector_registers(_evex: crate::cpu::x86_64::ExtendedVectorFile) {
        // SAFETY: the token witnesses AVX512F with OS-enabled opmask/ZMM
        // state and AVX512VL on the running hardware, so the EVEX.256 and
        // mask-register encodings execute; register-only: accesses no
        // memory, flags or stack; zmm16-31 and k0-7 take no part in the AVX
        // upper-state tracking, so no VZEROUPPER is owed afterwards; every
        // register written is declared clobbered.
        unsafe {
            core::arch::asm!(
                "kxorw k0, k0, k0",
                "kxorw k1, k1, k1",
                "kxorw k2, k2, k2",
                "kxorw k3, k3, k3",
                "kxorw k4, k4, k4",
                "kxorw k5, k5, k5",
                "kxorw k6, k6, k6",
                "kxorw k7, k7, k7",
                out("k0") _, out("k1") _, out("k2") _, out("k3") _,
                out("k4") _, out("k5") _, out("k6") _, out("k7") _,
                options(nostack, preserves_flags),
            );
            core::arch::asm!(
                "vpxord ymm16, ymm16, ymm16",
                "vpxord ymm17, ymm17, ymm17",
                "vpxord ymm18, ymm18, ymm18",
                "vpxord ymm19, ymm19, ymm19",
                "vpxord ymm20, ymm20, ymm20",
                "vpxord ymm21, ymm21, ymm21",
                "vpxord ymm22, ymm22, ymm22",
                "vpxord ymm23, ymm23, ymm23",
                "vpxord ymm24, ymm24, ymm24",
                "vpxord ymm25, ymm25, ymm25",
                "vpxord ymm26, ymm26, ymm26",
                "vpxord ymm27, ymm27, ymm27",
                "vpxord ymm28, ymm28, ymm28",
                "vpxord ymm29, ymm29, ymm29",
                "vpxord ymm30, ymm30, ymm30",
                "vpxord ymm31, ymm31, ymm31",
                out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
                out("zmm20") _, out("zmm21") _, out("zmm22") _, out("zmm23") _,
                out("zmm24") _, out("zmm25") _, out("zmm26") _, out("zmm27") _,
                out("zmm28") _, out("zmm29") _, out("zmm30") _, out("zmm31") _,
                options(nostack, preserves_flags),
            );
        }
    }
}

#[cfg(all(target_arch = "aarch64", not(kani)))]
mod imp {
    /// Zeroes one byte at `sp - PROBE_STEP * k` for `k` from 1 to `steps`, in that order. `steps` is
    /// not 0.
    #[inline(always)]
    pub(super) fn probe_below_sp(steps: usize) {
        // SAFETY: as for x86_64.
        unsafe {
            core::arch::asm!(
                "mov {p}, sp",
                "2:",
                "sub {p}, {p}, #{step}",
                "strb wzr, [{p}]",
                "subs {n}, {n}, #1",
                "b.ne 2b",
                step = const super::PROBE_STEP,
                n = inout(reg) steps => _,
                p = out(reg) _,
            );
        }
    }

    /// Not `nomem`, as on x86_64.
    #[inline(always)]
    pub(super) fn zero_scratch_registers() {
        // SAFETY: register-only; every register written is declared clobbered.
        unsafe {
            core::arch::asm!(
                "mov x0, #0", "mov x1, #0", "mov x2, #0", "mov x3, #0", "mov x4, #0", "mov x5, #0",
                "mov x6, #0", "mov x7, #0", "mov x8, #0", "mov x9, #0", "mov x10, #0", "mov x11, #0",
                "mov x12, #0", "mov x13, #0", "mov x14, #0", "mov x15, #0", "mov x16, #0", "mov x17, #0",
                "cmp xzr, xzr",
                out("x0") _, out("x1") _, out("x2") _, out("x3") _, out("x4") _, out("x5") _,
                out("x6") _, out("x7") _, out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                out("x12") _, out("x13") _, out("x14") _, out("x15") _, out("x16") _, out("x17") _,
                options(nostack),
            );
            core::arch::asm!("mov x18, #0", out("x18") _, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub(super) fn zero_below_sp(depth: usize) {
        // SAFETY: as for x86_64: stores only to [sp - depth, sp); `sp` itself is only
        // read (copied to a scratch register), never moved; clobbers only the
        // declared scratch registers and flags.
        unsafe {
            core::arch::asm!(
                "mov {top}, sp",
                "sub {p}, {top}, {depth}",
                "2:",
                "stp xzr, xzr, [{p}], #16",
                "cmp {p}, {top}",
                "b.lo 2b",
                depth = in(reg) depth,
                p = out(reg) _,
                top = out(reg) _,
            );
        }
    }

    /// Not `nomem`, as on x86_64.
    #[inline(always)]
    pub(super) fn zero_vector_registers() {
        // SAFETY: NEON is mandatory on every supported aarch64 target;
        // register-only (accesses no memory), every written register
        // declared clobbered.
        unsafe {
            core::arch::asm!(
                "movi v0.16b, #0", "movi v1.16b, #0", "movi v2.16b, #0", "movi v3.16b, #0",
                "movi v4.16b, #0", "movi v5.16b, #0", "movi v6.16b, #0", "movi v7.16b, #0",
                "movi v8.16b, #0", "movi v9.16b, #0", "movi v10.16b, #0", "movi v11.16b, #0",
                "movi v12.16b, #0", "movi v13.16b, #0", "movi v14.16b, #0", "movi v15.16b, #0",
                "movi v16.16b, #0", "movi v17.16b, #0", "movi v18.16b, #0", "movi v19.16b, #0",
                "movi v20.16b, #0", "movi v21.16b, #0", "movi v22.16b, #0", "movi v23.16b, #0",
                "movi v24.16b, #0", "movi v25.16b, #0", "movi v26.16b, #0", "movi v27.16b, #0",
                "movi v28.16b, #0", "movi v29.16b, #0", "movi v30.16b, #0", "movi v31.16b, #0",
                out("v0") _, out("v1") _, out("v2") _, out("v3") _,
                out("v4") _, out("v5") _, out("v6") _, out("v7") _,
                out("v8") _, out("v9") _, out("v10") _, out("v11") _,
                out("v12") _, out("v13") _, out("v14") _, out("v15") _,
                out("v16") _, out("v17") _, out("v18") _, out("v19") _,
                out("v20") _, out("v21") _, out("v22") _, out("v23") _,
                out("v24") _, out("v25") _, out("v26") _, out("v27") _,
                out("v28") _, out("v29") _, out("v30") _, out("v31") _,
                options(nostack, preserves_flags),
            );
        }
    }
}

#[cfg(kani)]
mod imp {
    // Kani models neither inline assembly nor dead stack. The harnesses see the depth.
    pub(super) use crate::kernels::kani_model::cleared as zero_below_sp;

    pub(super) const fn probe_below_sp(_steps: usize) {}

    /// Registers are not modelled by Kani.
    pub(super) const fn zero_vector_registers() {}

    pub(super) const fn zero_scratch_registers() {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::child;
    use crate::testkit::guarded::{PROT_NONE, mprotect};

    /// Where the stack pointer was when one scrub ran.
    struct ExtentProbe {
        sp: usize,
    }

    extern "C" fn scrub_probe<const D: usize>(p: *mut ExtentProbe) {
        // SAFETY: `PrivateStack::run` passes a pointer to a live probe.
        let p = unsafe { &mut *p };
        below_stack_pointer::<D>();
        p.sp = crate::testkit::stack::current_stack_pointer();
    }

    const CANARY: u8 = 0x5c;

    fn check_extent<const D: usize>(stack: &mut crate::testkit::stack::PrivateStack) {
        let mut probe = ExtentProbe { sp: 0 };
        stack.fill(CANARY);
        // SAFETY: 64 KiB of stack for a probe with a trivial frame.
        unsafe { stack.run(scrub_probe::<D>, &mut probe) };
        let at = probe.sp - stack.base();
        assert!(at > D + 1 && probe.sp <= stack.top());
        let below = &stack.bytes()[at - D..at];
        assert!(
            below.iter().all(|&b| b == 0),
            "depth {D}: the {D} bytes below the stack pointer are not all zero: {below:02x?}"
        );
        assert_eq!(
            stack.bytes()[at - D - 1],
            CANARY,
            "depth {D}: the scrub wrote below its extent"
        );
    }

    /// Depths for every path of the store loop: head only, body only, both, and past the probe
    /// step.
    #[test]
    fn scrub_extent_is_exact() {
        let mut stack = crate::testkit::stack::PrivateStack::new(64 * 1024);
        check_extent::<16>(&mut stack);
        check_extent::<32>(&mut stack);
        check_extent::<48>(&mut stack);
        check_extent::<64>(&mut stack);
        check_extent::<80>(&mut stack);
        check_extent::<112>(&mut stack);
        check_extent::<128>(&mut stack);
        check_extent::<240>(&mut stack);
        check_extent::<880>(&mut stack);
        check_extent::<1072>(&mut stack);
        check_extent::<4096>(&mut stack);
        check_extent::<4112>(&mut stack);
        check_extent::<{ 12 * 1024 }>(&mut stack);
        check_extent::<{ 32 * 1024 }>(&mut stack);
    }

    /// Nothing is written below the guard page, whether it is less than a page below the stack
    /// pointer or near the scrub's far end.
    #[test]
    fn a_scrub_past_the_end_of_the_stack_faults_on_the_guard_page() {
        assert!(PROBE_STEP <= crate::testkit::guarded::page().min(4096), "a step can pass a page");
        for depth in GUARDED_DEPTHS {
            for guard in ["near", "far"] {
                let run = child::run_child(
                    concat!(module_path!(), "::child_scrubs_past_the_guard_page"),
                    &[(CASE, &std::format!("{depth} {guard}"))],
                );
                child::assert_child_passed(&run);
            }
        }
    }

    const CASE: &str = "FASTFRODO_SCRUB_CASE";
    const GUARDED_DEPTHS: [usize; 5] = [8 * 1024, 12 * 1024, 24 * 1024, 32 * 1024, 40 * 1024];

    static BELOW_THE_GUARD: std::sync::OnceLock<(usize, usize)> = std::sync::OnceLock::new();

    type Handler = extern "C" fn(core::ffi::c_int);

    /// `stack_t`.
    #[repr(C)]
    struct AltStack {
        sp: *mut core::ffi::c_void,
        flags: core::ffi::c_int,
        size: usize,
    }

    /// `struct sigaction`, as glibc and musl lay it out on 64-bit Linux.
    #[repr(C)]
    struct Action {
        handler: Handler,
        mask: [u64; 16],
        flags: core::ffi::c_int,
        restorer: usize,
    }

    unsafe extern "C" {
        fn sigaction(n: core::ffi::c_int, new: *const Action, old: *mut Action) -> core::ffi::c_int;
        fn sigaltstack(new: *const AltStack, old: *mut AltStack) -> core::ffi::c_int;
        fn sysconf(name: core::ffi::c_int) -> core::ffi::c_long;
        fn _exit(status: core::ffi::c_int) -> !;
    }

    /// Runs on the alternate stack: the one that faulted may have no room.
    extern "C" fn check_below_the_guard(_signal: core::ffi::c_int) {
        let (base, len) = *BELOW_THE_GUARD.get().expect("set before the fault");
        // SAFETY: the part of the private stack below its guard page, which the test filled.
        let below = unsafe { core::slice::from_raw_parts(base as *const u8, len) };
        let untouched = below.iter().all(|&b| b == CANARY);
        if untouched {
            child::child_done();
        }
        // SAFETY: ends the process.
        unsafe { _exit(i32::from(!untouched)) };
    }

    #[test]
    #[ignore = "a child of a_scrub_past_the_end_of_the_stack_faults_on_the_guard_page"]
    fn child_scrubs_past_the_guard_page() {
        const SIGSEGV: core::ffi::c_int = 11;
        const SA_ONSTACK: core::ffi::c_int = 0x0800_0000;
        const SC_PAGESIZE: core::ffi::c_int = 30;
        /// What the probe's frame takes, and more.
        const FRAME: usize = 1024;
        if !child::is_child() {
            return;
        }
        let case = std::env::var(CASE).expect("the case");
        let (depth, guard_at) = case.split_once(' ').expect("a depth and a place");
        let depth: usize = depth.parse().expect("a depth");
        // SAFETY: reads a constant of the system.
        let page = usize::try_from(unsafe { sysconf(SC_PAGESIZE) }).expect("a page size");
        if depth < 2 * page {
            // The scrub's first store cannot be below a guard page that it reaches.
            child::note_unexercised("pages of 4 KiB", "a scrub that steps over its guard page");
            child::child_done();
            return;
        }
        let mut stack = crate::testkit::stack::PrivateStack::new(depth + 8 * page);
        stack.fill(CANARY);
        // The stack above the guard page: less than a page, or all that leaves the far end of the
        // scrub, half a page of it, below the guard.
        let room = if guard_at == "near" { page / 2 } else { depth - page - page / 2 };
        let guard = (stack.top() - room - 2 * page) & !(page - 1);
        let top = guard + page + room.max(FRAME);
        BELOW_THE_GUARD
            .set((stack.base(), guard - stack.base()))
            .expect("set once");
        let mut alternate = std::vec![0u64; 8192];
        let on = AltStack {
            sp: alternate.as_mut_ptr().cast(),
            flags: 0,
            size: size_of_val(&alternate[..]),
        };
        let action = Action {
            handler: check_below_the_guard,
            mask: [0; 16],
            flags: SA_ONSTACK,
            restorer: 0,
        };
        // SAFETY: the guard is inside the memory of `stack`, with room above it for the frame of the
        // probe, and the process ends in the handler, on its own stack, or in the abort below.
        unsafe {
            assert_eq!(mprotect(guard as *mut _, page, PROT_NONE), 0);
            assert_eq!(sigaltstack(&raw const on, core::ptr::null_mut()), 0);
            assert_eq!(sigaction(SIGSEGV, &raw const action, core::ptr::null_mut()), 0);
            let mut probe = ExtentProbe { sp: 0 };
            let scrub = match depth {
                8192 => scrub_probe::<8192>,
                12288 => scrub_probe::<12288>,
                24576 => scrub_probe::<24576>,
                32768 => scrub_probe::<32768>,
                40960 => scrub_probe::<40960>,
                _ => unreachable!("no probe of depth {depth}"),
            };
            stack.run_from(top, scrub, &mut probe);
        }
        std::eprintln!("the scrub did not fault");
        std::process::abort();
    }

    #[test]
    fn register_clears_preserve_live_values() {
        // Floating-point values live in the vector registers being cleared;
        // exact powers of two, so the products are exact too.
        let v: [f64; 4] = std::hint::black_box([1.5, -2.25, 3.0, 0.375]);
        let w = [v[0] * 2.0, v[1] * 2.0, v[2] * 2.0, v[3] * 0.5];
        vector_registers();
        vector_registers();
        assert_eq!(
            std::hint::black_box(w).map(f64::to_bits),
            [3.0, -4.5, 6.0, 0.1875f64].map(f64::to_bits)
        );
        assert_eq!(
            v.map(f64::to_bits),
            [1.5, -2.25, 3.0, 0.375f64].map(f64::to_bits)
        );
    }

    /// Ones in every vector register, then `clear`, then the registers: 64 bytes each with AVX-512,
    /// 32 of the first sixteen without, and 16 on aarch64.
    #[inline(always)]
    fn vectors_after(clear: impl FnOnce()) -> [u64; 256] {
        let mut seen = std::hint::black_box([0u64; 256]);
        macro_rules! around {
            ($range:literal, $plant:literal, $store:literal $(, $kept:tt)*) => {
                // SAFETY: the first block writes declared registers, the second 2,048 bytes of `seen`
                // at most, and the caller of the macro checks the features.
                unsafe {
                    core::arch::asm!($range, $plant, ".endr", $(out($kept) _,)* clobber_abi("C"));
                    clear();
                    core::arch::asm!($range, $store, ".endr", in(reg) seen.as_mut_ptr());
                }
            };
        }
        #[cfg(target_arch = "x86_64")]
        if crate::cpu::x86_64::ExtendedVectorFile::get().is_some() {
            around!(
                ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
                "vpternlogd zmm\\n, zmm\\n, zmm\\n, 0xff",
                "vmovdqu64 [{} + 64 * \\n], zmm\\n"
            );
        } else {
            around!(
                ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15",
                "vpcmpeqd ymm\\n, ymm\\n, ymm\\n",
                "vmovdqu [{} + 32 * \\n], ymm\\n"
            );
        }
        #[cfg(target_arch = "aarch64")]
        around!(
            ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
            "movi v\\n\\().16b, #255",
            "str q\\n, [{}, #(16 * \\n)]",
            "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15"
        );
        seen
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "unoptimized code writes a register between the blocks")]
    fn every_vector_register_is_cleared() {
        assert_eq!(vectors_after(|| ())[..64], [u64::MAX; 64], "control");
        assert_eq!(vectors_after(vector_registers), [0; 256]);
    }

    /// The flags after the clear are those of a comparison of equal values.
    #[test]
    fn the_flags_are_fixed() {
        let flags: u64;
        // SAFETY: the blocks write the flags and a declared register, and on x86-64 the stack.
        unsafe {
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!("push 0x881", "popfq");
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!("mov {0}, #0x90000000", "msr nzcv, {0}", out(reg) _);
            scratch_registers();
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!("pushfq", "pop {}", out(reg) flags);
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!("mrs {}, nzcv", out(reg) flags);
        }
        let (mask, equal) = if cfg!(target_arch = "x86_64") { (0x8c5, 0x44) } else { (!0, 0x6000_0000) };
        assert_eq!(flags & mask, equal);
    }

    /// A 64-bit pattern planted in each mask register is gone after the clear, and all 64 bits of
    /// every mask read zero. The 64-bit mask moves need AVX512BW.
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn register_clear_reaches_the_opmask_registers() {
        const PATTERN: u64 = 0xa5c3_5a3c_0ff0_1248;
        // std's detection decides, so that a wrong register-file predicate fails here and does
        // not skip the test.
        if !std::arch::is_x86_feature_detected!("avx512f")
            || !std::arch::is_x86_feature_detected!("avx512vl")
            || !std::arch::is_x86_feature_detected!("avx512bw")
        {
            std::eprintln!("no AVX-512 BW state on this CPU: opmask clear not exercised");
            return;
        }
        assert!(crate::cpu::x86_64::ExtendedVectorFile::get().is_some());
        let read = || -> [u64; 8] {
            let mut k = [0u64; 8];
            // SAFETY: AVX512BW checked above (kmovq); reads the eight mask
            // registers into general registers, touches no memory but `k`.
            unsafe {
                core::arch::asm!(
                    "kmovq {0}, k0", "kmovq {1}, k1", "kmovq {2}, k2", "kmovq {3}, k3",
                    "kmovq {4}, k4", "kmovq {5}, k5", "kmovq {6}, k6", "kmovq {7}, k7",
                    out(reg) k[0], out(reg) k[1], out(reg) k[2], out(reg) k[3],
                    out(reg) k[4], out(reg) k[5], out(reg) k[6], out(reg) k[7],
                    options(nostack, preserves_flags, nomem),
                );
            }
            k
        };
        let plant = || {
            // SAFETY: AVX512BW checked above; writes the mask registers only.
            unsafe {
                core::arch::asm!(
                    ".irp n, 0,1,2,3,4,5,6,7", "kmovq k\\n, {p}", ".endr",
                    p = in(reg) PATTERN,
                    out("k0") _, out("k1") _, out("k2") _, out("k3") _,
                    out("k4") _, out("k5") _, out("k6") _, out("k7") _,
                    options(nostack, preserves_flags, nomem),
                );
            }
        };
        plant();
        let before = read();
        assert!(
            before == [PATTERN; 8],
            "control: the planted masks were not read back: {before:x?}"
        );
        plant();
        vector_registers();
        let after = read();
        assert_eq!(after, [0u64; 8], "an opmask register survived the clear");
    }

    #[test]
    fn depth_rounds_up_to_the_granule() {
        assert_eq!(depth(0), 0);
        assert_eq!(depth(1), GRANULE);
        assert_eq!(depth(952), 960);
        assert_eq!(depth(160), 160);
    }
}
