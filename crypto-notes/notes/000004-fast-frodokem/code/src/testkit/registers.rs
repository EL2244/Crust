//! The general registers that a call may clobber, zeroed before one call and read back after it.

#[cfg(target_arch = "x86_64")]
pub(crate) const NAMES: [&str; 9] = ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"];
#[cfg(target_arch = "aarch64")]
pub(crate) const NAMES: [&str; ARM] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17",
    "x18",
];
#[cfg(target_arch = "aarch64")]
const ARM: usize = 19;

/// The word that [`plant`] writes.
pub(crate) const PLANTED: u64 = 0x5a5a;

/// The registers of [`NAMES`] as `f(call)` returns them.
pub(crate) fn after<T>(f: extern "C" fn(&mut T), call: &mut T) -> [u64; NAMES.len()] {
    let mut seen = [0u64; 19];
    // SAFETY: calls `f` under the C ABI on an aligned stack (the block does not claim
    // `nostack`); r12 and r13 are callee-saved; the stores stay inside `seen`.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!(
            "xor eax, eax", "xor ecx, ecx", "xor edx, edx", "xor esi, esi",
            "xor r8d, r8d", "xor r9d, r9d", "xor r10d, r10d", "xor r11d, r11d",
            "call r13",
            "mov [r12], rax", "mov [r12 + 8], rcx", "mov [r12 + 16], rdx",
            "mov [r12 + 24], rsi", "mov [r12 + 32], rdi", "mov [r12 + 40], r8",
            "mov [r12 + 48], r9", "mov [r12 + 56], r10", "mov [r12 + 64], r11",
            in("rdi") call,
            in("r12") seen.as_mut_ptr(),
            in("r13") f,
            clobber_abi("C"),
        );
    }
    // SAFETY: as for x86_64, with x20 and x21 callee-saved.
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!(
            "mov x1, xzr", "mov x2, xzr", "mov x3, xzr", "mov x4, xzr", "mov x5, xzr",
            "mov x6, xzr", "mov x7, xzr", "mov x8, xzr", "mov x9, xzr", "mov x10, xzr",
            "mov x11, xzr", "mov x12, xzr", "mov x13, xzr", "mov x14, xzr", "mov x15, xzr",
            "mov x16, xzr", "mov x17, xzr",
            "blr x21",
            "stp x0, x1, [x20]", "stp x2, x3, [x20, #16]", "stp x4, x5, [x20, #32]",
            "stp x6, x7, [x20, #48]", "stp x8, x9, [x20, #64]", "stp x10, x11, [x20, #80]",
            "stp x12, x13, [x20, #96]", "stp x14, x15, [x20, #112]", "stp x16, x17, [x20, #128]",
            "str x18, [x20, #144]",
            in("x0") call,
            in("x20") seen.as_mut_ptr(),
            in("x21") f,
            clobber_abi("C"),
        );
    }
    core::array::from_fn(|r| seen[r])
}

/// Writes [`PLANTED`] to each register of [`NAMES`].
#[inline(always)]
pub(crate) fn plant() {
    // SAFETY: register-only; every register written is declared clobbered.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!(
            ".irp r, rax, rcx, rdx, rsi, rdi, r8, r9, r10, r11", "mov \\r, {w}", ".endr",
            w = const PLANTED, clobber_abi("C"), options(nostack),
        );
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!(
            ".irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17",
            "mov x\\r, #{w}", ".endr",
            w = const PLANTED, clobber_abi("C"), options(nostack),
        );
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("mov x18, #{w}", w = const PLANTED, out("x18") _, options(nostack));
    }
}

/// The registers of [`NAMES`] as `call` leaves them.
#[cfg(target_arch = "aarch64")]
#[inline(never)]
pub(crate) fn general_after(mut call: &mut dyn FnMut()) -> [u64; ARM] {
    extern "C" fn enter(call: &mut &mut dyn FnMut()) {
        call();
    }
    after(enter, &mut call)
}

/// Calls the routine `f` with `args` in x0 to x7, on a stack of its own and with no other register
/// zero. Asserts that it returns x18 to x29, d8 to d15 and the stack pointer as it found them, and
/// writes no stack outside the `frame` bytes below the stack pointer.
///
/// # Safety
///
/// `args` meet the contract of `f`.
#[cfg(target_arch = "aarch64")]
pub(crate) unsafe fn assert_keeps_convention(name: &str, f: *const (), args: [u64; 8], frame: usize) {
    const CANARY: u128 = u128::from_le_bytes([0x5c; 16]);
    // 8 KiB below the stack pointer and 256 bytes above it, then two words of the block below.
    let mut stack = [CANARY; 512 + 16 + 1];
    let sp = &raw mut stack[512];
    let mut before: [u64; 21] = core::array::from_fn(|i| 0x0101_0101_0101_0101 * (i as u64 + 1));
    before[20] = sp as u64;
    let mut seen = before;
    // SAFETY: the block keeps x18, x19, x29 and the stack pointer and declares all else that it or
    // the routine may change. `sp` is aligned to 16, and the loads and stores stay inside `stack`
    // and `seen`.
    unsafe {
        core::arch::asm!(
            "stp x18, x19, [sp, #-32]!", "str x29, [sp, #16]",
            "mov x12, sp", "mov sp, x10", "stp x11, x12, [sp, #256]",
            "ldp x18, x19, [x11]", "ldp x20, x21, [x11, #16]", "ldp x22, x23, [x11, #32]",
            "ldp x24, x25, [x11, #48]", "ldp x26, x27, [x11, #64]", "ldp x28, x29, [x11, #80]",
            "ldp d8, d9, [x11, #96]", "ldp d10, d11, [x11, #112]",
            "ldp d12, d13, [x11, #128]", "ldp d14, d15, [x11, #144]",
            ".irp r, 8, 9, 10, 11, 12, 13, 14, 15", "mov v\\r\\().d[1], x19", ".endr",
            ".irp r, 0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31",
            "movi v\\r\\().16b, #(\\r + 64)", ".endr",
            ".irp r, 8, 10, 11, 12, 13, 14, 15, 16, 17", "mov x\\r, #(\\r + 64)", ".endr",
            "blr x9",
            "ldp x11, x12, [sp, #256]", "mov x10, sp", "mov sp, x12",
            "stp x18, x19, [x11]", "stp x20, x21, [x11, #16]", "stp x22, x23, [x11, #32]",
            "stp x24, x25, [x11, #48]", "stp x26, x27, [x11, #64]", "stp x28, x29, [x11, #80]",
            "stp d8, d9, [x11, #96]", "stp d10, d11, [x11, #112]",
            "stp d12, d13, [x11, #128]", "stp d14, d15, [x11, #144]", "str x10, [x11, #160]",
            "ldr x29, [sp, #16]", "ldp x18, x19, [sp], #32",
            in("x0") args[0], in("x1") args[1], in("x2") args[2], in("x3") args[3],
            in("x4") args[4], in("x5") args[5], in("x6") args[6], in("x7") args[7],
            in("x9") f, in("x10") sp, in("x11") seen.as_mut_ptr(),
            out("x20") _, out("x21") _, out("x22") _, out("x23") _, out("x24") _,
            out("x25") _, out("x26") _, out("x27") _, out("x28") _,
            out("v8") _, out("v9") _, out("v10") _, out("v11") _,
            out("v12") _, out("v13") _, out("v14") _, out("v15") _,
            clobber_abi("C"),
        );
    }
    assert_eq!(seen, before, "{name}");
    let mut outside = stack[..512 - frame / 16].iter().chain(&stack[512..528]);
    assert!(outside.all(|w| *w == CANARY), "{name}");
}
