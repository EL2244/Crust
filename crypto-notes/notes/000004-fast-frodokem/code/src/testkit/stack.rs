//! A stack of a test's own, so that it can read what a function leaves there.

use std::vec;
use std::vec::Vec;

/// Whether this build has debug assertions off, taken here as a sign that the optimizer ran.
#[cfg(target_arch = "x86_64")]
pub(crate) fn optimized() -> bool {
    !cfg!(debug_assertions)
}

#[inline(always)]
pub(crate) fn current_stack_pointer() -> usize {
    let sp: usize;
    // SAFETY: reads a register.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!("mov {}, rsp", out(reg) sp, options(nomem, nostack, preserves_flags));
    }
    // SAFETY: reads a register.
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("mov {}, sp", out(reg) sp, options(nomem, nostack, preserves_flags));
    }
    sp
}

/// Memory that a function runs on as its stack, so that a test can read what it leaves.
pub(crate) struct PrivateStack(Vec<u8>);

impl PrivateStack {
    pub(crate) fn new(len: usize) -> Self {
        Self(vec![0; len])
    }

    pub(crate) fn fill(&mut self, byte: u8) {
        self.0.fill(byte);
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        &self.0
    }

    pub(crate) fn base(&self) -> usize {
        self.0.as_ptr() as usize
    }

    pub(crate) fn top(&self) -> usize {
        self.base() + self.0.len()
    }

    /// Calls `f(arg)` with the stack pointer at the top of this memory.
    ///
    /// # Safety
    ///
    /// This memory must be large enough for the frames of `f`.
    pub(crate) unsafe fn run<T>(&mut self, f: extern "C" fn(*mut T), arg: *mut T) {
        let top = self.top();
        // SAFETY: the caller vouches for the room.
        unsafe { self.run_from(top, f, arg) };
    }

    /// Calls `f(arg)` with the stack pointer at `top`, rounded down to a multiple of 16.
    ///
    /// # Safety
    ///
    /// `top` must be inside this memory, with enough below it for the frames of `f`.
    pub(crate) unsafe fn run_from<T>(&mut self, top: usize, f: extern "C" fn(*mut T), arg: *mut T) {
        let top = top & !15;
        // SAFETY: the caller vouches that `top` is inside this memory with room below it for the
        // frames of `f`; `top` is 16-byte aligned as the call needs. r12 is callee-saved, so it
        // keeps our stack pointer across the call, and `clobber_abi` covers the other registers.
        #[cfg(target_arch = "x86_64")]
        unsafe {
            core::arch::asm!(
                "mov r12, rsp",
                "mov rsp, {top}",
                "call {f}",
                "mov rsp, r12",
                top = in(reg) top,
                f = in(reg) f,
                in("rdi") arg,
                out("r12") _,
                clobber_abi("C"),
            );
        }
        // SAFETY: the caller vouches that `top` is inside this memory with room below it for the
        // frames of `f`; `top` is 16-byte aligned as the call needs. x20 is callee-saved, so it
        // keeps our stack pointer across the call, and `clobber_abi` covers the other registers.
        #[cfg(target_arch = "aarch64")]
        unsafe {
            core::arch::asm!(
                "mov x20, sp",
                "mov sp, {top}",
                "blr {f}",
                "mov sp, x20",
                top = in(reg) top,
                f = in(reg) f,
                in("x0") arg,
                out("x20") _,
                clobber_abi("C"),
            );
        }
    }
}
