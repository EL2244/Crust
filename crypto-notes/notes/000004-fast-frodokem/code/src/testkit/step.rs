//! Single steps on x86-64: a call runs under the trap flag, and a function sees each instruction first.

use core::cell::Cell;
use core::ffi::{c_int, c_void};

/// Places in `gregs` of the `ucontext_t` of Linux.
pub(crate) const RBX: usize = 11;
pub(crate) const RDX: usize = 12;
pub(crate) const RAX: usize = 13;
pub(crate) const RCX: usize = 14;
pub(crate) const RIP: usize = 16;
pub(crate) const RFLAGS: usize = 17;
pub(crate) type Registers = [u64; 18];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Cpuid,
    Xgetbv,
    Lfence,
    Vldmxcsr,
    Other,
}

/// The instruction at `at` and, if it can be skipped, its length.
///
/// # Safety
///
/// An instruction begins at `at`.
unsafe fn decode(at: *const u8) -> (Op, u64) {
    // SAFETY: a byte is read only where those before it begin a longer instruction.
    let byte = |i| unsafe { *at.add(i) };
    match byte(0) {
        0x0f if byte(1) == 0xa2 => (Op::Cpuid, 2),
        0x0f if byte(1) == 0x01 && byte(2) == 0xd0 => (Op::Xgetbv, 3),
        0x0f if byte(1) == 0xae && byte(2) == 0xe8 => (Op::Lfence, 3),
        0xc5 if byte(2) == 0xae && byte(3) >> 3 & 7 == 2 => (Op::Vldmxcsr, 0),
        0xc4 if byte(1) & 31 == 1 && byte(3) == 0xae && byte(4) >> 3 & 7 == 2 => (Op::Vldmxcsr, 0),
        _ => (Op::Other, 0),
    }
}

type Each<'a> = dyn FnMut(Op, &mut Registers) -> bool + 'a;

std::thread_local! {
    static EACH: Cell<*mut c_void> = const { Cell::new(core::ptr::null_mut()) };
}

extern "C" fn trapped(_: c_int, _: *mut c_void, context: *mut c_void) {
    // SAFETY: `gregs` is at offset 40 of the context. Only `stepped` sets the trap flag, and the
    // function to which `EACH` points lives until it is cleared.
    unsafe {
        let registers = &mut *context.byte_add(40).cast::<Registers>();
        let each = &mut *EACH.get().cast::<&mut Each<'_>>();
        loop {
            let (op, len) = decode(registers[RIP] as *const u8);
            if !each(op, registers) {
                return;
            }
            registers[RIP] += len;
        }
    }
}

#[repr(C)]
struct SigAction {
    handler: extern "C" fn(c_int, *mut c_void, *mut c_void),
    mask: [u64; 16],
    flags: c_int,
    restorer: usize,
}

#[allow(clashing_extern_declarations, reason = "another test declares it with a handler of one argument")]
unsafe extern "C" {
    fn sigaction(signal: c_int, new: *const SigAction, old: *mut SigAction) -> c_int;
}

/// Sets or clears bit `BIT` of RFLAGS.
#[inline(always)]
fn flag<const BIT: u32>(on: bool) {
    // SAFETY: the block restores the stack pointer. The callers clear the flag again.
    unsafe {
        if on {
            core::arch::asm!("pushfq", "bts qword ptr [rsp], {}", "popfq", const BIT);
        } else {
            core::arch::asm!("pushfq", "btr qword ptr [rsp], {}", "popfq", const BIT);
        }
    }
}

/// Runs `call`, which must not unwind. `each` runs in a signal handler before each instruction.
/// It returns true if it has done the work of a `CPUID` or an `XGETBV`, which is then skipped.
pub(crate) fn stepped<T>(call: impl FnOnce() -> T, mut each: &mut Each<'_>) -> T {
    const SIGTRAP: c_int = 5;
    const SA_SIGINFO: c_int = 4;
    const TRAP: u32 = 8;
    let action = SigAction { handler: trapped, mask: [0; 16], flags: SA_SIGINFO, restorer: 0 };
    // SAFETY: the `struct sigaction` of glibc.
    assert_eq!(unsafe { sigaction(SIGTRAP, &action, core::ptr::null_mut()) }, 0);
    EACH.set((&raw mut each).cast());
    flag::<TRAP>(true);
    let result = call();
    flag::<TRAP>(false);
    result
}

/// The instructions of `call`, without `Other` at the ends and with one for each run of them.
pub(crate) fn trace<T>(call: impl FnOnce() -> T) -> (T, std::vec::Vec<Op>) {
    let mut ops = std::vec::Vec::with_capacity(64);
    let result = stepped(call, &mut |op, _| {
        if (op != Op::Other || ops.last().is_some_and(|&last| last != op)) && ops.len() < 64 {
            ops.push(op);
        }
        false
    });
    ops.pop_if(|last| *last == Op::Other);
    (result, ops)
}

/// Runs `call` with the alignment check on: an access out of alignment ends the process.
pub(crate) fn aligned_only(call: &mut dyn FnMut()) {
    const ALIGNMENT_CHECK: u32 = 18;
    flag::<ALIGNMENT_CHECK>(true);
    call();
    flag::<ALIGNMENT_CHECK>(false);
}
