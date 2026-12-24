//! Hooks for tools/ct. Each is one assembly block with the same operands in every build, so the optimiser
//! treats checked and unchecked builds alike.
//!
//! Natively the block is one instruction without effect that names its operands;
//! `--cfg sylvanite_ct_check` adds Valgrind's client request. In wasm it is a
//! dropped constant.

#[allow(unused_imports)]
use core::arch::asm;

/// Valgrind's request codes MAKE_MEM_UNDEFINED and MAKE_MEM_DEFINED.
pub const SECRET: u64 = 0x4d43_0001;
pub const PUBLIC: u64 = 0x4d43_0002;

#[cfg(sylvanite_ct_check)]
#[allow(unused_macros)]
macro_rules! checked {
    ($($line:literal),*) => { concat!($($line, "\n"),*) };
}
#[cfg(not(sylvanite_ct_check))]
#[allow(unused_macros)]
macro_rules! checked {
    ($($line:literal),*) => { "" };
}

/// Returns `x` through a barrier, so that the optimiser cannot branch on the values that `x` is computed from.
#[inline(always)]
pub(crate) fn public(mut x: u64) -> u64 {
    // SAFETY: the filled-in text (Linux only) works on unused stack and restores every register that it changes.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("nop dword ptr [{x} + 0x4d430102] /* {how} */", checked!("lea rsp,[rsp-192]", "mov [rsp+48],{x}", "pushfq", "push rax", "push rdx",
            "lea rax,[rsp+72]", "mov [rsp+32],rax", "mov qword ptr [rsp+40],8", "mov qword ptr [rsp+24],{how}",
            "lea rax,[rsp+24]", "rol rdi,3", "rol rdi,13", "rol rdi,61", "rol rdi,51", "xchg rbx,rbx",
            "pop rdx", "pop rax", "popfq", "cld", "mov {x},[rsp+48]", "lea rsp,[rsp+192]"),
            x = inout(reg) x, how = const PUBLIC, options(pure, nomem, nostack, preserves_flags))
    }
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("eor xzr, {x}, xzr, lsl #41 /* {how} */", checked!("sub sp,sp,#80", "str {x},[sp,#48]", "stp x3,x4,[sp,#56]",
            "add x3,sp,#48", "mov x4,#8", "stp x3,x4,[sp,#8]", "movz x3,#({how}>>16),lsl #16", "movk x3,#({how}&0xffff)",
            "str x3,[sp]", "mov x4,sp", "ror x12,x12,#3", "ror x12,x12,#13", "ror x12,x12,#51", "ror x12,x12,#61",
            "orr x10,x10,x10", "ldp x3,x4,[sp,#56]", "ldr {x},[sp,#48]", "add sp,sp,#80"),
            x = inout(reg) x, how = const PUBLIC, options(pure, nomem, nostack, preserves_flags))
    }
    #[cfg(target_arch = "wasm32")]
    unsafe {
        asm!("local.get {x}", "i64.const 0x4d430102", "drop", "local.set {x}",
            x = inout(local) x, options(pure, nomem, nostack))
    }
    #[cfg(not(any(target_arch = "wasm32", target_arch = "x86_64", target_arch = "aarch64")))]
    {
        x = core::hint::black_box(x);
    }
    x
}

/// Marks the bytes of `x` as `SECRET` or `PUBLIC`.
#[inline(always)]
#[allow(unused_variables)]
pub fn mark<const HOW: u64, T: ?Sized>(x: &T) {
    let (at, len) = (x as *const T as *const u8, size_of_val(x));
    // SAFETY: as above.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("nop dword ptr [{at} + {len} + {how}]", checked!("lea rsp,[rsp-192]", "mov [rsp+8],{at}", "mov [rsp+16],{len}",
            "mov qword ptr [rsp],{how}", "pushfq", "push rax", "push rdx", "lea rax,[rsp+24]",
            "rol rdi,3", "rol rdi,13", "rol rdi,61", "rol rdi,51", "xchg rbx,rbx",
            "pop rdx", "pop rax", "popfq", "cld", "lea rsp,[rsp+192]"),
            at = in(reg) at, len = in(reg) len, how = const HOW, options(nostack, preserves_flags))
    }
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("eor xzr, {at}, {len}, lsl #(41 + ({how} & 3))", checked!("sub sp,sp,#80", "stp {at},{len},[sp,#8]", "stp x3,x4,[sp,#56]",
            "movz x3,#({how}>>16),lsl #16", "movk x3,#({how}&0xffff)", "str x3,[sp]", "mov x4,sp",
            "ror x12,x12,#3", "ror x12,x12,#13", "ror x12,x12,#51", "ror x12,x12,#61",
            "orr x10,x10,x10", "ldp x3,x4,[sp,#56]", "add sp,sp,#80"),
            at = in(reg) at, len = in(reg) len, how = const HOW, options(nostack, preserves_flags))
    }
    #[cfg(target_arch = "wasm32")]
    unsafe {
        asm!("local.get {at}", "local.get {len}", "i64.const {how}", "drop", "drop", "drop",
            at = in(local) at, len = in(local) len, how = const HOW, options(nostack))
    }
}
