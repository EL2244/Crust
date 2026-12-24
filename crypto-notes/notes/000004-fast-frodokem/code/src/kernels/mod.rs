//! The assembly routines of FrodoKEM behind safe functions, and the clearing of stack and
//! registers.

/// Calls the routine `$symbol` with up to six arguments, by a direct call. A call that the compiler
/// writes may load the address of the routine from a table, and a loaded word is not to reach a
/// jump (`tools/reload`). `$first` is `"lfence"` where the compiler may have loaded the arguments
/// and the call is outside the long loops, which keep them in registers, and else empty.
///
/// The caller answers for the routine's contract. The block has the effect of a call in the C
/// convention: it is not `nostack`, so the stack pointer is aligned and nothing lives below it.
#[cfg(all(target_arch = "x86_64", not(kani)))]
macro_rules! call {
    ($first:literal, $symbol:path: $($arg:expr),*) => {
        $crate::kernels::call!(@ $first $symbol, [] ["rdi" "rsi" "rdx" "rcx" "r8" "r9"] $($arg,)*)
    };
    (@ $first:literal $symbol:path, [$($done:tt)*] [$next:tt $($free:tt)*] $arg:expr, $($rest:expr,)*) => {
        $crate::kernels::call!(@ $first $symbol, [$($done)* in($next) $arg,] [$($free)*] $($rest,)*)
    };
    (@ $first:literal $symbol:path, [$($done:tt)*] $free:tt) => {
        core::arch::asm!($first, "call {}", sym $symbol, $($done)* clobber_abi("C"))
    };
}
/// Kani does not model inline assembly, and reads the call as the compiler's own.
#[cfg(all(target_arch = "x86_64", kani))]
macro_rules! call {
    ($first:literal, $symbol:path: $($arg:expr),*) => {
        $symbol($($arg),*)
    };
}
#[cfg(target_arch = "x86_64")]
pub(crate) use call;

/// The address of the words of the static `$table`, computed where it is written. The compiler
/// would keep it across a loop in a register that a pointer needs.
#[cfg(target_arch = "x86_64")]
macro_rules! address {
    ($table:path) => {{
        #[cfg(kani)]
        let at = $table.0.as_ptr();
        #[cfg(not(kani))]
        let at: *const u64 = {
            const { assert!(core::mem::offset_of!($crate::kernels::Table<u64, 1>, 0) == 0) };
            let _: &$crate::kernels::Table<u64, _> = &$table;
            let at;
            // SAFETY: computes an address in a register.
            unsafe {
                core::arch::asm!(
                    "lea {}, [rip + {}]",
                    lateout(reg) at,
                    sym $table,
                    options(nomem, nostack, preserves_flags),
                );
            }
            at
        };
        at
    }};
}
#[cfg(target_arch = "x86_64")]
pub(crate) use address;

/// Assembles the routine `$symbol` from `$file`, in a section of its own, which the linker drops
/// where nothing calls it. Calls go to `$symbol` with `_entry` appended: a landing pad (`bti c`)
/// in the word before the routine, for a linker's veneer where branch targets are enforced. The
/// pad changes no register and leaves the routine its alignment.
#[cfg(target_arch = "aarch64")]
macro_rules! carry {
    ($symbol:literal, $file:literal) => {
        core::arch::global_asm!(
            concat!(".pushsection .text.", $symbol, ",\"ax\",%progbits"),
            ".balign 64",
            ".skip 60",
            concat!(".globl ", $symbol, "_entry"),
            concat!(".hidden ", $symbol, "_entry"),
            concat!(".type ", $symbol, "_entry, %function"),
            concat!($symbol, "_entry:"),
            ".cfi_startproc",
            "hint #34",
            ".cfi_endproc",
            concat!(".size ", $symbol, "_entry, 4"),
            include_str!($file),
            ".popsection",
            options(raw)
        );
    };
}
#[cfg(target_arch = "aarch64")]
pub(crate) use carry;

pub(crate) mod frodo;
pub(crate) mod scrub;

/// A table of words that a routine's theorem requires verbatim at one of its arguments, such as
/// the Keccak round constants. Aligned to 64 bytes, which meets any alignment a theorem assumes.
#[repr(C, align(64))]
pub(crate) struct Table<T, const N: usize>(pub(crate) [T; N]);

#[cfg(kani)]
pub(crate) mod kani_model;
