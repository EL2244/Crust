//! Value barriers, a branch-free selection, markers for values that become public, the choice of
//! vector instructions, erasure of stack and registers, and an erasing allocator. lean/Sylvanite/TCB/Model says what the functions of this file return, and Proof/Impl/Ct.lean
//! proves it of their translation, for both values of `prim::wasm`.
//!
//! A barrier stops vectorisation. Use `wasm_barrier*` in kernels that the native checks of
//! tools/ct cover, and `barrier*` for masks outside hot loops. Outside x86-64, aarch64 and wasm32,
//! a barrier is `black_box`, which is best effort.
#![no_std]
#![cfg_attr(target_arch = "wasm32", feature(asm_experimental_arch))]

pub mod check;
pub mod cpu;
pub mod guard;
mod prim;
mod wiping;

pub use wiping::Wiping;

/// Returns `x`. The optimiser cannot see through it.
#[inline(always)]
pub fn barrier64(x: u64) -> u64 {
    prim::hide64(x)
}

/// Returns `x`. Opaque on wasm32 only, where LLVM turns masks into `select`.
#[inline(always)]
pub fn wasm_barrier64(x: u64) -> u64 {
    if prim::wasm() { barrier64(x) } else { x }
}

/// As [`barrier64`].
#[inline(always)]
pub fn barrier32(x: u32) -> u32 {
    prim::hide32(x)
}

/// As [`wasm_barrier64`].
#[inline(always)]
pub fn wasm_barrier32(x: u32) -> u32 {
    if prim::wasm() { barrier32(x) } else { x }
}

/// As [`barrier64`].
#[inline(always)]
pub fn barrier8(x: u8) -> u8 {
    prim::hide32(x as u32) as u8
}

/// As [`wasm_barrier64`].
#[inline(always)]
pub fn wasm_barrier8(x: u8) -> u8 {
    if prim::wasm() { barrier8(x) } else { x }
}

/// `x` if the top bit of `t` is set, else zero. Natively this is a selection that LLVM may vectorise
/// but is told not to turn into a branch; on wasm32 it is an opaque mask.
#[inline(always)]
pub fn if_top_bit64(t: u64, x: u64) -> u64 {
    if prim::wasm() {
        x & barrier64(0u64.wrapping_sub(t >> 63))
    } else {
        prim::select64(t >> 63 != 0, x, 0)
    }
}

/// Returns `x`, and declares it public from here on: the protocol reveals it, or it is independent
/// of the secrets that are kept (a rejection decision). Each call needs a comment that says why.
#[inline(always)]
pub fn public64(x: u64) -> u64 {
    check::public(x)
}

/// As [`public64`].
#[inline(always)]
pub fn public_bool(x: bool) -> bool {
    public64(x as u64) != 0
}

/// As [`public64`], for the contents of `x`, which are unchanged.
#[inline(always)]
pub fn public_slice<T>(x: &[T]) {
    check::mark::<{ check::PUBLIC }, _>(x)
}

/// Returns `x`. The optimiser cannot tell, so it cannot merge a second computation on it with the first.
#[inline(always)]
pub fn hide_ref<T: ?Sized>(x: &T) -> &T {
    prim::hide_ref(x)
}

/// Does nothing. The optimiser must assume that `x` is read, so it keeps the stores before the call.
#[inline(always)]
pub fn keep<T>(x: &[T]) {
    prim::hide_ref(x);
}
