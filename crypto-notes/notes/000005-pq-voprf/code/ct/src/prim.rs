//! What cannot be translated. Models: lean/Sylvanite/TCB/Ct/Prim.lean. tools/ct_models/run.py pins this file.

#[inline(always)]
pub const fn wasm() -> bool {
    cfg!(target_arch = "wasm32")
}

#[inline(always)]
pub fn hide64(mut x: u64) -> u64 {
    // SAFETY: the assembly is empty, or copies a local to itself.
    #[cfg(target_arch = "wasm32")]
    unsafe {
        core::arch::asm!("local.get {0}", "local.set {0}", inout(local) x, options(pure, nomem, nostack))
    }
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    unsafe {
        core::arch::asm!("/* {0} */", inout(reg) x, options(pure, nomem, nostack, preserves_flags))
    }
    #[cfg(not(any(target_arch = "wasm32", target_arch = "x86_64", target_arch = "aarch64")))]
    {
        x = core::hint::black_box(x);
    }
    x
}

#[allow(asm_sub_register)]
#[inline(always)]
pub fn hide32(mut x: u32) -> u32 {
    // SAFETY: the assembly is empty, or copies a local to itself.
    #[cfg(target_arch = "wasm32")]
    unsafe {
        core::arch::asm!("local.get {0}", "local.set {0}", inout(local) x, options(pure, nomem, nostack))
    }
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    unsafe {
        core::arch::asm!("/* {0} */", inout(reg) x, options(pure, nomem, nostack, preserves_flags))
    }
    #[cfg(not(any(target_arch = "wasm32", target_arch = "x86_64", target_arch = "aarch64")))]
    {
        x = core::hint::black_box(x);
    }
    x
}

#[inline(always)]
pub fn select64(b: bool, x: u64, y: u64) -> u64 {
    core::hint::select_unpredictable(b, x, y)
}

#[inline(always)]
pub fn hide_ref<T: ?Sized>(x: &T) -> &T {
    core::hint::black_box(x)
}
