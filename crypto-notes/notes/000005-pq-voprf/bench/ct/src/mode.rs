//! The mode in which `guarded` runs the core, without the clearing, whose time would blur short calls.
use std::arch::asm;

#[cfg(target_arch = "x86_64")]
pub type Saved = u32;
#[cfg(target_arch = "aarch64")]
pub type Saved = bool;

#[cfg(target_arch = "x86_64")]
pub fn enter() -> Saved {
    let mut x = [0u32, 0x1fbf];
    // SAFETY: as in code/ct/src/guard.rs.
    unsafe { asm!("stmxcsr [{0}]", "ldmxcsr [{0} + 4]", "lfence", in(reg) x.as_mut_ptr(), options(nostack)) };
    x[0]
}

#[cfg(target_arch = "x86_64")]
pub fn leave(saved: u32) {
    unsafe { asm!("lfence", "ldmxcsr [{}]", in(reg) &saved, options(readonly, nostack)) };
}

#[cfg(target_arch = "aarch64")]
pub fn enter() -> Saved {
    use sylvanite_ct::guard::{dit_is_on, guarded};
    static DIT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let set = *DIT.get_or_init(|| guarded(dit_is_on)) && !dit_is_on();
    if set {
        // SAFETY: MSR DIT, #1, and DIT exists.
        unsafe { asm!(".inst 0xd503415f", "dsb nsh", "isb sy", options(nostack)) };
    }
    set
}

#[cfg(target_arch = "aarch64")]
pub fn leave(set: bool) {
    if set {
        unsafe { asm!("dsb nsh", "isb sy", ".inst 0xd503405f", options(nostack)) };
    }
}
