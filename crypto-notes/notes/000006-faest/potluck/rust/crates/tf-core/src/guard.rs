//! A call on secrets sits between a processor mode before it and clearing after it.

use std::arch::asm;
use std::hint::black_box;
use std::mem::offset_of;
use std::time::Duration;
#[cfg(feature = "tally")]
use std::{cell::Cell, ops::Range};

/// Stack words that [`guarded`] clears, 32 KiB, covering the frames of a short call and of a signal below them,
/// unless the thread has used AMX, whose signal frame is larger.
pub const WORDS: usize = 4 << 10;
/// The same for [`guarded_deep`]: 128 KiB.
pub const DEEP_WORDS: usize = 16 << 10;

/// Runs `call` between two fences with all exception flags of MXCSR set, because on Ice Lake the time of vector
/// multiplications depends on their operands while a flag is clear. Then restores MXCSR and clears the general,
/// vector and mask registers that a call may change and the stack below the caller's frame, also on unwinding.
///
/// The clearing is a best effort, checked by tests on release builds. Anything `call` captures by value or
/// returns stays with the caller, the result with zeros in its [spare bytes](Spare).
#[inline(always)]
pub fn guarded<T: Spare>(call: impl FnOnce() -> T) -> T {
    let _guard = Guard::<WORDS>::enter();
    below(call)
}

/// [`guarded`] for calls that sign, verify, run the MPC or use ML-KEM. Because guards nest, a thread needs 256 KiB.
#[inline(always)]
pub fn guarded_deep<T: Spare>(call: impl FnOnce() -> T) -> T {
    let _guard = Guard::<DEEP_WORDS>::enter();
    below(call)
}

#[inline(never)]
fn below<T: Spare>(call: impl FnOnce() -> T) -> T {
    let mut result = call();
    #[cfg(feature = "tally")]
    if SKIP.get() {
        return result;
    }
    result.clear_spare();
    result
}

/// A value returned by a guarded call. Its spare bytes, the padding and any room an enum variant leaves unused,
/// could hold bytes from the call's stack.
pub trait Spare {
    /// Writes zeros to the spare bytes of the value and of what it owns. The default does nothing.
    fn clear_spare(&mut self) {}
}

/// Implements [`Spare`] for a struct, all of whose fields must be named.
#[macro_export]
macro_rules! spare {
    ($type:ty { $($field:tt),* $(,)? }) => {
        impl $crate::guard::Spare for $type {
            fn clear_spare(&mut self) {
                let Self { $($field: _),* } = self;
                $($crate::guard::Spare::clear_spare(&mut self.$field);)*
                let fields = [$((std::mem::offset_of!(Self, $field), size_of_val(&self.$field))),*];
                // SAFETY: the pattern above accepts no list that omits a field.
                unsafe { $crate::guard::clear_between(self, &fields) }
            }
        }
    };
}

/// Writes zeros between the `fields`, given by offset and size.
///
/// # Safety
/// The bytes of `value` outside the fields are padding.
#[inline(always)]
pub unsafe fn clear_between<T>(value: &mut T, fields: &[(usize, usize)]) {
    let mut at = 0;
    while at < size_of::<T>() {
        match fields.iter().find(|&&(start, size)| start == at && size > 0) {
            Some((_, size)) => at += size,
            None => {
                // SAFETY: the byte lies inside the value; the caller says that it is padding.
                unsafe { (&raw mut *value).cast::<u8>().add(at).write_volatile(0) };
                at += 1;
            }
        }
    }
}

/// Rewrites `value` over zeros, as `wrap` builds it around its field.
///
/// # Safety
/// `wrap` does not unwind and, given what `field` points to, rebuilds the value: `field` points to its one
/// field, or to a value without bytes.
#[inline(always)]
pub unsafe fn rewrap<T, F: Spare>(value: *mut T, field: *mut F, wrap: impl FnOnce(F) -> T) {
    // SAFETY: the field is moved out and back in. `black_box` keeps the zeros and stops the compiler from
    // reading the new value as a copy of the old.
    unsafe {
        (*field).clear_spare();
        if size_of::<F>() < size_of::<T>() {
            let mut field = field.read();
            black_box(&raw mut field);
            value.write_bytes(0, 1);
            black_box(value).write(wrap(field));
        }
    }
}

impl<T: Spare> Spare for Option<T> {
    fn clear_spare(&mut self) {
        let this = &raw mut *self;
        // SAFETY: each arm names the field and the variant that it has matched.
        unsafe {
            match &mut *this {
                Some(value) => rewrap(this, value, Some),
                None => rewrap(this, &mut (), |()| None),
            }
        }
    }
}

impl<T: Spare, E: Spare> Spare for Result<T, E> {
    fn clear_spare(&mut self) {
        let this = &raw mut *self;
        // SAFETY: as for `Option`.
        unsafe {
            match &mut *this {
                Ok(value) => rewrap(this, value, Ok),
                Err(error) => rewrap(this, error, Err),
            }
        }
    }
}

impl<A: Spare, B: Spare> Spare for (A, B) {
    fn clear_spare(&mut self) {
        self.0.clear_spare();
        self.1.clear_spare();
        let fields = [(offset_of!(Self, 0), size_of::<A>()), (offset_of!(Self, 1), size_of::<B>())];
        // SAFETY: these are both fields.
        unsafe { clear_between(self, &fields) }
    }
}

impl<T: Spare, const N: usize> Spare for [T; N] {
    fn clear_spare(&mut self) {
        self.iter_mut().for_each(T::clear_spare);
    }
}

impl<T: Spare> Spare for Vec<T> {
    fn clear_spare(&mut self) {
        self.iter_mut().for_each(T::clear_spare);
    }
}

impl<T: Spare + ?Sized> Spare for Box<T> {
    fn clear_spare(&mut self) {
        T::clear_spare(self);
    }
}

impl Spare for Duration {
    fn clear_spare(&mut self) {
        let mut parts = (self.as_secs(), self.subsec_nanos());
        black_box(&raw mut parts);
        // SAFETY: the parts are those of a valid duration.
        unsafe { rewrap(self, &mut (), |()| Self::new(parts.0, parts.1)) }
    }
}

// These hold no spare bytes themselves; their pointees are left unchanged.
impl<T: ?Sized> Spare for &T {}
impl<T> Spare for std::sync::Arc<T> {}
impl<T> Spare for std::thread::JoinHandle<T> {}
impl Spare for std::io::Error {}

impl Spare for () {}
impl Spare for bool {}
impl Spare for u8 {}
impl Spare for u16 {}
impl Spare for u32 {}
impl Spare for u64 {}
impl Spare for u128 {}
impl Spare for usize {}
impl Spare for crate::gf128::Gf128 {}

struct Guard<const N: usize> {
    mxcsr: u32,
}

impl<const N: usize> Guard<N> {
    #[inline(always)]
    fn enter() -> Self {
        let mut guard = Self { mxcsr: 0 };
        // SAFETY: the new value has the control bits that Rust expects.
        unsafe {
            asm!(
                "vstmxcsr [{}]; vldmxcsr [{}]; lfence",
                in(reg) &mut guard.mxcsr,
                in(reg) &0x1fbfu32,
                options(nostack)
            )
        };
        guard
    }
}

impl<const N: usize> Drop for Guard<N> {
    #[inline(always)]
    fn drop(&mut self) {
        // SAFETY: this is the caller's value.
        unsafe { asm!("lfence; vldmxcsr [{}]", in(reg) &self.mxcsr, options(nostack)) };
        #[cfg(feature = "tally")]
        {
            let top;
            // SAFETY: this only reads a register.
            unsafe { asm!("mov {}, rsp", out(reg) top, options(nomem, nostack, preserves_flags)) };
            LAST.set(top - 8 * N..top);
            if SKIP.get() {
                return;
            }
        }
        // The registers come first because a signal saves them on the stack.
        clear_registers();
        burn::<N>();
    }
}

/// Registers 16 through 31 are cleared wherever they exist, since the C library's `memcpy` uses them.
#[inline(never)]
fn clear_registers() {
    // SAFETY: this writes only registers that a call may change, those of AVX-512 after detecting them.
    unsafe {
        asm!(
            "test edi, edi; jz 2f; xor edi, edi",
            ".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31; vmovd xmm\\r, edi; .endr",
            ".irp r,0,1,2,3,4,5,6,7; kxorw k\\r, k\\r, k\\r; .endr",
            "2:",
            ".irp r,eax,ecx,edx,esi,r8d,r9d,r10d,r11d; xor \\r, \\r; .endr",
            "vzeroall",
            inout("edi") u32::from(is_x86_feature_detected!("avx512f")) => _,
            clobber_abi("sysv64"),
            options(nomem, nostack)
        )
    }
}

#[inline(never)]
fn burn<const N: usize>() {
    let mut frame = std::mem::MaybeUninit::<[u64; N]>::uninit();
    // SAFETY: this writes the array and nothing else.
    unsafe {
        asm!(
            "rep stosq",
            inout("rdi") frame.as_mut_ptr() => _,
            inout("rcx") N => _,
            in("rax") 0u64,
            options(nostack, preserves_flags)
        )
    }
}

#[cfg(feature = "tally")]
thread_local! {
    /// If set, nothing is cleared, which lets a test see how deep a call goes and what it would leave.
    pub static SKIP: Cell<bool> = const { Cell::new(false) };
    /// The addresses that the last guard was to clear.
    pub static LAST: Cell<Range<usize>> = const { Cell::new(0..0) };
}
