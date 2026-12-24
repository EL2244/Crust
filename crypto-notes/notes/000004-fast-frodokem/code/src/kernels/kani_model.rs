//! What the Kani harnesses of the routines share: the calls that a function has to make, and models
//! that compare a call with them. The calls are those of the claims in `lean/`, which
//! `lean/tools/calls.py` writes as the files `kani_calls.rs`.

#![allow(unsafe_code, reason = "the state of a harness")]

pub(crate) use Want::*;
use alloc::vec::Vec;
pub(crate) use core::num::Wrapping;
use core::ptr::{slice_from_raw_parts, slice_from_raw_parts_mut};

/// What a routine has to be given in a register.
#[derive(Clone, Copy)]
pub(crate) enum Want {
    Word(Wrapping<u64>),
    /// An address that holds these words.
    Holds(&'static [u64]),
    Unused,
}

/// The model of a routine, and the size of its frame.
type Routine = (*const (), usize);

/// Whether the harness's call is one that the function accepts.
static mut VALID: bool = true;
/// The calls that the function has to make, and their number.
static mut CALLS: ([(Routine, [Want; 8]); 2], usize) = ([((core::ptr::null(), 0), [Unused; 8]); 2], 0);
/// The number of models that have run.
static mut RAN: usize = 0;
/// The bytes of stack last cleared after each.
static mut CLEARED: [usize; 2] = [0; 2];

// SAFETY, of each use of these: a harness has one thread.

pub(crate) fn accepted_if(valid: bool) {
    unsafe { VALID = valid };
}

pub(crate) fn expect(routine: Routine, args: [Want; 8]) {
    unsafe {
        CALLS.0[CALLS.1] = (routine, args);
        CALLS.1 += 1;
    }
}

pub(crate) fn one_of(model: *const (), [a, b]: [Routine; 2]) -> Routine {
    assert!(model == a.0 || model == b.0, "the routine has a claim");
    if model == a.0 { a } else { b }
}

/// Checks and counts a call, and gives the arguments that it has to have.
pub(crate) fn ran(model: *const ()) -> [Want; 8] {
    unsafe {
        assert!(RAN < CALLS.1 && CALLS.0[RAN].0.0 == model, "the routine is that of the variant");
        RAN += 1;
        CALLS.0[RAN - 1].1
    }
}

/// Stands for the stores of `scrub::below_stack_pointer`.
pub(crate) fn cleared(depth: usize) {
    unsafe {
        if RAN > 0 {
            CLEARED[RAN - 1] = depth;
        }
    }
}

/// After a call that leaves no secret in its frame.
pub(crate) fn returned_public() {
    assert!(unsafe { VALID && RAN == CALLS.1 }, "only a valid call returns, after the routine");
}

/// After a call whose frame, with the slot of the return address on x86-64, has to be cleared.
pub(crate) fn returned() {
    returned_public();
    #[cfg(target_arch = "x86_64")]
    let depth = |(_, frame): Routine| if frame == 0 { 0 } else { (frame + 8).div_ceil(16) * 16 };
    #[cfg(target_arch = "aarch64")]
    let depth = |(_, frame): Routine| frame.div_ceil(16) * 16;
    let ([(first, _), (second, _)], [a, b]) = unsafe { (CALLS.0, CLEARED) };
    assert!(a == depth(first) && b == depth(second), "the frame of the claim is cleared");
}

/// Ends the path of a refused call, as the panic does.
pub(crate) fn refused(_module: &'static str, _why: &'static str) -> ! {
    assert!(unsafe { !VALID && RAN == 0 }, "only an invalid call is refused, before the routine");
    kani::assume(false);
    unreachable!()
}

pub(crate) fn at<T>(s: &[T]) -> Wrapping<u64> {
    Wrapping(s.as_ptr().addr() as u64)
}

pub(crate) fn readable<T>(p: *const T, n: u64) -> bool {
    kani::mem::can_dereference(slice_from_raw_parts(p, n as usize))
}

pub(crate) fn writable<T>(p: *mut T, n: u64) -> bool {
    kani::mem::can_write(slice_from_raw_parts_mut(p, n as usize)) && readable(p.cast_const(), n)
}

/// An allocation of any length up to `2^20`.
pub(crate) fn any_vec<T>() -> Vec<T> {
    let len: usize = kani::any_where(|len| *len <= 1 << 20);
    let mut v = Vec::with_capacity(len);
    // SAFETY: the capacity is `len`, and neither a function nor a model reads an element.
    unsafe { v.set_len(len) };
    v
}

pub(crate) trait Arg {
    fn is(self, want: Want) -> bool;
}

impl Arg for u64 {
    fn is(self, want: Want) -> bool {
        matches!(want, Word(w) if w.0 == self)
    }
}

impl<T> Arg for *mut T {
    fn is(self, want: Want) -> bool {
        (self.addr() as u64).is(want)
    }
}

impl<T> Arg for *const T {
    fn is(self, want: Want) -> bool {
        let Holds(words) = want else { return (self.addr() as u64).is(want) };
        let (p, i) = (self.cast::<u64>(), kani::any_where(|i: &usize| *i < words.len()));
        // SAFETY: the words are readable, and `i` is below their number.
        readable(p, words.len() as u64) && unsafe { *p.add(i) } == words[i]
    }
}

/// Defines models with the symbols of their routines. Each compares its arguments with those of the
/// claim, and passes its own value and them to `$check`.
macro_rules! models {
    ($prefix:literal, $check:path, $args:tt: $($name:ident = $value:expr),* $(,)?) => {
        $(models!(@one $prefix, $check, $args $name $value);)*
    };
    (@one $prefix:literal, $check:path, ($($arg:ident: $ty:ty),* $(,)?) $name:ident $value:expr) => {
        /// # Safety
        ///
        /// A model: it checks the routine's preconditions instead of relying on them.
        #[unsafe(export_name = concat!($prefix, stringify!($name)))]
        pub(super) unsafe extern "C" fn $name($($arg: $ty),*) {
            let (want, mut i) = (ran($name as *const ()), 0);
            $(
                assert!($arg.is(want[i]), "the routine has the arguments of the claim");
                i += 1;
            )*
            assert!(i == 8 || matches!(want[i], Unused), "the claim has no further argument");
            $check($value, $($arg),*);
        }
    };
}
pub(crate) use models;
