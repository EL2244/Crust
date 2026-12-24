//! Memory and registers that hold secrets, and how they are cleared.
//!
//! ## What is wiped
//!
//! Memory that has held a secret is overwritten with zeros before it goes out of scope, is freed
//! or is reused, on every path including error paths: private keys and their seeds, shared
//! secrets, random bytes that become one of these, and state computed from them, such as a hash
//! state that has absorbed one. Public keys, ciphertexts, lengths and constant tables are not
//! wiped, except the public key computed from a key in the seed form that is refused.
//!
//! The wipe guards against a later disclosure of stale memory (a bug elsewhere in the process, a
//! core dump, swap). It does not shorten the life of copies that the compiler makes in registers
//! or on the stack while a value is live.
//!
//! ## Moves
//!
//! A type that wipes on drop protects only the storage that the value occupies when it is
//! dropped. A move copies the bytes and can leave the original unwiped. So secret state is used
//! in place and filled through `&mut`. A caller that moves a secret of its own may leave a copy
//! that nothing wipes.
//!
//! ## Stack
//!
//! An assembly routine leaves its stack frame as it is. The wrappers zero-fill each dead frame
//! that can hold a secret, to its worst-case depth, after the call (`crate::kernels::scrub`).
//!
//! Compiled Rust spills secret words into frames that no `Zeroize` reaches. So key generation,
//! private-key loading, encapsulation and decapsulation run in a function that is never inlined
//! and, when it returns, zero-fill 12 KiB of dead stack, or 128 KiB in a build with debug
//! assertions, whose frames are larger. A caller must have about 1 KiB more than that left. Spills
//! in the frames of live callers are the caller's, and nothing here reaches copies that the
//! operating system makes (signal frames, context switches, swap, core dumps).
//!
//! ## Registers
//!
//! Every public operation that creates, uses or derives a secret clears the whole vector
//! register file ([`clear_vector_registers`]) and the caller-saved general registers as its last
//! act, through the [`Operation`] guard. It does not clear the callee-saved registers, and a
//! value live across its end, such as a result returned in a register, crosses it in one of
//! those or in a stack slot.
//!
//! On aarch64 key generation, private-key loading, encapsulation and decapsulation also hold
//! `PSTATE.DIT` set across their computation (`cpu::DitGuard`, on the cores that have it), but
//! not while a caller's closure runs, and restore it as they found it.
//!
//! A value returned by value is copied again by the caller's code after the operation has ended,
//! through the same registers. `encapsulate_with` and `decapsulate_with` show the secret to a
//! closure inside the operation, so that the clear covers what the closure copies. A caller that
//! takes a secret by value opens an [`Operation`] of its own around that code.
//!
//! ## Mechanism
//!
//! A wipe is volatile stores of zero followed by an optimization barrier. The [`zeroize`] crate
//! provides [`Zeroize`], [`ZeroizeOnDrop`] and [`Zeroizing`]; byte buffers are wiped
//! by `wipe_bytes`, which stores whole words. Plain stores (`fill(0)`, `= [0; N]`,
//! `write_bytes`) do not wipe: dead-store elimination removes them. The heap buffers of
//! `frodo::buf`, which can exceed 100 KB, are the one exception: `fill(0)` is followed at once by
//! `zeroize`'s barrier, an assembly block that may read the buffer, so the stores are not dead.
//! `tests/frodo_heap.rs` checks what is freed.
//!
//! The crate's types that hold secrets, scratch buffers among them, wipe on drop, so that an early
//! return cannot skip the wipe. They implement none of `Copy`, `Clone`, `PartialEq` and `Hash`,
//! and no `Debug` or `Display` that prints contents.

use core::fmt;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::ct::{self, Choice};
use crate::error::OpaqueError;
use crate::kernels::scrub;

/// Zeroes every vector register: on x86-64 `xmm`/`ymm`/`zmm0-15` and, where the hardware has
/// AVX-512 state, `zmm16-31` and `k0-7`; on aarch64 `v0-v31`.
///
/// [`Operation`] does this and also clears general registers, so it is to be preferred. A caller
/// that has moved or copied secret bytes by value may call this once the value is where it will
/// stay.
#[inline(always)]
pub fn clear_vector_registers() {
    #[cfg(test)]
    if !test_hooks::register_scrub_enabled() {
        return;
    }
    scrub::vector_registers();
}

/// Zeroes the general registers that a call may leave changed.
#[inline(always)]
fn clear_scratch_registers() {
    #[cfg(test)]
    if !test_hooks::register_scrub_enabled() {
        return;
    }
    scrub::scratch_registers();
}

/// A region of code at whose end the vector registers ([`clear_vector_registers`]) and the
/// caller-saved general registers are cleared, on every exit path.
///
/// Create the guard first (`let _op = Operation::begin();`). Locals drop in reverse order, after
/// the result has been written to its return slot, so the clear then follows every wipe and the
/// function's last copy, whether it returns, leaves through `?` or unwinds. `let _ = ...` drops
/// the guard, and clears, at once. Guards may nest.
///
/// A caller opens one around code that copies a secret by value after the crate's own operation
/// has returned.
///
/// ```
/// use fastfrodo::secret::{Operation, SecretBytes};
///
/// /// A by-value key type of the caller's.
/// struct RecordKey([u8; 32]);
///
/// fn fresh_record_key() -> Result<RecordKey, fastfrodo::error::OpaqueError> {
///     let _op = Operation::begin();
///     let mut drawn = SecretBytes::<32>::zeroed();
///     drawn.fill_random()?;
///     // The copy into `RecordKey` runs after `fill_random`'s own operation
///     // ended; `_op` clears the registers that the copy went through. `_op`
///     // does not clear the stack: a `RecordKey` moved out of this frame can
///     // leave a copy in it. `SecretBytes::fill_random` says how to avoid
///     // that copy: draw into the place where the key stays.
///     Ok(RecordKey(*drawn.expose()))
/// }
/// # let _key = fresh_record_key().unwrap();
/// ```
// Trusted by the Verus proofs: opaque, created by `begin` and only ever dropped.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[must_use = "bind the guard to a named local (`let _op = ...`) so it lives to the end of the region; `let _ = ...` drops it at once"]
pub struct Operation(());

impl Operation {
    /// Opens the region. The work happens on drop.
    // Trusted by the Verus proofs: nothing is claimed of the guard.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[inline(always)]
    pub fn begin() -> Self {
        Self(())
    }

    /// Opens the region with `PSTATE.DIT` also set for its length (`cpu::DitGuard`). On x86-64
    /// it is [`begin`](Self::begin) and the feature check.
    ///
    /// # Panics
    ///
    /// If CPU detection panics (a CPU below the floor).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[inline]
    pub(crate) fn begin_dit() -> DitOperation {
        // The DIT guard first: its feature check can panic, and there is then nothing to drop.
        let dit = crate::cpu::DitGuard::new();
        DitOperation {
            dit,
            op: Self::begin(),
        }
    }
}

impl Drop for Operation {
    #[inline(always)]
    fn drop(&mut self) {
        // First, because the vector clear's feature read can run detection.
        clear_scratch_registers();
        clear_vector_registers();
    }
}

/// An [`Operation`] that also holds `PSTATE.DIT` set on an aarch64 core that has it. Dropping it
/// restores DIT and then clears the registers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use = "bind the guard to a named local (`let _op = ...`) so it lives to the end of the region; `let _ = ...` drops it at once"]
pub(crate) struct DitOperation {
    /// Dropped first: fields drop in declaration order.
    #[expect(dead_code, reason = "held for its drop")]
    dit: crate::cpu::DitGuard,
    #[expect(dead_code, reason = "held for its drop")]
    op: Operation,
}

/// Turns the register clear off for the control arms of tests, which must then find what the
/// clear removes. Per thread, so that tests running beside one are not disturbed.
#[cfg(test)]
pub mod test_hooks {
    use core::cell::Cell;

    std::thread_local! {
        static REGISTER_SCRUB: Cell<bool> = const { Cell::new(true) };
    }

    /// Turns the register clear on (the default) or off for everything this
    /// thread runs from now on.
    pub fn set_register_scrub(enabled: bool) {
        REGISTER_SCRUB.set(enabled);
    }

    /// Whether the register clear is on for this thread.
    #[must_use]
    #[inline(always)]
    pub fn register_scrub_enabled() -> bool {
        REGISTER_SCRUB.get()
    }
}

/// Width of the stores that [`wipe_bytes`] uses for the aligned middle of a buffer.
const WIPE_WORD: usize = core::mem::size_of::<u64>();

/// Overwrites `bytes` with zeros by volatile stores (words for the aligned middle, bytes for the
/// head and tail), then places `zeroize`'s optimization barrier on the buffer. Lengths and
/// addresses are public.
///
/// Trusted by the Verus proofs: every byte is zero afterwards. That the stores survive
/// optimisation is tested, not proved.
// The loop bounds depend only on the length, with the address-dependent split as a guard inside:
// Kani, to which an address is symbolic, then unrolls each loop a small fixed number of times.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        forall|i: int| 0 <= i < final(bytes)@.len() ==> #[trigger] final(bytes)@[i] == 0u8,
))]
#[inline]
pub(crate) fn wipe_bytes(bytes: &mut [u8]) {
    let len = bytes.len();
    let ptr = bytes.as_mut_ptr();
    // Bytes before the first word boundary: fewer than WIPE_WORD.
    let misalign = ptr.addr() % WIPE_WORD;
    let head = if misalign == 0 {
        0
    } else {
        WIPE_WORD - misalign
    };
    let head = if head < len { head } else { len };
    // Whole words after the head: at most `len / WIPE_WORD`.
    let words = (len - head) / WIPE_WORD;
    // First byte after the last whole word; fewer than WIPE_WORD remain.
    let tail = head + words * WIPE_WORD;
    // SAFETY: every store lands inside `bytes`, to which `ptr` carries
    // exclusive access for `len` bytes: the head loop writes offsets `i <
    // head <= len`; the word loop writes `WIPE_WORD`-byte units at offsets
    // `head + WIPE_WORD * w` for `w < words`, the last ending at `tail <=
    // len`, each `WIPE_WORD`-aligned because `ptr + head` is (by construction
    // of `head`) -- for a buffer too short to reach a boundary `words` is 0
    // and the cast pointer is never used; the tail loop writes offsets `tail
    // <= i < len`. `u8` and `u64` have no invalid bit patterns.
    unsafe {
        let mut i = 0;
        while i < WIPE_WORD {
            if i < head {
                ptr.add(i).write_volatile(0);
            }
            i += 1;
        }
        // Aligned by construction of `head`; dereferenced only when `words > 0`.
        #[allow(clippy::cast_ptr_alignment)]
        let word_ptr = ptr.add(head).cast::<u64>();
        debug_assert!(words == 0 || word_ptr.is_aligned());
        let mut w = 0;
        while w < len / WIPE_WORD {
            if w < words {
                word_ptr.add(w).write_volatile(0);
            }
            w += 1;
        }
        let mut t = 0;
        while t < WIPE_WORD {
            if tail + t < len {
                ptr.add(tail + t).write_volatile(0);
            }
            t += 1;
        }
    }
    zeroize::optimization_barrier(bytes);
}

/// Lane types whose arrays [`wipe_lanes`] may clear through their bytes: integers, which have no
/// padding and no invalid byte pattern.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Lane: Copy + sealed::Sealed {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lane for u8 {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lane for i16 {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lane for u16 {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lane for i32 {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lane for u32 {}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lane for u64 {}

mod sealed {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    /// Closes [`Lane`](super::Lane) to the types below. Under Verus it also names a lane's zero,
    /// for the contract of [`wipe_lanes`](super::wipe_lanes): a trait declared through Verus's
    /// attributes cannot itself declare a `spec fn`.
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait Sealed: Sized {}

    #[cfg(verus_keep_ghost)]
    verus! {

    pub(crate) trait Sealed: Sized {
        /// The lane's zero: the value an all-zero byte pattern is.
        spec fn zero() -> Self;
    }

    impl Sealed for u8 { open spec fn zero() -> Self { 0u8 } }
    impl Sealed for i16 { open spec fn zero() -> Self { 0i16 } }
    impl Sealed for u16 { open spec fn zero() -> Self { 0u16 } }
    impl Sealed for i32 { open spec fn zero() -> Self { 0i32 } }
    impl Sealed for u32 { open spec fn zero() -> Self { 0u32 } }
    impl Sealed for u64 { open spec fn zero() -> Self { 0u64 } }

    } // verus!

    #[cfg(not(verus_keep_ghost))]
    impl Sealed for u8 {}
    #[cfg(not(verus_keep_ghost))]
    impl Sealed for i16 {}
    #[cfg(not(verus_keep_ghost))]
    impl Sealed for u16 {}
    #[cfg(not(verus_keep_ghost))]
    impl Sealed for i32 {}
    #[cfg(not(verus_keep_ghost))]
    impl Sealed for u32 {}
    #[cfg(not(verus_keep_ghost))]
    impl Sealed for u64 {}
}

/// [`wipe_bytes`] over an array of integer lanes (matrix entries, Keccak lanes).
///
/// Trusted by the Verus proofs: every lane is zero afterwards.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(lanes)@.len() == old(lanes)@.len(),
        forall|i: int| 0 <= i < final(lanes)@.len() ==> #[trigger] final(lanes)@[i] == T::zero(),
))]
#[inline]
pub(crate) fn wipe_lanes<T: Lane>(lanes: &mut [T]) {
    let len = core::mem::size_of_val(lanes);
    // SAFETY: `lanes` is exclusively borrowed, initialized memory of `len`
    // bytes; `T: Lane` is a padding-free integer type, so viewing (and
    // overwriting) it as bytes is sound and leaves valid values behind; the
    // byte view does not outlive this call.
    let bytes = unsafe { core::slice::from_raw_parts_mut(lanes.as_mut_ptr().cast::<u8>(), len) };
    wipe_bytes(bytes);
}

/// `N` secret bytes, zeroized when dropped.
///
/// The contents are reached only through [`expose`](Self::expose) and
/// [`expose_mut`](Self::expose_mut). There is no `Copy`, `Clone`, `Hash` or `PartialEq` (compare
/// with [`ct_eq`](Self::ct_eq)), and `Debug` prints only the length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(transparent)]
pub struct SecretBytes<const N: usize>([u8; N]);

#[cfg(verus_keep_ghost)]
verus! {

impl<const N: usize> View for SecretBytes<N> {
    type V = Seq<u8>;

    /// The bytes held.
    closed spec fn view(&self) -> Seq<u8> {
        self.0@
    }
}

} // verus!

impl<const N: usize> SecretBytes<N> {
    /// Wraps `bytes`.
    ///
    /// If the caller built the argument in a local, that local is a second copy for the caller
    /// to wipe. Prefer filling [`SecretBytes::zeroed`] in place.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == bytes@))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub const fn new(bytes: [u8; N]) -> Self {
        Self(bytes)
    }

    /// `N` zero bytes, to be filled in place.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() == N,
            forall|i: int| 0 <= i < N as int ==> r@[i] == 0u8,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub const fn zeroed() -> Self {
        Self([0u8; N])
    }

    /// Overwrites the bytes with `N` fresh ones from the process's entropy
    /// source (see [`crate::rng`]).
    ///
    /// The source writes into this value's storage, and this crate makes no other copy. An
    /// installed source is responsible for what it leaves in its own stack frames, which
    /// `fill_random` does not scrub.
    ///
    /// ```
    /// use fastfrodo::secret::SecretBytes;
    ///
    /// let mut seed = SecretBytes::<32>::zeroed();
    /// seed.fill_random()?;
    /// # assert_ne!(seed.expose(), &[0u8; 32]);
    /// # Ok::<(), fastfrodo::error::OpaqueError>(())
    /// ```
    ///
    /// No constructor returns random bytes by value, because the moved-from copy could stay in
    /// dead stack. A caller that moves the filled value makes the same copy (*Moves* in the
    /// module documentation): `Self { seed }` after the fill is a move, and so is returning a
    /// filled `Self` by value. So fill the place where the value stays: a local that is dropped
    /// in its frame, a field of a value already in place, or a heap block.
    ///
    /// ```
    /// use fastfrodo::secret::SecretBytes;
    ///
    /// struct Identity {
    ///     seed: SecretBytes<32>,
    /// }
    ///
    /// impl Identity {
    ///     fn generate() -> Result<Box<Self>, fastfrodo::error::OpaqueError> {
    ///         // Zeros are moved into the box, and the random bytes are written there.
    ///         let mut this = Box::new(Self {
    ///             seed: SecretBytes::zeroed(),
    ///         });
    ///         this.seed.fill_random()?;
    ///         Ok(this)
    ///     }
    /// }
    /// # assert_ne!(Identity::generate()?.seed.expose(), &[0u8; 32]);
    /// # Ok::<(), fastfrodo::error::OpaqueError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// If the random source fails. The bytes are then unspecified and must
    /// not be used; they are still wiped on drop.
    pub fn fill_random(&mut self) -> Result<(), OpaqueError> {
        let _op = Operation::begin();
        crate::rng::fill(&mut self.0)
    }

    /// The secret bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self@))]
    #[must_use]
    pub const fn expose(&self) -> &[u8; N] {
        &self.0
    }

    /// The secret bytes, mutably.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == old(self)@,
            final(r)@ == final(self)@,
    ))]
    #[must_use]
    pub const fn expose_mut(&mut self) -> &mut [u8; N] {
        &mut self.0
    }

    /// Constant-time equality of contents.
    pub fn ct_eq(&self, other: &Self) -> Choice {
        ct::bytes_eq(&self.0, &other.0)
    }
}

impl<const N: usize> Default for SecretBytes<N> {
    fn default() -> Self {
        Self::zeroed()
    }
}

impl<const N: usize> From<[u8; N]> for SecretBytes<N> {
    fn from(bytes: [u8; N]) -> Self {
        Self::new(bytes)
    }
}

impl<const N: usize> Zeroize for SecretBytes<N> {
    #[inline]
    fn zeroize(&mut self) {
        wipe_bytes(&mut self.0);
    }
}

impl<const N: usize> Drop for SecretBytes<N> {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl<const N: usize> ZeroizeOnDrop for SecretBytes<N> {}

impl<const N: usize> fmt::Debug for SecretBytes<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SecretBytes<{N}>(<secret>)")
    }
}

/// Kani cannot analyse inline assembly, so a harness that drops a zeroizing type stubs
/// `zeroize::optimization_barrier`, an empty `asm!` block. The volatile stores stay in its view.
#[cfg(kani)]
pub(crate) mod kani_models {
    /// Stub for `zeroize::optimization_barrier`, named only in `#[kani::stub]` attributes.
    #[allow(dead_code)]
    pub(crate) fn optimization_barrier<T: ?Sized>(_val: &T) {}
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// For every length up to a few words, at every alignment.
    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(::zeroize::optimization_barrier, kani_models::optimization_barrier)]
    fn wipe_bytes_stays_in_bounds_and_zeroes_everything() {
        const CAP: usize = 3 * WIPE_WORD + 1;
        let mut backing: [u8; CAP] = kani::any();
        let before = backing;
        let start: usize = kani::any_where(|s| *s <= CAP);
        let len: usize = kani::any_where(|l| *l <= CAP - start);
        wipe_bytes(&mut backing[start..start + len]);
        let mut i = 0;
        while i < CAP {
            if i >= start && i < start + len {
                assert_eq!(backing[i], 0, "wiped");
            } else {
                assert_eq!(backing[i], before[i], "untouched outside the slice");
            }
            i += 1;
        }
        kani::cover!(len == 0, "empty slice");
        kani::cover!(len == CAP, "whole buffer");
        kani::cover!(
            len >= 2 * WIPE_WORD && (backing.as_ptr().addr() + start) % WIPE_WORD != 0,
            "unaligned head, at least one whole word"
        );
        kani::cover!(len > 0 && len < WIPE_WORD, "shorter than a word");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg_attr(debug_assertions, ignore = "an unoptimized epilogue writes a register")]
    fn a_new_value_is_zero_and_a_draw_clears_the_registers() {
        extern "C" fn draw(s: &mut SecretBytes<32>) {
            let _ = s.fill_random();
        }
        let mut s = SecretBytes::zeroed();
        assert_eq!(s.expose(), &[0; 32]);
        // The epilogue may pop into the first two, and one may hold the flag of `test_hooks`.
        assert!(crate::testkit::registers::after(draw, &mut s)[2..].iter().all(|&r| r <= 1));
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "an unoptimized epilogue writes a register")]
    fn a_guard_clears_every_scratch_register() {
        use crate::testkit::registers::{self, NAMES};
        extern "C" fn guarded((): &mut ()) {
            let _op = Operation::begin();
            registers::plant();
        }
        extern "C" fn unguarded((): &mut ()) {
            registers::plant();
        }
        extern "C" fn scrubbed((): &mut ()) {
            registers::plant();
            crate::kernels::scrub::scratch_registers();
        }
        let planted = |f| registers::after(f, &mut ()).map(|r| r == registers::PLANTED);
        assert_eq!(planted(unguarded), [true; NAMES.len()], "control");
        assert_eq!(planted(guarded), [false; NAMES.len()]);
        // The guard's test switch overwrites some registers itself.
        assert_eq!(planted(scrubbed), [false; NAMES.len()]);
    }

    #[test]
    fn wipe_bytes_zeroes_exactly_the_slice_at_every_alignment_and_length() {
        const CAP: usize = 5 * WIPE_WORD + 3;
        for start in 0..2 * WIPE_WORD {
            for len in 0..=CAP - start {
                let mut buf = [0xa5u8; CAP];
                wipe_bytes(&mut buf[start..start + len]);
                for (i, b) in buf.iter().enumerate() {
                    let inside = i >= start && i < start + len;
                    assert_eq!(
                        *b,
                        if inside { 0 } else { 0xa5 },
                        "start {start} len {len} i {i}"
                    );
                }
            }
        }
        wipe_bytes(&mut []);
    }

    #[test]
    #[cfg(target_arch = "x86_64")]
    fn wipe_bytes_aligns_its_words() {
        use crate::testkit::child::{assert_child_panicked, assert_child_passed, run_child};
        let run = |store| run_child(concat!(module_path!(), "::aligned_child"), &[("FASTFRODO_TEST_STORE", store)]);
        assert_child_passed(&run("wipe"));
        assert_child_panicked(&run("control"), "under the alignment check");
    }

    #[test]
    #[cfg(target_arch = "x86_64")]
    #[ignore = "run by wipe_bytes_aligns_its_words in a child process"]
    fn aligned_child() {
        use crate::testkit::step::aligned_only;
        let Ok(store) = std::env::var("FASTFRODO_TEST_STORE") else { return };
        crate::testkit::guarded::leave_no_core_file();
        let mut buf = [0xa5u8; 6 * WIPE_WORD];
        std::eprintln!("under the alignment check");
        for start in 0..WIPE_WORD {
            let bytes = &mut buf[start..][..4 * WIPE_WORD];
            if store == "wipe" {
                aligned_only(&mut || wipe_bytes(bytes));
            } else {
                // SAFETY: eight bytes of `buf`.
                aligned_only(&mut || unsafe { core::arch::asm!("mov qword ptr [{}], 0", in(reg) bytes.as_mut_ptr()) });
            }
        }
        crate::testkit::child::child_done();
    }

    #[test]
    fn zero_length_is_allowed() {
        let s = SecretBytes::<0>::zeroed();
        assert_eq!(s.expose(), &[0u8; 0]);
        assert!(s.ct_eq(&SecretBytes::<0>::new([])).declassify());
        assert!(SecretBytes::<0>::zeroed().fill_random().is_ok());
    }

    #[test]
    fn ct_eq_semantics() {
        let a = SecretBytes::<32>::new([0x11; 32]);
        let b = SecretBytes::<32>::new([0x11; 32]);
        let mut c = SecretBytes::<32>::new([0x11; 32]);
        c.expose_mut()[31] ^= 0x80;
        assert!(a.ct_eq(&b).declassify());
        assert!(!a.ct_eq(&c).declassify());
    }

    #[test]
    fn fill_random_fills_in_place_and_differs() {
        let (mut a, mut b) = (SecretBytes::<32>::zeroed(), SecretBytes::<32>::zeroed());
        a.fill_random().unwrap();
        b.fill_random().unwrap();
        assert_ne!(a.expose(), &[0u8; 32]);
        assert!(!a.ct_eq(&b).declassify());
        let first = *a.expose();
        a.fill_random().unwrap();
        assert_ne!(a.expose(), &first);
    }

    #[test]
    fn debug_is_redacted() {
        let s = SecretBytes::<4>::new(*b"key!");
        assert_eq!(alloc::format!("{s:?}"), "SecretBytes<4>(<secret>)");
    }

    #[test]
    fn zeroize_clears_in_place() {
        let mut s = SecretBytes::<16>::new([0xa5; 16]);
        s.zeroize();
        assert_eq!(s.expose(), &[0u8; 16]);
    }

    #[test]
    fn drop_zeroizes_the_storage() {
        // The storage stays alive after `drop_in_place`, so reading it is sound.
        let mut slot = core::mem::ManuallyDrop::new(SecretBytes::<24>::new([0x3c; 24]));
        let ptr: *mut SecretBytes<24> = &raw mut *slot;
        // SAFETY: `slot` is initialized and is not used as a `SecretBytes`
        // again after this; only its raw bytes are inspected below.
        unsafe { core::ptr::drop_in_place(ptr) };
        // SAFETY: `SecretBytes<24>` is a `repr(transparent)` `[u8; 24]`;
        // reading the storage as bytes after drop reads initialized `u8`s.
        let bytes: [u8; 24] = unsafe { core::ptr::read(ptr.cast()) };
        assert_eq!(bytes, [0u8; 24]);
    }
}
