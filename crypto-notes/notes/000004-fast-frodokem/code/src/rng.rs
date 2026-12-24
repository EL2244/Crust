//! Cryptographically secure random bytes.
//!
//! Every random byte that the crate consumes is read through [`fill`]; one call is a draw. Its
//! source is a process-wide setting with two possible values:
//!
//! - **The default: the kernel.** [`fill`] issues the Linux `getrandom(2)` system call itself
//!   (inline assembly; no libc, no file descriptor, no userspace DRBG, no fallback) with
//!   `flags == 0`, and loops until the buffer is full: it asks again after `EINTR`, continues
//!   after a short read, and fails on any other error, on zero progress, or on a count longer
//!   than requested. The call blocks only until the kernel CSPRNG is first initialized after
//!   boot. The state lives in the kernel, so a forked child never replays its parent's output,
//!   and [`fill`] may be called from any number of threads.
//! - **An installed [`EntropySource`]**, set once at start-up through
//!   [`install_entropy_source`], which states the rules and what the source must guarantee.
//!
//! No other API accepts a randomness source. Under either source, [`fill`] refuses a draw of
//! 12 bytes or more that is all zero, and no bytes of a failed draw may be used.

use core::fmt;
use core::ptr;
use core::sync::atomic::{AtomicPtr, Ordering};

use crate::ct;
use crate::error::OpaqueError;

/// A process-wide source of cryptographically secure random bytes. Its obligations are at
/// [`install_entropy_source`].
pub type EntropySource = fn(&mut [u8]) -> Result<(), OpaqueError>;

/// Why [`install_entropy_source`] refused: the process's source was already settled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum EntropySourceError {
    /// An [`EntropySource`] was installed earlier in this process (possibly
    /// the very same one). It stays in force.
    AlreadyInstalled,
    /// [`fill`] has already been called in this process (directly or through
    /// an operation that draws randomness; even for zero bytes), which fixed
    /// the default as the process's source.
    DefaultInUse,
}

impl fmt::Display for EntropySourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::AlreadyInstalled => "fastfrodo: an entropy source is already installed",
            Self::DefaultInUse => {
                "fastfrodo: the default entropy source has already been used in this process"
            }
        })
    }
}

impl std::error::Error for EntropySourceError {}

/// Makes `source` the process's one source of random bytes, in place of the `getrandom(2)`
/// system call. It is for another route to the kernel's generator, such as the C library's
/// `getrandom`, not for a deterministic source or a userspace DRBG.
///
/// # Errors
///
/// The call succeeds at most once per process, and only before the first draw. It fails with
/// [`EntropySourceError::AlreadyInstalled`] if a source was installed before (even the same
/// function), and with [`EntropySourceError::DefaultInUse`] if [`fill`] has been called, directly
/// or through an operation, even for zero bytes. The source in force then stays. A source cannot
/// be removed or replaced, and a forked child inherits it.
///
/// # Requirements on the source
///
/// The crate's security rests on the function upholding all of these:
///
/// - It fills **every** byte of the buffer with fresh output of a cryptographically secure
///   generator seeded by the operating system and returns `Ok(())`; or it returns
///   `Err(OpaqueError)`, and the operation that asked fails without a retry. The buffer is never
///   empty, has no particular alignment, and may be of any length.
/// - It neither retains nor discloses what it writes.
/// - It is thread-safe and fork-safe: a child process never sees output correlated with its
///   parent's.
/// - It does not call back into this crate, and it does not unwind: a panic propagates through
///   the operation that was drawing.
/// - It returns, though it may block until the system's generator is seeded.
pub fn install_entropy_source(source: EntropySource) -> Result<(), EntropySourceError> {
    SOURCE.install(source)
}

/// Fills `dest` entirely with random bytes from the process's source (see the
/// [module documentation](self)).
///
/// An empty `dest` succeeds without a call of the source, but still settles which source the
/// process uses.
///
/// # Errors
///
/// If the source fails (for the default: the kernel refused the request), or
/// if `dest` is 12 bytes or longer and either source leaves it all zero. The
/// contents of `dest` are then unspecified and must not be used. `dest` is
/// zeroed before the draw, so a source that reports success without writing is
/// refused whatever `dest` held; one that writes a part of `dest` is not. The
/// check reads every byte and reveals only its verdict.
///
/// # Panics
///
/// On aarch64, as [`cpu::try_init`](crate::cpu::try_init) does: the check
/// holds the data-independent-timing mode, on a CPU that meets the floor.
pub fn fill(dest: &mut [u8]) -> Result<(), OpaqueError> {
    let source = SOURCE.resolve();
    if dest.is_empty() {
        return Ok(());
    }
    // For the check below; not a wipe.
    dest.fill(0);
    match source {
        Resolved::Default => fill_from_syscall(dest, sys::getrandom)?,
        Resolved::Installed(source) => source(dest)?,
    }
    #[cfg(target_arch = "aarch64")]
    let _dit = (dest.len() >= ZERO_CHECK_MIN_LEN && crate::cpu::try_init().is_ok())
        .then(crate::cpu::DitGuard::new);
    if dest.len() >= ZERO_CHECK_MIN_LEN && all_zero(dest).declassify() {
        return Err(OpaqueError);
    }
    Ok(())
}

/// The shortest draw that [`fill`] refuses for being all zero: a working source gives such a
/// draw with probability at most `2^-96`.
const ZERO_CHECK_MIN_LEN: usize = 12;

/// Whether every byte is zero. The barrier at each step keeps the bytes out of
/// the vector registers, which [`fill`] does not clear. Out of line, so that
/// the whole test stays inside [`fill`]'s DIT guard.
#[inline(never)]
fn all_zero(bytes: &[u8]) -> ct::Choice {
    let or = |acc, &byte| ct::value_barrier_u64(acc | u64::from(byte));
    ct::is_zero_u64(bytes.iter().fold(0, or))
}

static SOURCE: SourceCell = SourceCell::new();

/// Its address is the value that a [`SourceCell`] holds once the default source is in use. It is
/// no function's entry point, so it cannot be mistaken for an installed [`EntropySource`].
static DEFAULT_MARKER: u8 = 0;

/// Compared, never dereferenced.
#[inline]
fn default_marker() -> *mut () {
    ptr::addr_of!(DEFAULT_MARKER).cast::<()>().cast_mut()
}

/// What a [`SourceCell`] settled on.
enum Resolved {
    /// The raw `getrandom(2)` system call.
    Default,
    /// The function that was installed.
    Installed(EntropySource),
}

/// A write-once choice of source: one atomic word that is null while nothing is decided, then
/// [`default_marker`] or the installed [`EntropySource`] as a raw pointer. The one transition is
/// a compare-exchange away from null. It releases and every reader acquires, so what was
/// initialised before an install is visible to every thread that calls the source.
struct SourceCell {
    word: AtomicPtr<()>,
}

impl SourceCell {
    const fn new() -> Self {
        Self {
            word: AtomicPtr::new(ptr::null_mut()),
        }
    }

    /// Settles the cell on `source` if nothing has settled it yet.
    fn install(&self, source: EntropySource) -> Result<(), EntropySourceError> {
        let before = self.settle(source as *mut ());
        if before.is_null() {
            Ok(())
        } else if before == default_marker() {
            Err(EntropySourceError::DefaultInUse)
        } else {
            Err(EntropySourceError::AlreadyInstalled)
        }
    }

    /// Stores `value` if the word is still null, and returns what the word held: null exactly
    /// when this call settled it. Callers use that value, not `compare_exchange`'s `Ok` or
    /// `Err`, which keeps them within what Kani's model of the operation represents faithfully.
    fn settle(&self, value: *mut ()) -> *mut () {
        self.word
            .compare_exchange(ptr::null_mut(), value, Ordering::AcqRel, Ordering::Acquire)
            .unwrap_or_else(|before| before)
    }

    /// The source to draw from, settling on the default first if nothing has
    /// been decided. Every call on one cell returns the same answer.
    #[inline]
    fn resolve(&self) -> Resolved {
        let mut settled = self.word.load(Ordering::Acquire);
        if settled.is_null() {
            settled = self.settle_on_default();
        }
        if settled == default_marker() {
            return Resolved::Default;
        }
        // SAFETY: the word is non-null and not the marker, and the only other
        // values ever stored into it are `EntropySource` function pointers
        // cast with `as *mut ()` in `install`; converting such a pointer back
        // to the same function-pointer type through a raw pointer (never an
        // integer) is the round trip `core::primitive::fn` documents as sound.
        // The acquire load above (or the acquire in `settle_on_default`) pairs
        // with the release half of the installer's compare-exchange in
        // `settle`, so this is the pointer that was stored, and everything the
        // installer wrote before installing is visible to the call made
        // through it.
        Resolved::Installed(unsafe { core::mem::transmute::<*mut (), EntropySource>(settled) })
    }

    /// Slow path of [`Self::resolve`]: claim the cell for the default source,
    /// or learn what claimed it first. Returns the settled (non-null) word.
    #[cold]
    fn settle_on_default(&self) -> *mut () {
        let before = self.settle(default_marker());
        if before.is_null() {
            default_marker()
        } else {
            before
        }
    }
}

/// Calls `getrandom`, which fills a prefix of its buffer and returns a count or a negated errno,
/// until `dest` is full, with the retries and failures that the module documentation states.
fn fill_from_syscall(
    dest: &mut [u8],
    mut getrandom: impl FnMut(&mut [u8]) -> isize,
) -> Result<(), OpaqueError> {
    let mut filled = 0usize;
    while filled < dest.len() {
        let rest = &mut dest[filled..];
        let ret = getrandom(rest);
        if ret == -sys::EINTR {
            // Interrupted before any byte was delivered; a later signal gives a short read.
            continue;
        }
        // Any other negative value is an errno: fail closed.
        let Ok(n) = usize::try_from(ret) else {
            return Err(OpaqueError);
        };
        // Zero bytes would loop forever, and more than requested breaks the call's contract.
        if n == 0 || n > rest.len() {
            return Err(OpaqueError);
        }
        filled += n;
    }
    Ok(())
}

/// The Linux system call.
mod sys {
    pub(super) const EINTR: isize = 4;

    /// `getrandom(buf, buf.len(), 0)`; returns the raw kernel result: the
    /// number of bytes written, or a negated errno.
    #[cfg(target_arch = "x86_64")]
    pub(super) fn getrandom(buf: &mut [u8]) -> isize {
        const NR_GETRANDOM: usize = 318;
        let ret: isize;
        // SAFETY: this is the x86-64 Linux system-call convention: number in
        // rax, arguments in rdi/rsi/rdx, result in rax; `syscall` itself
        // overwrites rcx (return rip) and r11 (saved rflags), declared as
        // discarded outputs, and rflags is treated as clobbered because the
        // block does not claim `preserves_flags`. The kernel preserves every
        // other register, including all vector state. It writes at most
        // `buf.len()` bytes starting at `buf.as_mut_ptr()`, memory we hold
        // exclusively for the duration of the call; the block is not marked
        // `nomem`/`readonly`, so the compiler assumes exactly such a write.
        // `syscall` does not touch the user stack (`nostack`).
        unsafe {
            core::arch::asm!(
                "syscall",
                inlateout("rax") NR_GETRANDOM => ret,
                in("rdi") buf.as_mut_ptr(),
                in("rsi") buf.len(),
                in("rdx") 0usize,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        ret
    }

    /// `getrandom(buf, buf.len(), 0)`; returns the raw kernel result: the
    /// number of bytes written, or a negated errno.
    #[cfg(target_arch = "aarch64")]
    pub(super) fn getrandom(buf: &mut [u8]) -> isize {
        const NR_GETRANDOM: usize = 278;
        let ret: isize;
        // SAFETY: this is the AArch64 Linux system-call convention: number
        // in x8, arguments in x0..x2, `svc #0`, result in x0. The kernel
        // preserves the other general-purpose registers and the NEON view of
        // v0-v31, but on SVE-capable parts it discards SVE state on every
        // system call: P0-P15, FFR and the bits of Z0-Z31 above 128 come
        // back unspecified (Linux Documentation/arch/arm64/sve.rst). This
        // crate may be built for such CPUs, and the compiler may then keep
        // predicates and wide vectors live across this block, so it declares
        // the C-call clobber set, a superset of what the kernel destroys. A
        // compiler note that FFR is reserved is no reason to narrow it. NZCV
        // is treated as clobbered because `preserves_flags` is not claimed.
        // The kernel writes at most `buf.len()` bytes starting at
        // `buf.as_mut_ptr()`, memory we hold exclusively for the duration of
        // the call; the block is not marked `nomem`/`readonly`, so the
        // compiler assumes exactly such a write. `svc` does not touch the user
        // stack (`nostack`).
        unsafe {
            core::arch::asm!(
                "svc #0",
                in("x8") NR_GETRANDOM,
                inlateout("x0") buf.as_mut_ptr() => ret,
                in("x1") buf.len(),
                in("x2") 0usize,
                clobber_abi("C"),
                options(nostack),
            );
        }
        ret
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    const LEN: usize = 3;
    /// Scripted kernel answers before the fake falls back to "fill it all";
    /// bounds the number of loop iterations to `SCRIPT + 1`.
    const SCRIPT: usize = 3;

    /// For buffers of up to `LEN` bytes and any first `SCRIPT` return values: the loop ends, fails
    /// exactly when a call returned an errno other than EINTR, zero or too large a count, makes
    /// no call after that, and otherwise has every byte written by a call that claimed it.
    #[kani::proof]
    #[kani::unwind(6)]
    fn fill_policy_is_total_and_sound() {
        let len: usize = kani::any_where(|&n| n <= LEN);
        let script: [isize; SCRIPT] = kani::any();
        let mut dest = [0u8; LEN];
        let mut calls = 0usize;
        let mut produced = 0usize;
        let mut violated = false;
        let result = fill_from_syscall(&mut dest[..len], |buf: &mut [u8]| {
            // No call after a contract violation, never an empty request, and
            // each request is for exactly the bytes not yet produced.
            assert!(!violated);
            assert!(!buf.is_empty() && buf.len() == len - produced);
            let ret = if calls < SCRIPT {
                script[calls]
            } else {
                isize::try_from(buf.len()).unwrap()
            };
            calls += 1;
            match usize::try_from(ret) {
                // Mark exactly the bytes a well-behaved kernel would have
                // written (never more than the buffer, whatever `ret` says).
                Ok(n) => {
                    violated |= n == 0 || n > buf.len();
                    let mut i = 0;
                    while i < n && i < buf.len() {
                        buf[i] = 0xff;
                        i += 1;
                    }
                    if !violated {
                        produced += n;
                    }
                }
                Err(_) => violated |= ret != -sys::EINTR,
            }
            ret
        });
        assert!(calls <= SCRIPT + 1);
        assert_eq!(result.is_err(), violated);
        if result.is_ok() {
            let mut i = 0;
            while i < len {
                assert!(dest[i] == 0xff);
                i += 1;
            }
        }
        if len == 0 {
            assert!(result.is_ok() && calls == 0);
        }
    }

    /// Recognisable installed sources: `a` succeeds writing `0xaa`, `b` fails.
    fn source_a(dest: &mut [u8]) -> Result<(), OpaqueError> {
        if let Some(first) = dest.first_mut() {
            *first = 0xaa;
        }
        Ok(())
    }

    fn source_b(_dest: &mut [u8]) -> Result<(), OpaqueError> {
        Err(OpaqueError)
    }

    /// What a cell reports: 0 = the default, 1 = `source_a`, 2 = `source_b`. It calls the function
    /// that the cell hands back, so the pointer round trip is exercised.
    fn observe(cell: &SourceCell) -> u8 {
        match cell.resolve() {
            Resolved::Default => 0,
            Resolved::Installed(source) => {
                let mut probe = [0u8; 1];
                match source(&mut probe) {
                    Ok(()) => {
                        assert!(probe[0] == 0xaa);
                        1
                    }
                    Err(OpaqueError) => 2,
                }
            }
        }
    }

    const OPS: usize = 3;

    /// Over every sequence of `OPS` operations, the first settles the cell and no later one
    /// changes it.
    #[kani::proof]
    #[kani::unwind(4)]
    fn entropy_source_setting_is_write_once() {
        let cell = SourceCell::new();
        // 0 = resolve, 1 = install(source_a), 2 = install(source_b).
        let ops: [u8; OPS] = kani::any();
        kani::assume(ops[0] < 3 && ops[1] < 3 && ops[2] < 3);
        kani::cover!(ops == [0, 1, 2]);
        // What the first operation settled the cell on, in `observe`'s terms.
        let mut settled: Option<u8> = None;
        let mut refused_default_in_use = false;
        let mut refused_already_installed = false;
        let mut i = 0;
        while i < OPS {
            match ops[i] {
                0 => {
                    let seen = observe(&cell);
                    let expected = *settled.get_or_insert(0);
                    assert!(seen == expected);
                }
                which => {
                    let result = cell.install(if which == 1 { source_a } else { source_b });
                    match settled {
                        None => {
                            assert!(result == Ok(()));
                            settled = Some(which);
                        }
                        Some(0) => {
                            assert!(result == Err(EntropySourceError::DefaultInUse));
                            refused_default_in_use = true;
                        }
                        Some(_) => {
                            assert!(result == Err(EntropySourceError::AlreadyInstalled));
                            refused_already_installed = true;
                        }
                    }
                }
            }
            assert!(settled == Some(observe(&cell)));
            i += 1;
        }
        kani::cover!(settled == Some(0));
        kani::cover!(settled == Some(1));
        kani::cover!(settled == Some(2));
        kani::cover!(refused_default_in_use);
        kani::cover!(refused_already_installed);
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use std::vec::Vec;
    use std::{thread, vec};

    use super::*;

    fn assert_random_fill(len: usize) {
        let mut buf = vec![0u8; len];
        fill(&mut buf).expect("getrandom failed");
        if len > 0 {
            // A buffer shorter than 8 bytes may be all zero by chance, so it gets a few tries.
            let mut attempts = 0;
            while buf.iter().all(|&b| b == 0) {
                attempts += 1;
                assert!(len < 8 && attempts < 16, "all-zero output for len {len}");
                fill(&mut buf).expect("getrandom failed");
            }
        }
    }

    #[test]
    fn fills_of_various_sizes() {
        for len in [0usize, 1, 7, 8, 31, 32, 33, 4096, 65_536, 1 << 20] {
            assert_random_fill(len);
        }
    }

    #[test]
    fn large_fill_covers_the_tail() {
        // Both ends and the middle of a large buffer were written.
        let len = (1 << 20) + 12_345;
        let mut buf = vec![0u8; len];
        fill(&mut buf).unwrap();
        assert!(buf[..64].iter().any(|&b| b != 0));
        assert!(buf[len / 2..len / 2 + 64].iter().any(|&b| b != 0));
        assert!(buf[len - 64..].iter().any(|&b| b != 0));
    }

    #[test]
    fn output_is_not_grossly_biased() {
        // Against wiring mistakes, such as filling every other byte or only the first chunk.
        let mut buf = vec![0u8; 65_536];
        fill(&mut buf).unwrap();
        let mut seen = [false; 256];
        for &b in &buf {
            seen[usize::from(b)] = true;
        }
        assert!(seen.iter().all(|&s| s));
    }

    #[test]
    fn all_zero_reads_every_bit() {
        for len in [16, 17, 48, 65] {
            let mut bytes = vec![0u8; len];
            assert!(all_zero(&bytes).declassify());
            for bit in 0..8 * len {
                bytes[bit / 8] = 1 << (bit % 8);
                assert!(!all_zero(&bytes).declassify(), "bit {bit} of {len} bytes");
                bytes[bit / 8] = 0;
            }
            // Equal bytes do not cancel.
            bytes[..2].fill(0x5a);
            assert!(!all_zero(&bytes).declassify());
        }
    }

    /// A fake `getrandom` that replays `script` (one entry per call), writing
    /// `0xA0 + call_number` into the bytes it claims to have produced, and
    /// panics if called more often than scripted.
    fn scripted(script: &[isize]) -> impl FnMut(&mut [u8]) -> isize + '_ {
        let mut calls = 0usize;
        move |buf: &mut [u8]| {
            let ret = *script
                .get(calls)
                .unwrap_or_else(|| panic!("unexpected call #{calls} (len {})", buf.len()));
            #[allow(clippy::cast_possible_truncation)]
            let tag = 0xa0u8.wrapping_add(calls as u8);
            calls += 1;
            if let Ok(n) = usize::try_from(ret) {
                for b in buf.iter_mut().take(n) {
                    *b = tag;
                }
            }
            ret
        }
    }

    #[test]
    fn policy_single_full_read() {
        let mut buf = [0u8; 8];
        assert_eq!(fill_from_syscall(&mut buf, scripted(&[8])), Ok(()));
        assert_eq!(buf, [0xa0; 8]);
    }

    #[test]
    fn policy_empty_buffer_makes_no_call() {
        let mut buf = [0u8; 0];
        assert_eq!(fill_from_syscall(&mut buf, scripted(&[])), Ok(()));
    }

    #[test]
    fn policy_short_reads_continue_where_they_left_off() {
        let mut buf = [0u8; 10];
        assert_eq!(fill_from_syscall(&mut buf, scripted(&[3, 1, 6])), Ok(()));
        assert_eq!(
            buf,
            [0xa0, 0xa0, 0xa0, 0xa1, 0xa2, 0xa2, 0xa2, 0xa2, 0xa2, 0xa2]
        );
    }

    #[test]
    fn policy_eintr_is_retried_without_losing_progress() {
        let eintr = -sys::EINTR;
        let kind = std::io::Error::from_raw_os_error(sys::EINTR as i32).kind();
        assert_eq!(kind, std::io::ErrorKind::Interrupted);
        let mut buf = [0u8; 6];
        assert_eq!(
            fill_from_syscall(&mut buf, scripted(&[eintr, 2, eintr, eintr, 4])),
            Ok(())
        );
        assert_eq!(buf, [0xa1, 0xa1, 0xa4, 0xa4, 0xa4, 0xa4]);
    }

    #[test]
    fn policy_other_errno_fails_immediately() {
        for errno in [
            1isize, 11, /* EAGAIN */
            14, /* EFAULT */
            22, /* EINVAL */
            38, /* ENOSYS */
            4095,
        ] {
            let mut buf = [0u8; 4];
            assert_eq!(
                fill_from_syscall(&mut buf, scripted(&[-errno])),
                Err(OpaqueError),
                "errno {errno}"
            );
        }
        // Also after partial progress: no retry, no success.
        let mut buf = [0u8; 4];
        assert_eq!(
            fill_from_syscall(&mut buf, scripted(&[2, -14])),
            Err(OpaqueError)
        );
    }

    #[test]
    fn policy_zero_progress_is_an_error_not_a_spin() {
        let mut buf = [0u8; 4];
        assert_eq!(
            fill_from_syscall(&mut buf, scripted(&[0])),
            Err(OpaqueError)
        );
        let mut buf = [0u8; 4];
        assert_eq!(
            fill_from_syscall(&mut buf, scripted(&[3, 0])),
            Err(OpaqueError)
        );
    }

    #[test]
    fn policy_overlong_return_is_an_error() {
        let mut buf = [0u8; 4];
        assert_eq!(
            fill_from_syscall(&mut buf, scripted(&[5])),
            Err(OpaqueError)
        );
        let mut buf = [0u8; 4];
        assert_eq!(
            fill_from_syscall(&mut buf, scripted(&[3, 2])),
            Err(OpaqueError)
        );
        let mut buf = [0u8; 4];
        assert_eq!(
            fill_from_syscall(&mut buf, scripted(&[isize::MAX])),
            Err(OpaqueError)
        );
    }

    /// Two recognisable, infallible sources and a failing one.
    #[allow(clippy::unnecessary_wraps)] // the signature is `EntropySource`'s
    fn source_aa(dest: &mut [u8]) -> Result<(), OpaqueError> {
        dest.fill(0xaa);
        Ok(())
    }

    #[allow(clippy::unnecessary_wraps)] // the signature is `EntropySource`'s
    fn source_bb(dest: &mut [u8]) -> Result<(), OpaqueError> {
        dest.fill(0xbb);
        Ok(())
    }

    fn source_failing(dest: &mut [u8]) -> Result<(), OpaqueError> {
        dest.fill(0xee);
        Err(OpaqueError)
    }

    /// What `cell` hands out, identified by behaviour rather than by comparing
    /// function addresses: `None` for the default, else the byte the installed
    /// source writes (or `0xee` for the failing one).
    fn resolved_tag(cell: &SourceCell) -> Option<u8> {
        match cell.resolve() {
            Resolved::Default => None,
            Resolved::Installed(source) => {
                let mut probe = [0u8; 4];
                match source(&mut probe) {
                    Ok(()) => {
                        assert!(probe == [0xaa; 4] || probe == [0xbb; 4], "{probe:x?}");
                        Some(probe[0])
                    }
                    Err(OpaqueError) => Some(0xee),
                }
            }
        }
    }

    #[test]
    fn cell_install_before_use_takes_effect_and_is_final() {
        let cell = SourceCell::new();
        assert_eq!(cell.install(source_aa), Ok(()));
        assert_eq!(resolved_tag(&cell), Some(0xaa));
        assert_eq!(
            cell.install(source_aa),
            Err(EntropySourceError::AlreadyInstalled),
            "re-installing even the same source is refused"
        );
        assert_eq!(
            cell.install(source_bb),
            Err(EntropySourceError::AlreadyInstalled)
        );
        assert_eq!(
            cell.install(source_failing),
            Err(EntropySourceError::AlreadyInstalled)
        );
        for _ in 0..3 {
            assert_eq!(
                resolved_tag(&cell),
                Some(0xaa),
                "the first source stays in force"
            );
        }
    }

    #[test]
    fn cell_use_before_install_fixes_the_default() {
        let cell = SourceCell::new();
        assert_eq!(resolved_tag(&cell), None);
        assert_eq!(
            cell.install(source_aa),
            Err(EntropySourceError::DefaultInUse)
        );
        assert_eq!(
            cell.install(source_bb),
            Err(EntropySourceError::DefaultInUse)
        );
        assert_eq!(
            resolved_tag(&cell),
            None,
            "a refused install changes nothing"
        );
    }

    #[test]
    fn cell_default_resolution_is_stable() {
        let cell = SourceCell::new();
        for _ in 0..4 {
            assert_eq!(resolved_tag(&cell), None);
        }
    }

    #[test]
    fn cells_are_independent_and_the_marker_is_not_a_source() {
        let a = SourceCell::new();
        let b = SourceCell::new();
        assert_eq!(resolved_tag(&a), None);
        assert_eq!(b.install(source_bb), Ok(()));
        assert_eq!(resolved_tag(&a), None);
        assert_eq!(resolved_tag(&b), Some(0xbb));
        // The marker is a data address, distinct from every function's.
        for f in [source_aa, source_bb, source_failing] {
            assert_ne!(f as *mut (), default_marker());
        }
        assert!(!default_marker().is_null());
    }

    #[test]
    fn cell_settles_exactly_once_under_races() {
        use std::sync::Barrier;

        const READERS: usize = 8;
        for round in 0..200 {
            let cell = SourceCell::new();
            let barrier = Barrier::new(READERS + 2);
            let (reads, installs) = thread::scope(|s| {
                let readers: Vec<_> = (0..READERS)
                    .map(|_| {
                        s.spawn(|| {
                            barrier.wait();
                            resolved_tag(&cell)
                        })
                    })
                    .collect();
                let installers: Vec<_> = [source_aa as EntropySource, source_bb]
                    .into_iter()
                    .map(|f| {
                        let (barrier, cell) = (&barrier, &cell);
                        s.spawn(move || {
                            barrier.wait();
                            cell.install(f)
                        })
                    })
                    .collect();
                let reads: Vec<Option<u8>> =
                    readers.into_iter().map(|h| h.join().unwrap()).collect();
                let installs: Vec<Result<(), EntropySourceError>> =
                    installers.into_iter().map(|h| h.join().unwrap()).collect();
                (reads, installs)
            });
            let settled = resolved_tag(&cell);
            assert!(
                reads.iter().all(|&r| r == settled),
                "round {round}: readers disagree: {reads:?}, finally {settled:?}"
            );
            let winners = installs.iter().filter(|r| r.is_ok()).count();
            match settled {
                None => assert_eq!(
                    installs,
                    [Err(EntropySourceError::DefaultInUse); 2],
                    "round {round}: default won, so both installs saw it"
                ),
                Some(tag) => {
                    assert_eq!(winners, 1, "round {round}: {installs:?}");
                    let (won, lost) = if tag == 0xaa { (0, 1) } else { (1, 0) };
                    assert_eq!(installs[won], Ok(()), "round {round}");
                    assert_eq!(
                        installs[lost],
                        Err(EntropySourceError::AlreadyInstalled),
                        "round {round}"
                    );
                }
            }
        }
    }

    #[test]
    fn entropy_source_error_messages() {
        use std::string::ToString;
        assert!(
            EntropySourceError::AlreadyInstalled
                .to_string()
                .contains("already installed")
        );
        assert!(
            EntropySourceError::DefaultInUse
                .to_string()
                .contains("already been used")
        );
    }

    /// The slow path of `resolve` returns the word that settled the cell: the marker where the
    /// call itself settles it, and the source where an install came first.
    #[test]
    fn cell_slow_path_returns_settled_word() {
        let cell = SourceCell::new();
        for _ in 0..2 {
            assert_eq!(cell.settle_on_default(), default_marker());
        }
        let cell = SourceCell::new();
        let source: EntropySource = source_aa;
        assert_eq!(cell.install(source), Ok(()));
        assert_eq!(cell.settle_on_default(), source as *mut ());
    }

    // One child process per case, because the process-wide setting is settled once.
    mod process_wide {
        use std::sync::atomic::{AtomicUsize, Ordering};

        use crate::testkit::child::{assert_child_passed, child_done, is_child, run_child};

        use super::*;

        static CALLS: AtomicUsize = AtomicUsize::new(0);

        fn failing_source(dest: &mut [u8]) -> Result<(), OpaqueError> {
            CALLS.fetch_add(1, Ordering::SeqCst);
            dest.fill(0xee);
            Err(OpaqueError)
        }

        #[test]
        #[ignore = "run by install_after_use_is_refused in a child process"]
        fn child_use_before_install() {
            if !is_child() {
                return;
            }
            // Even an empty draw settles the process on the default, which stays in force.
            fill(&mut []).unwrap();
            let refused = install_entropy_source(failing_source);
            assert_eq!(refused, Err(EntropySourceError::DefaultInUse));
            assert_eq!(fill(&mut [0; 32]), Ok(()));
            assert_eq!(CALLS.load(Ordering::SeqCst), 0);
            child_done();
        }

        #[test]
        #[ignore = "run by failing_source_fails_every_consumer in a child process"]
        fn child_failing_source() {
            use crate::frodo;
            use crate::frodo::ephemeral;
            if !is_child() {
                return;
            }
            assert_eq!(install_entropy_source(failing_source), Ok(()));
            assert_eq!(fill(&mut [0; 16]), Err(OpaqueError));
            assert_eq!(CALLS.load(Ordering::SeqCst), 1, "consulted once per draw, never retried");
            let (alg, eph) = (&frodo::FRODO_640_AES, &ephemeral::EFRODO_640_AES);
            let ek = frodo::EncapsulationKey::from_bytes(alg, &[7; 9616]).unwrap();
            let once = || ephemeral::EncapsulationKey::from_bytes(eph, &[7; 9616]).unwrap();
            assert!(frodo::DecapsulationKey::generate(alg).is_err());
            assert!(ek.encapsulate().is_err());
            assert!(ek.encapsulate_with(|_| unreachable!()).is_err());
            assert!(ephemeral::DecapsulationKey::generate(eph).is_err());
            assert!(once().encapsulate().is_err());
            assert!(once().encapsulate_with(|_| unreachable!()).is_err());
            assert_eq!(CALLS.load(Ordering::SeqCst), 7, "each refusal is the source's");
            assert_eq!(fill(&mut []), Ok(()));
            child_done();
        }

        #[test]
        fn the_system_call_has_no_flags() {
            run(concat!(module_path!(), "::child_no_flags"));
        }

        /// Draws under a filter that fails `getrandom` if its third argument is not zero.
        #[test]
        #[ignore = "run by the_system_call_has_no_flags in a child process"]
        fn child_no_flags() {
            use core::ffi::{c_int, c_long};
            #[repr(C)]
            struct Step(u16, u8, u8, u32);
            #[repr(C)]
            struct Program(u16, *const Step);
            unsafe extern "C" {
                fn prctl(option: c_int, ...) -> c_int;
                fn syscall(number: c_long, ...) -> c_long;
            }
            const NUMBER: u32 = if cfg!(target_arch = "x86_64") { 318 } else { 278 };
            const LOAD: u16 = 0x20;
            const IF_EQUAL: u16 = 0x15;
            const RETURN: u16 = 0x06;
            // The number of the call is at offset 0 of `seccomp_data`, and the flags at 32.
            let steps = [
                Step(LOAD, 0, 0, 0),
                Step(IF_EQUAL, 0, 3, NUMBER),
                Step(LOAD, 0, 0, 32),
                Step(IF_EQUAL, 1, 0, 0),
                Step(RETURN, 0, 0, 0x0005_0001),
                Step(RETURN, 0, 0, 0x7fff_0000),
            ];
            if !is_child() {
                return;
            }
            // SAFETY: PR_SET_NO_NEW_PRIVS and PR_SET_SECCOMP, which reads the program, and a
            // `getrandom` into one byte.
            unsafe {
                let program = Program(steps.len() as u16, steps.as_ptr());
                if prctl(38, 1usize, 0usize, 0usize, 0usize) == 0 && prctl(22, 2usize, &raw const program) == 0 {
                    let mut byte = 0u8;
                    assert_eq!(syscall(NUMBER.into(), &raw mut byte, 1usize, 1usize), -1, "control");
                    assert_eq!(fill(&mut [0; 32]), Ok(()));
                } else {
                    crate::testkit::child::note_unexercised("seccomp", "the flags of getrandom");
                }
            }
            child_done();
        }

        fn run(name: &str) {
            assert_child_passed(&run_child(name, &[]));
        }

        #[test]
        fn install_after_use_is_refused() {
            run(concat!(module_path!(), "::child_use_before_install"));
        }

        #[test]
        #[ignore = "run by silent_source_fails_draws_of_12_bytes_or_more in a child process"]
        fn child_silent_source() {
            if !is_child() {
                return;
            }
            // Silent, but for the last byte of a 33-byte draw.
            let source: EntropySource = |dest| {
                if let Ok([.., last]) = <&mut [u8; 33]>::try_from(dest) {
                    *last = 1;
                }
                Ok(())
            };
            assert_eq!(install_entropy_source(source), Ok(()));
            assert_eq!(fill(&mut [0; 33]), Ok(()));

            // What the buffer held does not pass for a draw.
            for len in [12, 13, 16, 32, 1024] {
                assert_eq!(fill(&mut vec![0xee; len]), Err(OpaqueError), "{len} bytes");
            }
            let mut short = [0xee; 11];
            assert_eq!((fill(&mut short), short), (Ok(()), [0; 11]));

            let frodo = &crate::frodo::FRODO_640_AES;
            assert!(crate::frodo::DecapsulationKey::generate(frodo).is_err());
            let ek = crate::frodo::EncapsulationKey::from_bytes(frodo, &[7; 9616]).unwrap();
            assert!(ek.encapsulate().is_err());
            child_done();
        }

        #[test]
        fn silent_source_fails_draws_of_12_bytes_or_more() {
            run(concat!(module_path!(), "::child_silent_source"));
        }

        #[test]
        #[ignore = "run by frodo_refuses_a_draw_that_stops_early in a child process"]
        fn child_short_source() {
            use crate::frodo;
            use crate::frodo::ephemeral;
            if !is_child() {
                return;
            }
            let source: EntropySource = |dest| {
                dest.iter_mut().take(32).for_each(|b| *b = 0x5a);
                Ok(())
            };
            assert_eq!(install_entropy_source(source), Ok(()));
            assert_eq!(fill(&mut [0; 112]), Ok(()));
            let (alg, eph) = (&frodo::FRODO_640_AES, &ephemeral::EFRODO_640_AES);
            assert!(frodo::DecapsulationKey::generate(alg).is_err());
            assert!(ephemeral::DecapsulationKey::generate(eph).is_err());
            let ek = frodo::EncapsulationKey::from_bytes(alg, &[7; 9616]).unwrap();
            assert!(ek.encapsulate().is_err());
            let ek = ephemeral::EncapsulationKey::from_bytes(eph, &[7; 9616]).unwrap();
            assert!(ek.encapsulate_with(|_| unreachable!()).is_err());
            child_done();
        }

        #[test]
        fn frodo_refuses_a_draw_that_stops_early() {
            run(concat!(module_path!(), "::child_short_source"));
        }

        #[test]
        fn failing_source_fails_every_consumer() {
            run(concat!(module_path!(), "::child_failing_source"));
        }
    }
}
