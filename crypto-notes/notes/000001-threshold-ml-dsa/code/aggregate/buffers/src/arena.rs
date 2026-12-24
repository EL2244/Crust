//! Scratch memory that stays mapped between uses.
//! One arena reserves a large span of address space once and opens it read-write as blocks reach into it.
//! Freed blocks return to the arena's free lists, so later requests reuse the same pages.
//! A request that the arena cannot serve gets a mapping of its own.
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

/// The size of a huge page, 2 MiB. Blocks of this size or more come from the arena's big part.
const HUGE: usize = 2 << 20;
/// Bytes of the arena's big part, which holds blocks of `HUGE` bytes or more.
const BIG: usize = 256 << 30;
/// Bytes of the arena's small part, which holds blocks below `HUGE` bytes.
const SMALL: usize = 4 << 30;
/// A part is opened read-write in steps of this many bytes as blocks first reach into them.
const STEP: usize = 64 << 20;
/// The flag that reserves address space with no memory behind it, where the system has one.
#[cfg(any(target_os = "linux", target_os = "android"))]
const RESERVE: libc::c_int = libc::MAP_NORESERVE;
#[cfg(not(any(target_os = "linux", target_os = "android")))]
const RESERVE: libc::c_int = 0;
/// A reserved span with a big part first and a small part after it, each with its own free list.
struct Arena {
    /// The first address of the span, aligned to `HUGE`.
    base: usize,
    /// The bytes of the big part, at the start of the span.
    big: usize,
    /// The bytes of the whole span.
    span: usize,
    /// Free extents as offset to length: list 0 for small blocks, list 1 for blocks of `HUGE` bytes or more.
    free: [Mutex<BTreeMap<usize, usize>>; 2],
    /// For each list, the offset up to which its part is open read-write.
    /// It changes only under that list's lock.
    open: [AtomicUsize; 2],
}
/// The process's one arena, made at the first `take`. It is `None` when the reservation failed.
static ARENA: OnceLock<Option<Arena>> = OnceLock::new();

/// Reserves `bytes` bytes plus `HUGE` of address space with no access and no commitment.
/// It unlocks the reservation, so that a process under `mlockall` does not fill it when parts open.
/// Returns the first address aligned to `HUGE`, or `None` when the system refuses.
fn map(bytes: usize) -> Option<usize> {
    let len = bytes + HUGE;
    // SAFETY: mmap with a null hint makes a new mapping and touches no memory in use.
    let p = unsafe {
        libc::mmap(
            core::ptr::null_mut(),
            len,
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | RESERVE,
            -1,
            0,
        )
    };
    if p == libc::MAP_FAILED {
        return None;
    }
    // SAFETY: the range is the whole mapping made above, so it starts on a page. Its length is whole huge
    // pages, because the one caller, `new_arena`, asserts that `bytes` is a multiple of `HUGE`. It holds no
    // data yet.
    if !unsafe { unlock(p, len) } {
        // SAFETY: this unmaps the mapping made above, and no address in it has left this function.
        unsafe { libc::munmap(p, len) };
        return None;
    }
    Some((p as usize).next_multiple_of(HUGE))
}
/// Unlocks a range if the process has locked it. `madvise` refuses a locked range, and `munlock` then runs.
/// Returns false when both calls fail.
///
/// # Safety
///
/// `p` and `len` are multiples of the page size.
/// The `len` bytes from `p` lie in a mapping of this process, and the caller may discard their data.
unsafe fn unlock(p: *mut libc::c_void, len: usize) -> bool {
    // SAFETY: the function's contract covers both calls, which act only on the caller's range.
    unsafe { libc::madvise(p, len, libc::MADV_DONTNEED) == 0 || libc::munlock(p, len) == 0 }
}
/// Makes an arena of `big` bytes for large blocks and `small` bytes for small ones, with nothing open yet.
/// Returns `None` when the reservation fails.
fn new_arena(big: usize, small: usize) -> Option<Arena> {
    // Every range that `open_to` opens then starts and ends on a multiple of `HUGE`, so on whole pages.
    assert!(
        big.is_multiple_of(HUGE) && small.is_multiple_of(HUGE) && STEP.is_multiple_of(HUGE),
        "an arena's parts are whole huge pages"
    );
    let base = map(big + small)?;
    Some(Arena {
        base,
        big,
        span: big + small,
        free: [Mutex::new([(big, small)].into()), Mutex::new([(0, big)].into())],
        open: [big.into(), 0.into()],
    })
}
impl Arena {
    /// Opens list `i`'s part read-write up to offset `end`, in steps of `STEP`. If the system refuses, it tries
    /// whole huge pages. The caller holds list `i`'s lock, and `end` lies in that list's part. Returns false
    /// when both tries fail.
    fn open_to(&self, i: usize, end: usize) -> bool {
        let now = self.open[i].load(Relaxed);
        let limit = if i == 1 { self.big } else { self.span };
        if end <= now {
            return true;
        }
        for to in [end.next_multiple_of(STEP).min(limit), end.next_multiple_of(HUGE).min(limit)] {
            let (at, len) = ((self.base + now) as *mut libc::c_void, to - now);
            // SAFETY: `now` and `to` are multiples of `HUGE`, and the range lies in list `i`'s part of the
            // span. It lies past every block of list `i`, whose lock the caller holds, so it holds no data.
            if unsafe { unlock(at, len) && libc::mprotect(at, len, libc::PROT_READ | libc::PROT_WRITE) == 0 }
            {
                self.open[i].store(to, Relaxed);
                return true;
            }
        }
        false
    }
    /// Takes a block of `n` bytes, as `round` gives them, from the first free extent of its list that holds
    /// it. Returns `None` when no extent holds it or the part cannot be opened that far.
    fn take_in(&self, n: usize) -> Option<*mut u8> {
        let i = (n >= HUGE) as usize;
        let mut f = self.free[i].lock().unwrap();
        let (&at, &len) = f.iter().find(|x| *x.1 >= n)?;
        if !self.open_to(i, at + n) {
            return None;
        }
        f.remove(&at);
        if len > n {
            f.insert(at + n, len - n);
        }
        Some((self.base + at) as *mut u8)
    }
}
/// Maps `n` zero bytes of their own, advised for huge pages from `HUGE` bytes on under Linux.
/// It panics when the system refuses.
pub(crate) fn fresh(n: usize) -> *mut u8 {
    // SAFETY: mmap with a null hint makes a new mapping and touches no memory in use.
    let p = unsafe {
        libc::mmap(
            core::ptr::null_mut(),
            n,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        )
    };
    assert!(p != libc::MAP_FAILED, "out of memory");
    #[cfg(target_os = "linux")]
    if n >= HUGE {
        // SAFETY: the range is the mapping just made, and this advice keeps its data.
        unsafe { libc::madvise(p, n, libc::MADV_HUGEPAGE) };
    }
    p as *mut u8
}
/// Rounds a request up to whole huge pages from `HUGE / 2` bytes on, and else to whole 4,096-byte pages.
/// A request of zero bytes gets one page. It panics on overflow.
fn round(bytes: usize) -> usize {
    if bytes >= HUGE / 2 {
        bytes.checked_next_multiple_of(HUGE)
    } else {
        bytes.max(1).checked_next_multiple_of(4096)
    }
    .expect("out of memory")
}

/// Returns a block of at least `bytes` initialised bytes with arbitrary contents, and the size to pass to
/// `give`. The block is aligned to 4,096 bytes, and to `HUGE` from 1 MiB on when it comes from the arena.
pub(crate) fn take(bytes: usize) -> (*mut u8, usize) {
    take_from(ARENA.get_or_init(|| new_arena(BIG, SMALL)).as_ref(), bytes)
}
/// As take, from the given arena or, if it has no room, from the system.
fn take_from(arena: Option<&Arena>, bytes: usize) -> (*mut u8, usize) {
    let n = round(bytes);
    (arena.and_then(|a| a.take_in(n)).unwrap_or_else(|| fresh(n)), n)
}
/// Returns a block to its arena's free list and merges it with free neighbours.
/// A block outside the arena is unmapped.
///
/// # Safety
///
/// `p` and `n` are the pair that one call of `take` returned, or a mapping of `n` bytes from `fresh`.
/// The caller gives the block back once, with all bytes initialised, and does not use it again.
pub(crate) unsafe fn give(p: *mut u8, n: usize) {
    // SAFETY: take serves from this arena alone.
    unsafe { give_to(ARENA.get().and_then(|a| a.as_ref()), p, n) }
}
/// As give, for a block that take_from gave.
///
/// # Safety
///
/// As for give, and the arena is the one that take_from was given.
unsafe fn give_to(arena: Option<&Arena>, p: *mut u8, n: usize) {
    let Some(a) = arena.filter(|a| (a.base..a.base + a.span).contains(&(p as usize))) else {
        // SAFETY: by the contract the block is not used again. It lies in no arena,
        // so `fresh` mapped it with `mmap` of `n` bytes, and this unmaps the same pages.
        unsafe { libc::munmap(p as *mut _, n) };
        return;
    };
    let (mut at, mut len) = (p as usize - a.base, n);
    let mut f = a.free[(n >= HUGE) as usize].lock().unwrap();
    if let Some(next) = f.remove(&(at + len)) {
        len += next
    }
    if let Some((&q, &l)) = f.range(..at).next_back().filter(|&(&q, &l)| q + l == at) {
        at = q;
        len += l
    }
    f.insert(at, len);
}
/// Whether the system gave the arena its space.
#[cfg(test)]
pub(crate) fn stands() -> bool {
    ARENA.get().is_some_and(|a| a.is_some())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Takes a block, writes each byte, and says whether it lies in the arena.
    fn filled(a: Option<&Arena>, bytes: usize, with: u8) -> (*mut u8, usize, bool) {
        let (p, n) = take_from(a, bytes);
        assert!(n >= bytes && (p as usize).is_multiple_of(4096));
        // SAFETY: the block has n writable bytes.
        unsafe { p.write_bytes(with, n) };
        (p, n, a.is_some_and(|a| (a.base..a.base + a.span).contains(&(p as usize))))
    }

    #[test]
    fn a_small_arena_serves_both_parts_and_passes_on_what_it_cannot_hold() {
        let arena = new_arena(2 * HUGE, HUGE).unwrap();
        let a = Some(&arena);
        for (size, fits) in [(HUGE, 2), (HUGE / 4, 4)] {
            let held: Vec<_> = (0..=fits).map(|k| filled(a, size, k as u8 + 1)).collect();
            for (k, &(p, n, inside)) in held.iter().enumerate() {
                assert!(inside == (k < fits) && n == size);
                assert!(!inside || (p as usize - arena.base >= arena.big) == (size < HUGE));
                // SAFETY: the block is held, and was filled.
                assert!(unsafe { core::slice::from_raw_parts(p, n) }.iter().all(|x| *x == k as u8 + 1))
            }
            // The blocks go back out of order, so that they join on both sides.
            for k in (1..=fits).step_by(2).chain((0..=fits).step_by(2)) {
                // SAFETY: each block goes back once.
                unsafe { give_to(a, held[k].0, held[k].1) }
            }
            let whole = if size == HUGE { (0, 2 * HUGE) } else { (2 * HUGE, HUGE) };
            assert_eq!(*arena.free[(size == HUGE) as usize].lock().unwrap(), [whole].into())
        }
    }

    #[test]
    fn with_no_arena_each_block_is_a_new_mapping_of_zeros() {
        for bytes in [0, 5000, HUGE / 2, HUGE + 1] {
            let (p, n, _) = filled(None, bytes, 9);
            assert_eq!(
                n,
                [4096, 8192, HUGE, 2 * HUGE][[0, 5000, HUGE / 2, HUGE + 1].binary_search(&bytes).unwrap()]
            );
            // SAFETY: the block goes back once, and the next is read within its size.
            unsafe {
                give_to(None, p, n);
                let (q, n) = take_from(None, bytes);
                assert!(core::slice::from_raw_parts(q, n).iter().all(|x| *x == 0));
                give_to(None, q, n)
            }
        }
    }
}
