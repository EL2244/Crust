//! Memory beside a guard page, for a test of where a routine stops reading.

use core::ffi::{c_int, c_void};

unsafe extern "C" {
    fn mmap(a: *mut c_void, l: usize, p: c_int, f: c_int, d: c_int, o: i64) -> *mut c_void;
    pub(crate) fn mprotect(a: *mut c_void, l: usize, p: c_int) -> c_int;
    fn munmap(a: *mut c_void, l: usize) -> c_int;
    fn setrlimit(r: c_int, l: *const [u64; 2]) -> c_int;
    safe fn getpagesize() -> c_int;
}

/// Bytes of a page.
pub(crate) fn page() -> usize {
    getpagesize() as usize
}

pub(crate) const PROT_NONE: c_int = 0;
pub(crate) const PROT_READ_WRITE: c_int = 3;
const MAP_PRIVATE_ANONYMOUS: c_int = 0x22;

/// Writable memory with a page of no access on each side.
pub(crate) struct GuardedRegion {
    start: *mut u8,
    len: usize,
}

impl GuardedRegion {
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        let len = capacity.max(1).next_multiple_of(page());
        // SAFETY: a new anonymous mapping, of which this value holds the only pointer.
        unsafe {
            let all = mmap(
                core::ptr::null_mut(),
                len + 2 * page(),
                PROT_READ_WRITE,
                MAP_PRIVATE_ANONYMOUS,
                -1,
                0,
            );
            assert!(all as isize != -1, "mmap failed");
            let start = all.cast::<u8>().add(page());
            assert_eq!(mprotect(all, page(), PROT_NONE), 0);
            assert_eq!(mprotect(start.add(len).cast(), page(), PROT_NONE), 0);
            Self { start, len }
        }
    }

    /// `len` bytes that end where the trailing guard page starts.
    pub(crate) fn before_guard(&mut self, len: usize) -> &mut [u8] {
        assert!(len <= self.len);
        // SAFETY: the bytes lie in the writable part, borrowed through `self`.
        unsafe { core::slice::from_raw_parts_mut(self.start.add(self.len - len), len) }
    }

    /// `len` bytes that start where the leading guard page ends.
    pub(crate) fn after_guard(&mut self, len: usize) -> &mut [u8] {
        assert!(len <= self.len);
        // SAFETY: the bytes lie in the writable part, borrowed through `self`.
        unsafe { core::slice::from_raw_parts_mut(self.start, len) }
    }
}

impl Drop for GuardedRegion {
    fn drop(&mut self) {
        // SAFETY: the whole mapping `with_capacity` made, which nothing borrows any more.
        unsafe { munmap(self.start.sub(page()).cast(), self.len + 2 * page()) };
    }
}

/// Sets this process's limit on core files to zero, for a child that a fault has to kill.
pub(crate) fn leave_no_core_file() {
    const RLIMIT_CORE: c_int = 4;
    // SAFETY: the `struct rlimit` of a 64-bit Linux, which the call only reads.
    assert_eq!(unsafe { setrlimit(RLIMIT_CORE, &[0; 2]) }, 0);
}

mod tests {
    use super::{GuardedRegion, leave_no_core_file};
    use crate::testkit::child::{assert_child_passed, child_done, run_child};

    const READ_ENV_VAR: &str = "FASTFRODO_TEST_GUARD_PAGE_READ";

    /// Fails if [`assert_child_passed`] accepts a child that reads the byte behind
    /// `before_guard(len)` or the one ahead of `after_guard(len)`, or refuses one that reads the
    /// region's byte beside it, at a `len` of 0, 1 or 64.
    #[test]
    fn read_of_guard_page_kills_child() {
        let child = concat!(module_path!(), "::guard_page_read_child");
        for place in ["before_guard", "after_guard"] {
            for len in [0, 1, 64] {
                for past in [0, 1] {
                    let read = std::format!("{place} {len} {past}");
                    let run = run_child(child, &[(READ_ENV_VAR, &read)]);
                    let passed = std::panic::catch_unwind(|| assert_child_passed(&run)).is_ok();
                    assert_eq!(passed, past == 0, "{read}");
                }
            }
        }
    }

    #[test]
    #[ignore = "run by read_of_guard_page_kills_child in a child process"]
    fn guard_page_read_child() {
        let Ok(read) = std::env::var(READ_ENV_VAR) else {
            return;
        };
        let mut words = read.split(' ');
        let place = words.next().unwrap();
        let mut number = || words.next().unwrap().parse::<usize>().unwrap();
        let (len, past) = (number(), number());
        let mut region = GuardedRegion::with_capacity(len);
        let at = match place {
            "before_guard" => region.before_guard(len).as_ptr_range().end.addr() - 1 + past,
            _ => region.after_guard(len).as_ptr().addr() - past,
        };
        leave_no_core_file();
        // Ahead of the read, so that the child's status alone shows it.
        child_done();
        // SAFETY: a byte of the anonymous mapping in `region`, a zero where it can be read.
        unsafe { region.start.with_addr(at).read_volatile() };
    }
}
