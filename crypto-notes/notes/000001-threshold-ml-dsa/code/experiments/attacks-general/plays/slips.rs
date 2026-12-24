//! The switch that slips.py builds into a copy of the source. Each call stands for one line of a loop or one test, and computes what
//! that line computes, unless the variable SLIP holds its number. The file that SLIP_LOG names takes the numbers of the
//! calls that ran, and of those at which the slip may give another value. Nothing here allocates.
use core::ffi::{c_char, c_int, c_void};
use core::ops::{BitAnd, BitOr, BitXor};
use core::sync::atomic::{AtomicI32, AtomicU8, AtomicU32, Ordering::Relaxed};

unsafe extern "C" {
    fn getenv(name: *const c_char) -> *const c_char;
    fn atoi(text: *const c_char) -> c_int;
    fn open(path: *const c_char, flags: c_int, ...) -> c_int;
    fn write(file: c_int, bytes: *const c_void, count: usize) -> isize;
}

const UNREAD: u32 = u32::MAX;
static CHOSEN: AtomicU32 = AtomicU32::new(UNREAD);
static LOG: AtomicI32 = AtomicI32::new(-1);
static SEEN: [AtomicU8; 1 << 16] = [const { AtomicU8::new(0) }; 1 << 16];

#[cold]
fn note(id: u32, level: u8) {
    if CHOSEN.load(Relaxed) == UNREAD {
        let (slip, log) = unsafe { (getenv(c"SLIP".as_ptr()), getenv(c"SLIP_LOG".as_ptr())) };
        // Linux's flags for writing at the end of a file that exists.
        LOG.store(if log.is_null() { -1 } else { unsafe { open(log, 0o2001) } }, Relaxed);
        CHOSEN.store(if slip.is_null() { 0 } else { unsafe { atoi(slip) as u32 } }, Relaxed);
    }
    SEEN[id as usize].fetch_max(level, Relaxed);
    let entry = [id as u8, (id >> 8) as u8, level];
    if LOG.load(Relaxed) >= 0 {
        unsafe { write(LOG.load(Relaxed), entry.as_ptr().cast(), 3) };
    }
}

/// Notes the call, and tells whether this slip is switched on.
#[inline(always)]
fn on(id: u32, differs: bool) -> bool {
    if SEEN[id as usize].load(Relaxed) <= differs as u8 {
        note(id, 1 + differs as u8);
    }
    CHOSEN.load(Relaxed) == id
}

/// "x &= v", or with the slip "x = v".
#[inline(always)]
pub fn and<T: Copy + PartialEq + BitAnd<Output = T>>(id: u32, x: T, v: T) -> T {
    if on(id, x & v != v) { v } else { x & v }
}

/// "x |= v", or with the slip "x = v", or with the slip of the next number "x ^= v".
#[inline(always)]
pub fn or<T: Copy + PartialEq + BitOr<Output = T> + BitXor<Output = T>>(id: u32, x: T, v: T) -> T {
    let (last, cancel) = (on(id, x | v != v), on(id + 1, x | v != x ^ v));
    if last {
        v
    } else if cancel {
        x ^ v
    } else {
        x | v
    }
}

/// "if c { x = v }", or with the slip "x = if c { v } else { !v }".
#[inline(always)]
pub fn set(id: u32, x: bool, c: bool, v: bool) -> bool {
    if on(id, !c && x == v) {
        c == v
    } else if c {
        v
    } else {
        x
    }
}

/// The test that a flag still stands, which the slip takes as passed.
#[inline(always)]
pub fn stands(id: u32, up: bool) -> bool {
    on(id, !up) || up
}

/// Whether a flag that has fallen is put back, which the slip alone does.
#[inline(always)]
pub fn resets(id: u32, fallen: bool) -> bool {
    on(id, fallen)
}

/// The flag at the start of a pass, which the slip puts back to its first value.
#[inline(always)]
pub fn restart<T: Copy + PartialEq>(id: u32, x: T, first: T) -> T {
    if on(id, x != first) { first } else { x }
}

/// One cause of a refusal, which the slip takes as false.
#[inline(always)]
pub fn refuses(id: u32, cause: bool) -> bool {
    !on(id, cause) && cause
}
