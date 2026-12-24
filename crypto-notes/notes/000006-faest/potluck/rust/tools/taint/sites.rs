//! What MemorySanitizer reports: each call stack at which a marked value decides a branch or an address
//! becomes a line of code addresses in the file TAINT_SITES.

use crate::marks::{CLOSE, OPEN, WRITE, declassify, is_tainted, syscall};
use std::cell::Cell;
use std::collections::BTreeSet;
use std::ffi::CString;
use std::sync::Mutex;

unsafe extern "C" {
    fn __real_memcmp(a: *const u8, b: *const u8, length: usize) -> i32;
}

/// Whether the site is a call of `memcmp`, and the innermost code addresses of its stack, padded with zeros.
type Site = [usize; 24];

/// The sites that were reported.
static SITES: Mutex<BTreeSet<Site>> = Mutex::new(BTreeSet::new());

thread_local! {
    /// Hashes of recent sites, which keep hot loops away from the lock.
    static RECENT: [Cell<usize>; 1021] = const { [const { Cell::new(0) }; 1021] };
}

/// Takes the place of the sanitizer's report, which would print every occurrence.
#[unsafe(no_mangle)]
#[unsafe(naked)]
extern "C" fn __wrap___msan_warning() {
    std::arch::naked_asm!("mov rdi, [rsp]", "mov rsi, rbp", "xor edx, edx", "jmp {}", sym record)
}

#[sanitize(memory = "off")]
unsafe extern "C" fn record(mut return_address: usize, mut frame: *const [usize; 2], compares: bool) {
    let mut site = Site::default();
    site[0] = compares.into();
    for address in &mut site[1..] {
        *address = return_address - 1;
        // SAFETY: all Rust code keeps frame pointers, and the walk stops where they leave the stack.
        let [outer, caller] = unsafe { *frame };
        if !(1..1 << 20).contains(&outer.wrapping_sub(frame as usize)) {
            break;
        }
        (return_address, frame) = (caller, outer as _);
    }
    let hash = site.iter().fold(0usize, |hash, address| (hash ^ address).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    if RECENT.with(|recent| recent[hash % recent.len()].replace(hash)) != hash
        && SITES.lock().unwrap().insert(site)
    {
        let line = site.map(|address| format!("{address:#x}")).join(" ") + "\n";
        // Code addresses are public, whatever marks their buffer carries.
        declassify(line.as_bytes());
        let path = CString::new(std::env::var("TAINT_SITES").expect("TAINT_SITES")).unwrap();
        // SAFETY: the path ends with a zero, and the line has the given length.
        unsafe {
            let file = syscall(OPEN, path.as_ptr(), 0o2101, 0o600);
            assert_eq!(syscall(WRITE, file, line.as_ptr(), line.len()), line.len() as i64);
            syscall(CLOSE, file);
        }
    }
}

/// Slice equality, which stops at the first difference.
#[unsafe(no_mangle)]
#[unsafe(naked)]
extern "C" fn __wrap_bcmp() {
    std::arch::naked_asm!("mov rcx, [rsp]", "mov r8, rbp", "jmp {}", sym compare)
}

/// Slice ordering, likewise.
#[unsafe(no_mangle)]
#[unsafe(naked)]
extern "C" fn __wrap_memcmp() {
    std::arch::naked_asm!("mov rcx, [rsp]", "mov r8, rbp", "jmp {}", sym compare)
}

#[sanitize(memory = "off")]
unsafe extern "C" fn compare(
    a: *const u8,
    b: *const u8,
    length: usize,
    return_address: usize,
    frame: *const [usize; 2],
) -> i32 {
    // SAFETY: the caller passes two ranges of `length` bytes.
    unsafe {
        if [a, b].iter().any(|&start| is_tainted(std::slice::from_raw_parts(start, length))) {
            record(return_address, frame, true);
        }
        __real_memcmp(a, b, length)
    }
}
