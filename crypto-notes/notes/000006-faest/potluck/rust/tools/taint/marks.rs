//! Marks on secret bytes. MemorySanitizer (cfg taint) or Memcheck keeps them, as marks of uninitialised memory.
//!
//! The functions at the end take the place of the C library's. System randomness gets marks. What goes to a
//! file keeps them: they are saved in the directory TAINT_MARKS, under the file's inode number, and come back
//! when any process reads the file. What comes from a socket has none, since the network is public.
//! The clock for time limits is slowed down, because programs run so much slower under these tools.

#![allow(suspicious_runtime_symbol_definitions)]

use std::ffi::{CString, c_int, c_long};
use std::sync::LazyLock;
use std::sync::atomic::{AtomicUsize, Ordering};

#[cfg(taint)]
mod tool {
    unsafe extern "C" {
        fn __msan_partial_poison(start: *const u8, marks: *const u8, length: usize);
        fn __msan_test_shadow(start: *const u8, length: usize) -> isize;
    }

    pub unsafe fn get(start: *const u8, length: usize) -> Vec<u8> {
        // SAFETY: the caller passes a valid range, and only its marks are read.
        (0..length).map(|i| if unsafe { __msan_test_shadow(start.add(i), 1) } < 0 { 0 } else { 0xff }).collect()
    }

    pub unsafe fn set(start: *const u8, marks: &[u8]) {
        // SAFETY: the caller passes a valid range, and only its marks change.
        unsafe { __msan_partial_poison(start, marks.as_ptr(), marks.len()) }
    }
}

#[cfg(not(taint))]
mod tool {
    /// A client request of memcheck.h. Outside Valgrind these instructions change nothing.
    fn request(number: usize, start: *const u8, marks: *const u8, length: usize) {
        let words = [0x4d43_0000 + number, start as usize, marks as usize, length, 0, 0];
        // SAFETY: the rotations add up to 128 bits, and Valgrind writes only to the buffer of marks.
        unsafe {
            std::arch::asm!(
                "rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
                in("rax") words.as_ptr(), inout("rdx") 0usize => _, options(nostack),
            );
        }
    }

    pub unsafe fn get(start: *const u8, length: usize) -> Vec<u8> {
        let mut marks = vec![0; length];
        request(8, start, marks.as_mut_ptr(), length);
        marks
    }

    pub unsafe fn set(start: *const u8, marks: &[u8]) {
        request(9, start, marks.as_ptr(), marks.len());
    }
}

/// Marks `values` as public.
pub fn declassify<T>(values: &[T]) {
    // SAFETY: the range is valid.
    unsafe { tool::set(values.as_ptr().cast(), &vec![0; size_of_val(values)]) }
}

/// Whether any bit of `values` is secret.
#[allow(dead_code)]
pub fn is_tainted<T>(values: &[T]) -> bool {
    // SAFETY: the range is valid.
    unsafe { tool::get(values.as_ptr().cast(), size_of_val(values)) }.iter().any(|&mark| mark != 0)
}

unsafe extern "C" {
    pub fn syscall(number: c_long, ...) -> c_long;
}

const READ: c_long = 0;
pub const WRITE: c_long = 1;
pub const OPEN: c_long = 2;
pub const CLOSE: c_long = 3;
const FSTAT: c_long = 5;
const LSEEK: c_long = 8;
const PREAD: c_long = 17;
const PWRITE: c_long = 18;
const SENDTO: c_long = 44;
const RECVFROM: c_long = 45;
const SETSOCKOPT: c_long = 54;
const CLOCK_GETTIME: c_long = 228;
const GETRANDOM: c_long = 318;

const SLOWDOWN: i64 = 30;

/// Reads or writes the saved marks of the bytes of `file` that end at `end`, by default where it stands.
fn saved_marks(call: c_long, file: c_int, end: Option<i64>, marks: &mut [u8]) {
    static DIRECTORY: LazyLock<String> = LazyLock::new(|| std::env::var("TAINT_MARKS").expect("TAINT_MARKS"));
    let mut status = [0u64; 18];
    // SAFETY: each buffer is as long as its call needs.
    unsafe {
        if syscall(FSTAT, file, status.as_mut_ptr()) != 0 || status[3] & 0o170_000 != 0o100_000 {
            return;
        }
        let start = end.unwrap_or_else(|| syscall(LSEEK, file, 0, 1)) - marks.len() as i64;
        let path = CString::new(format!("{}/{}", *DIRECTORY, status[1])).unwrap();
        let saved = syscall(OPEN, path.as_ptr(), 0o102, 0o600);
        assert!(saved >= 0 && syscall(call, saved, marks.as_mut_ptr(), marks.len(), start) >= 0);
        syscall(CLOSE, saved);
    }
}

/// Passes an unmarked copy of the data to `call`, and returns the marks of what it wrote.
unsafe fn output(data: *const u8, length: usize, call: impl FnOnce(*const u8) -> c_long) -> (isize, Vec<u8>) {
    // SAFETY: the caller passes a valid range.
    let (copy, mut marks) = unsafe { (std::slice::from_raw_parts(data, length).to_vec(), tool::get(data, length)) };
    declassify(&copy);
    let written = call(copy.as_ptr());
    marks.truncate(written.max(0) as usize);
    (written as isize, marks)
}

/// Gives the bytes that a call has read their saved marks.
unsafe fn restore(file: c_int, buffer: *mut u8, count: c_long, start: Option<i64>) -> isize {
    let mut marks = vec![0; count.max(0) as usize];
    saved_marks(PREAD, file, start.map(|start| start + count), &mut marks);
    // SAFETY: the call has filled this range.
    unsafe { tool::set(buffer, &marks) };
    count as isize
}

macro_rules! replace {
    ($(fn $name:ident($($argument:ident: $kind:ty),*) -> $result:ty $body:block)*) => {$(
        #[cfg_attr(taint, unsafe(export_name = concat!("__wrap_", stringify!($name))))]
        #[cfg_attr(not(taint), unsafe(no_mangle))]
        pub unsafe extern "C" fn $name($($argument: $kind),*) -> $result {
            // SAFETY: the caller's buffer has the length that it names.
            unsafe { $body }
        }
    )*};
}

replace! {
    fn getentropy(buffer: *mut u8, length: usize) -> c_int {
        assert_eq!(syscall(GETRANDOM, buffer, length, 0), length as c_long);
        tool::set(buffer, &vec![0xff; length]);
        0
    }
    fn read(file: c_int, buffer: *mut u8, length: usize) -> isize {
        restore(file, buffer, syscall(READ, file, buffer, length), None)
    }
    fn pread64(file: c_int, buffer: *mut u8, length: usize, start: i64) -> isize {
        restore(file, buffer, syscall(PREAD, file, buffer, length, start), Some(start))
    }
    fn write(file: c_int, data: *const u8, length: usize) -> isize {
        let (written, mut marks) = output(data, length, |copy| syscall(WRITE, file, copy, length));
        saved_marks(PWRITE, file, None, &mut marks);
        written
    }
    fn pwrite64(file: c_int, data: *const u8, length: usize, start: i64) -> isize {
        let (written, mut marks) = output(data, length, |copy| syscall(PWRITE, file, copy, length, start));
        saved_marks(PWRITE, file, Some(start + written as i64), &mut marks);
        written
    }
    fn send(socket: c_int, data: *const u8, length: usize, flags: c_int) -> isize {
        let copy = std::slice::from_raw_parts(data, length).to_vec();
        declassify(&copy);
        syscall(SENDTO, socket, copy.as_ptr(), length, flags, 0usize, 0) as isize
    }
    fn recv(socket: c_int, buffer: *mut u8, length: usize, flags: c_int) -> isize {
        // TAINT_FLIP=n alters byte n of what this process receives.
        static FLIP: LazyLock<Option<usize>> = LazyLock::new(|| std::env::var("TAINT_FLIP").ok()?.parse().ok());
        static RECEIVED: AtomicUsize = AtomicUsize::new(0);
        let count = syscall(RECVFROM, socket, buffer, length, flags, 0usize, 0usize);
        let received = std::slice::from_raw_parts_mut(buffer, count.max(0) as usize);
        declassify(received);
        let before = RECEIVED.fetch_add(received.len(), Ordering::Relaxed);
        if let Some(byte) = FLIP.and_then(|at| received.get_mut(at.wrapping_sub(before))) {
            *byte ^= 1;
        }
        count as isize
    }
    fn clock_gettime(clock: c_int, time: *mut [i64; 2]) -> c_int {
        let status = syscall(CLOCK_GETTIME, clock, time);
        if clock == 1 {
            let slowed = ((*time)[0] * 1_000_000_000 + (*time)[1]) / SLOWDOWN;
            *time = [slowed / 1_000_000_000, slowed % 1_000_000_000];
        }
        status as c_int
    }
    fn setsockopt(socket: c_int, level: c_int, option: c_int, value: *const u8, length: u32) -> c_int {
        if (level, option) != (1, 20) {
            return syscall(SETSOCKOPT, socket, level, option, value, length) as c_int;
        }
        // The time limit for reading.
        let [seconds, microseconds] = value.cast::<[i64; 2]>().read().map(|part| part * SLOWDOWN);
        let limit = [seconds + microseconds / 1_000_000, microseconds % 1_000_000];
        syscall(SETSOCKOPT, socket, level, option, limit.as_ptr(), length) as c_int
    }
}
