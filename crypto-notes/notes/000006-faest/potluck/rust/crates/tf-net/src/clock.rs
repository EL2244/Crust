//! The Linux clocks that the standard library does not wrap.

use std::ffi::c_int;
use std::time::Duration;

#[cfg(not(target_os = "linux"))]
compile_error!("only Linux is supported");

#[repr(C)]
struct Timespec {
    seconds: i64,
    nanoseconds: i64,
}

unsafe extern "C" {
    fn clock_gettime(clock: c_int, time: *mut Timespec) -> c_int;
}

const CLOCK_MONOTONIC: c_int = 1;
const CLOCK_PROCESS_CPUTIME_ID: c_int = 2;
const CLOCK_THREAD_CPUTIME_ID: c_int = 3;

fn read_clock(clock: c_int) -> Duration {
    let mut time = Timespec { seconds: 0, nanoseconds: 0 };
    // SAFETY: `time` is writable and has the layout of `struct timespec`.
    let status = unsafe { clock_gettime(clock, &mut time) };
    assert_eq!(status, 0, "every Linux kernel has this clock");
    Duration::new(time.seconds as u64, time.nanoseconds as u32)
}

/// A clock that all processes on this machine share.
pub fn machine_time() -> Duration {
    read_clock(CLOCK_MONOTONIC)
}

/// User and system time spent so far by all threads of this process.
pub fn process_cpu_time() -> Duration {
    read_clock(CLOCK_PROCESS_CPUTIME_ID)
}

/// User and system time spent so far by the calling thread.
pub fn thread_cpu_time() -> Duration {
    read_clock(CLOCK_THREAD_CPUTIME_ID)
}
