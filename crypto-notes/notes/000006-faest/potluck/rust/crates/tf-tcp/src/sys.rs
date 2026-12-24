//! The few Linux calls that the standard library does not wrap.

use std::ffi::{c_int, c_short, c_ulong, c_void};
use std::io::{self, ErrorKind};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::time::Duration;

#[repr(C)]
struct PollFd {
    fd: c_int,
    events: c_short,
    returned_events: c_short,
}

unsafe extern "C" {
    fn poll(fds: *mut PollFd, count: c_ulong, milliseconds: c_int) -> c_int;
    fn prctl(option: c_int, ...) -> c_int;
    fn send(fd: c_int, data: *const c_void, length: usize, flags: c_int) -> isize;
    fn setsockopt(fd: c_int, level: c_int, option: c_int, value: *const c_void, length: u32) -> c_int;
}

const IPPROTO_TCP: c_int = 6;
const MSG_DONTWAIT: c_int = 0x40;
const MSG_NOSIGNAL: c_int = 0x4000;
const POLLIN: c_short = 1;
const PR_SET_TIMERSLACK: c_int = 29;
const SOL_SOCKET: c_int = 1;
const SO_KEEPALIVE: c_int = 9;
const TCP_CONGESTION: c_int = 13;
const TCP_KEEPIDLE: c_int = 4;
const TCP_KEEPINTVL: c_int = 5;

/// Stops the kernel from lengthening this thread's sleeps by its default 50 microseconds.
pub(crate) fn request_precise_sleeps() {
    // SAFETY: this option takes one integer and touches no memory.
    unsafe { prctl(PR_SET_TIMERSLACK, 1 as c_ulong) };
}

/// Asks for Reno on this connection. On the loopback interface, the pacing and probing of other
/// congestion controllers such as BBR only add CPU time and noise.
pub(crate) fn request_reno(stream: &TcpStream) {
    // SAFETY: the name is readable for four bytes and the descriptor is open.
    unsafe { setsockopt(stream.as_raw_fd(), IPPROTO_TCP, TCP_CONGESTION, b"reno".as_ptr().cast(), 4) };
}

/// Probes a quiet connection every ten seconds. Otherwise a reader never learns that its peer lost power.
pub(crate) fn request_keepalive(stream: &TcpStream) {
    let options: [(_, _, c_int); 3] =
        [(IPPROTO_TCP, TCP_KEEPIDLE, 10), (IPPROTO_TCP, TCP_KEEPINTVL, 10), (SOL_SOCKET, SO_KEEPALIVE, 1)];
    for (level, option, value) in options {
        // SAFETY: the value is readable for four bytes and the descriptor is open.
        unsafe { setsockopt(stream.as_raw_fd(), level, option, (&raw const value).cast(), 4) };
    }
}

/// Writes as much of `data` as fits in the socket buffer, and returns how much that was.
pub(crate) fn write_without_waiting(stream: &TcpStream, data: &[u8]) -> io::Result<usize> {
    // SAFETY: `data` is readable for its whole length and the descriptor is open.
    let written =
        unsafe { send(stream.as_raw_fd(), data.as_ptr().cast(), data.len(), MSG_DONTWAIT | MSG_NOSIGNAL) };
    usize::try_from(written).or_else(|_| match io::Error::last_os_error() {
        error if matches!(error.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => Ok(0),
        error => Err(error),
    })
}

/// Waits up to `limit` for a connection, and says whether there is one to accept.
pub(crate) fn await_connection(listener: &TcpListener, limit: Duration) -> bool {
    let mut fd = PollFd { fd: listener.as_raw_fd(), events: POLLIN, returned_events: 0 };
    let milliseconds = c_int::try_from(limit.as_millis() + 1).unwrap_or(c_int::MAX);
    // SAFETY: `fd` is one writable `struct pollfd`.
    unsafe { poll(&mut fd, 1, milliseconds) > 0 }
}

#[cfg(test)]
#[test]
fn a_write_takes_what_fits_and_fails_only_on_a_closed_connection() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let write = || write_without_waiting(&stream, &[0; 1 << 16]);
    assert!(write().unwrap() > 0 && (0..10_000).any(|_| write().unwrap() == 0));
    stream.shutdown(std::net::Shutdown::Write).unwrap();
    assert!(write().is_err());
}

#[cfg(test)]
#[test]
fn the_kernel_takes_the_settings() {
    unsafe extern "C" {
        fn getsockopt(fd: c_int, level: c_int, option: c_int, value: *mut c_void, length: *mut u32) -> c_int;
    }
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let _socket = crate::socket::Socket::new(stream.try_clone().unwrap(), Duration::from_secs(1), 0).unwrap();
    let tcp_option = |option| {
        let mut value = [0u8; 4];
        // SAFETY: the value is writable for four bytes and the descriptor is open.
        unsafe { getsockopt(stream.as_raw_fd(), 6, option, value.as_mut_ptr().cast(), &mut 4) };
        value
    };
    assert_eq!([tcp_option(13), tcp_option(5)], [*b"reno", [10, 0, 0, 0]]);
    crate::emulation::Uplink::new(crate::Profile::LAN);
    // SAFETY: option 30 returns the timer slack and touches no memory.
    assert_eq!(unsafe { prctl(30) }, 1);
}
