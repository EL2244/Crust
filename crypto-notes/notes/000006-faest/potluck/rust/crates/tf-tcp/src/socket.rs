//! A TCP stream whose writes do not wait for the peer.
//!
//! Data goes straight to the kernel while it fits. The rest joins a backlog, which a helper thread
//! writes out while the party computes or receives. The helper only copies ciphertext.

use crate::sys;
use std::collections::VecDeque;
use std::io::{self, ErrorKind, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

const POISONED: &str = "no holder of the backlog panics";

/// The time until `deadline`, or an error if it has passed.
pub(crate) fn time_left(deadline: Instant) -> io::Result<Duration> {
    match deadline.saturating_duration_since(Instant::now()) {
        Duration::ZERO => Err(ErrorKind::TimedOut.into()),
        left => Ok(left),
    }
}

/// Reads at least one byte, waiting no longer than the stream's read timeout.
fn read_some(mut stream: &TcpStream, buffer: &mut [u8]) -> io::Result<usize> {
    loop {
        return match stream.read(buffer) {
            Ok(0) => Err(ErrorKind::UnexpectedEof.into()),
            Err(error) if error.kind() == ErrorKind::Interrupted => continue,
            Err(error) if error.kind() == ErrorKind::WouldBlock => Err(ErrorKind::TimedOut.into()),
            result => result,
        };
    }
}

/// Fills `buffer` by `deadline`.
pub(crate) fn read_exact(stream: &TcpStream, buffer: &mut [u8], deadline: Instant) -> io::Result<()> {
    let mut filled = 0;
    while filled < buffer.len() {
        stream.set_read_timeout(Some(time_left(deadline)?))?;
        filled += read_some(stream, &mut buffer[filled..])?;
    }
    Ok(())
}

#[derive(Default)]
struct Backlog {
    chunks: VecDeque<Vec<u8>>,
    /// The bytes in `chunks` and in the chunk that the helper is writing.
    bytes: usize,
    closed: bool,
}

/// What the party and its helper thread share.
struct Common {
    stream: TcpStream,
    backlog: Mutex<Backlog>,
    changed: Condvar,
}

impl Common {
    fn backlog(&self) -> MutexGuard<'_, Backlog> {
        self.backlog.lock().expect(POISONED)
    }

    fn next_chunk(&self) -> Option<Vec<u8>> {
        let idle = |backlog: &mut Backlog| backlog.chunks.is_empty() && !backlog.closed;
        self.changed.wait_while(self.backlog(), idle).expect(POISONED).chunks.pop_front()
    }

    fn write_backlog(&self) {
        while let Some(chunk) = self.next_chunk()
            && (&self.stream).write_all(&chunk).is_ok()
        {
            self.backlog().bytes -= chunk.len();
            self.changed.notify_all();
        }
        self.close(Shutdown::Write);
    }

    fn close(&self, how: Shutdown) {
        // This fails only if the connection is gone already.
        let _ = self.stream.shutdown(how);
        self.backlog().closed = true;
        self.changed.notify_all();
    }
}

pub(crate) struct Socket {
    common: Arc<Common>,
    /// Started when the kernel's buffer first overflows, which for most sessions is never.
    helper: Option<JoinHandle<()>>,
    timeout: Duration,
    backlog_limit: usize,
}

tf_core::spare!(Socket { common, helper, timeout, backlog_limit });

impl Socket {
    pub fn new(stream: TcpStream, timeout: Duration, backlog_limit: usize) -> io::Result<Self> {
        stream.set_read_timeout(Some(timeout))?;
        sys::request_keepalive(&stream);
        if stream.local_addr()?.ip().is_loopback() {
            sys::request_reno(&stream);
        }
        let common = Arc::new(Common { stream, backlog: Mutex::default(), changed: Condvar::new() });
        Ok(Self { common, helper: None, timeout, backlog_limit })
    }

    /// Reads at least one byte. Gives up if `deadline` has passed, or after one timeout of silence.
    pub fn read(&self, buffer: &mut [u8], deadline: Instant) -> io::Result<usize> {
        time_left(deadline)?;
        read_some(&self.common.stream, buffer)
    }

    /// Waits until the backlog is within its limit.
    pub fn await_room(&self) -> io::Result<()> {
        let full = |backlog: &mut Backlog| backlog.bytes > self.backlog_limit && !backlog.closed;
        let waited = self.common.changed.wait_timeout_while(self.common.backlog(), self.timeout, full);
        if waited.expect(POISONED).1.timed_out() { Err(ErrorKind::TimedOut.into()) } else { Ok(()) }
    }

    /// Writes or queues all of `data`.
    pub fn write(&mut self, mut data: &[u8]) -> io::Result<()> {
        let mut backlog = self.common.backlog();
        if backlog.closed {
            return Err(ErrorKind::BrokenPipe.into());
        }
        if backlog.bytes == 0 {
            data = &data[sys::write_without_waiting(&self.common.stream, data)?..];
        }
        if !data.is_empty() {
            if self.helper.is_none() {
                let common = Arc::clone(&self.common);
                self.helper = Some(std::thread::Builder::new().spawn(move || common.write_backlog())?);
            }
            backlog.bytes += data.len();
            backlog.chunks.push_back(data.to_vec());
            drop(backlog);
            self.common.changed.notify_all();
        }
        Ok(())
    }

    /// Ends the connection at once, abandoning the backlog.
    pub fn hang_up(&self) {
        self.common.close(Shutdown::Both);
    }

    /// Gives the helper up to one timeout to deliver the backlog. Whatever arrives meanwhile is
    /// discarded, so that a peer that is doing the same can finish too.
    fn linger(&self) -> io::Result<()> {
        const INTERVAL: Duration = Duration::from_millis(2);
        let deadline = Instant::now() + self.timeout;
        let pending = || matches!(*self.common.backlog(), Backlog { bytes: 1.., closed: false, .. });
        self.common.stream.set_read_timeout(Some(INTERVAL))?;
        let mut discarded = [0; 1 << 16];
        while pending() {
            time_left(deadline)?;
            if read_some(&self.common.stream, &mut discarded).is_err() {
                std::thread::sleep(INTERVAL);
            }
        }
        Ok(())
    }
}

impl Drop for Socket {
    fn drop(&mut self) {
        // The peer is the one to notice if the backlog is lost.
        let _ = self.linger();
        self.hang_up();
        if let Some(helper) = self.helper.take() {
            let _ = helper.join();
        }
    }
}

#[cfg(test)]
#[test]
fn a_quiet_connection_is_soon_probed() {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let [from, to] = [stream.local_addr(), stream.peer_addr()].map(|address| address.unwrap().port());
    let _socket = Socket::new(stream, Duration::from_secs(3600), 0).unwrap();
    // Timer 02 is the keepalive, and it is followed by the hundredths of a second that are left.
    let entry = format!("0100007F:{from:04X} 0100007F:{to:04X} 01 00000000:00000000 02:");
    let table = std::fs::read_to_string("/proc/net/tcp").unwrap();
    assert!(u32::from_str_radix(&table.split_once(&entry).unwrap().1[..8], 16).unwrap() <= 1000);
}

#[cfg(test)]
#[test]
fn an_empty_backlog_is_within_any_limit() {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    Socket::new(stream, Duration::from_secs(1), 0).unwrap().await_room().unwrap();
}

#[cfg(test)]
#[test]
fn a_signal_does_not_end_a_read_and_a_reset_is_no_timeout() {
    use std::os::unix::thread::{JoinHandleExt, RawPthread};
    unsafe extern "C" {
        fn signal(number: i32, handler: extern "C" fn(i32)) -> usize;
        fn pthread_kill(thread: RawPthread, number: i32) -> i32;
    }
    extern "C" fn ignore(_: i32) {}
    const SIGUSR1: i32 = 10;

    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let mut stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let peer = listener.accept().unwrap().0;
    stream.write_all(&[0]).unwrap();
    let reader =
        std::thread::spawn(move || read_exact(&stream, &mut [0], Instant::now() + Duration::from_secs(60)));
    // SAFETY: the handler does nothing, and the thread has not been joined.
    unsafe { signal(SIGUSR1, ignore) };
    for _ in 0..20 {
        std::thread::sleep(Duration::from_millis(5));
        // SAFETY: as above.
        unsafe { pthread_kill(reader.as_pthread_t(), SIGUSR1) };
    }
    // Closing a connection with unread data resets it.
    peer.peek(&mut [0]).unwrap();
    drop(peer);
    assert_eq!(reader.join().unwrap().unwrap_err().kind(), ErrorKind::ConnectionReset);
}

#[cfg(test)]
#[test]
fn waits_are_bounded_and_end_as_soon_as_they_can() {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (mut peer, timeout) = (listener.accept().unwrap().0, Duration::from_secs(40));
    let mut socket = Socket::new(stream, timeout, 0).unwrap();
    assert_eq!(socket.common.stream.read_timeout().unwrap(), Some(timeout));
    peer.write_all(&[0]).unwrap();
    assert_eq!(socket.read(&mut [0], Instant::now()).unwrap_err().kind(), ErrorKind::TimedOut);

    socket.write(&[0]).unwrap();
    assert!(socket.helper.is_none());
    let (large, started) = (vec![0; 50 << 20], Instant::now());
    // The second time, the helper has to be woken.
    for waiting in [1, 0] {
        socket.write(&large).unwrap();
        std::thread::scope(|scope| {
            scope.spawn(|| peer.read_exact(&mut vec![0; waiting + large.len()]).unwrap());
            socket.await_room().unwrap();
        });
    }
    assert!(started.elapsed() < timeout / 2);

    socket.write(&large).unwrap();
    socket.hang_up();
    assert!(socket.write(&[0]).is_err());
}

#[cfg(test)]
#[test]
fn closing_gives_up_on_a_peer_that_does_not_read() {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    Socket::new(stream, Duration::from_millis(100), 0).unwrap().write(&vec![0; 50 << 20]).unwrap();
}
