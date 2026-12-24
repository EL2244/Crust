//! Waiting for the callers of one session, on a port that strangers can reach too.

use crate::handshake::{Handshake, Keys};
use crate::socket::time_left;
use crate::{Config, Connection, MAX_WAITING, STRANGER_TIMEOUT, sys};
use std::io::{self, ErrorKind};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::thread::{self, ScopedJoinHandle};
use std::time::{Duration, Instant};
use tf_net::{Error, Result};

/// Accepts every higher-numbered party of `config`, and hangs up on callers that fail to authenticate.
/// Each handshake has its own thread, so a silent caller holds up nobody else.
pub(crate) fn callers(listener: &TcpListener, config: &Config, deadline: Instant) -> Result<Vec<Connection>> {
    let mut missing: Vec<_> = (config.me() + 1..config.peers.len()).collect();
    let (mut connections, mut last_failure) = (Vec::new(), None::<Error>);
    thread::scope(|scope| {
        let take_call = |awaited: Vec<usize>| -> io::Result<_> {
            let caller = Arc::new(Caller { stream: listener.accept()?.0, greeted: false.into() });
            let (shared, deadline) = (Arc::clone(&caller), deadline.min(Instant::now() + STRANGER_TIMEOUT));
            let thread = thread::Builder::new().spawn_scoped(scope, move || {
                Handshake { stream: &shared.stream, config, deadline }
                    .answer(|peer| awaited.contains(&peer), || shared.greeted.store(true, SeqCst))
            })?;
            Ok(Call { caller, thread })
        };
        let mut calls = Calls(Vec::new());
        loop {
            for call in calls.0.extract_if(.., |call| call.thread.is_finished()) {
                match call.result() {
                    Ok(connection) if missing.contains(&connection.0) => {
                        missing.retain(|&peer| peer != connection.0);
                        connections.push(connection);
                    }
                    Ok(_) => {}
                    Err(failure) => last_failure = Some(failure),
                }
            }
            if missing.is_empty() {
                return Ok(connections);
            }
            if calls.0.len() > MAX_WAITING {
                calls.make_room();
            }
            let Ok(left) = time_left(deadline) else {
                return Err(last_failure.unwrap_or(Error::Io(ErrorKind::TimedOut.into())));
            };
            // While handshakes run, this looks at them again every millisecond.
            if sys::await_connection(listener, if calls.0.is_empty() { left } else { Duration::ZERO }) {
                match take_call(missing.clone()) {
                    Ok(call) => calls.0.push(call),
                    // Strangers may be holding all the file descriptors or threads.
                    Err(_) if !calls.0.is_empty() => calls.make_room(),
                    Err(error) => return Err(error.into()),
                }
            }
        }
    })
}

struct Caller {
    stream: TcpStream,
    /// Whether it has sent a valid hello. An honest caller that is cut off after that may not call again.
    greeted: AtomicBool,
}

/// A caller and the thread that runs its handshake.
struct Call<'scope> {
    caller: Arc<Caller>,
    thread: ScopedJoinHandle<'scope, Result<(usize, Box<Keys>)>>,
}

impl Call<'_> {
    fn result(self) -> Result<Connection> {
        let (peer, keys) = self.thread.join().expect("a handshake does not panic")?;
        Ok((peer, Arc::into_inner(self.caller).expect("the thread has ended").stream, keys))
    }

    fn hang_up(self) {
        // This fails only if the connection is gone already.
        let _ = self.caller.stream.shutdown(Shutdown::Both);
        drop(self.result());
    }
}

/// Calls in progress, oldest first. Dropping this hangs up on them, so that nothing waits for a stranger.
struct Calls<'scope>(Vec<Call<'scope>>);

impl Calls<'_> {
    /// Hangs up on the oldest caller without a valid hello. If most callers have one, they are probably
    /// replaying a recording, and the oldest of those goes instead.
    fn make_room(&mut self) {
        let greeted: Vec<_> = self.0.iter().map(|call| call.caller.greeted.load(SeqCst)).collect();
        let most = 2 * greeted.iter().filter(|&&greeted| greeted).count() > greeted.len();
        let oldest = greeted.iter().position(|&greeted| greeted == most).expect("there is a call");
        self.0.remove(oldest).hang_up();
    }
}

impl Drop for Calls<'_> {
    fn drop(&mut self) {
        self.0.drain(..).for_each(Call::hang_up);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::local_mesh;

    #[test]
    fn the_oldest_caller_of_the_larger_kind_makes_room_and_ties_spare_the_greeted() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        for (greeted, left) in
            [("0011", "011"), ("1100", "110"), ("01110", "0110"), ("10000", "1000"), ("1", "")]
        {
            thread::scope(|scope| {
                let call = |flag| {
                    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
                    let caller = Arc::new(Caller { stream, greeted: (flag == '1').into() });
                    Call { caller, thread: scope.spawn(|| Err(Error::Refused("no handshake"))) }
                };
                let mut calls = Calls(greeted.chars().map(call).collect());
                calls.make_room();
                let flag = |call: &Call| if call.caller.greeted.load(SeqCst) { '1' } else { '0' };
                assert_eq!(calls.0.iter().map(flag).collect::<String>(), left);
            });
        }
    }

    #[test]
    fn a_party_that_calls_twice_is_connected_once() {
        let mesh = local_mesh(3).unwrap();
        let deadline = Instant::now() + Duration::from_secs(20);
        thread::scope(|scope| {
            let accepted = scope.spawn(|| callers(&mesh[0].0, &mesh[0].1, deadline).unwrap());
            let streams =
                [1, 1, 2].map(|party| (party, TcpStream::connect(mesh[0].0.local_addr().unwrap()).unwrap()));
            // Both of party 1's connections are taken while it is still awaited.
            thread::sleep(Duration::from_millis(200));
            for (party, stream) in &streams {
                drop(Handshake { stream, config: &mesh[*party].1, deadline }.call(0));
                thread::sleep(Duration::from_millis(50));
            }
            assert!(accepted.join().unwrap().iter().map(|connection| connection.0).eq([1, 2]));
        });
    }
}
