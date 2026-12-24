//! Many sessions at once on one port, for parties that run as servers.
//!
//! A caller first names its session with a route, the hash of the session's context. The route only
//! selects the configuration under which the usual handshake then authenticates the caller.

use crate::emulation::Uplink;
use crate::handshake::Handshake;
use crate::link::TcpLink;
use crate::socket::{read_exact, time_left};
use crate::{Config, MAX_WAITING, Profile, STRANGER_TIMEOUT, check_keys};
use std::collections::hash_map::{Entry, HashMap};
use std::io::{self, ErrorKind, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{Builder, JoinHandle};
use std::time::{Duration, Instant};
use tf_core::shake::tagged_hash;
use tf_net::{Error, Link, Net, Result};

const POISONED: &str = "no holder of the routes panics";

type Route = [u8; 32];

/// An authenticated caller's number and its channel.
type Call = (usize, Box<dyn Link>);

fn route(config: &Config) -> Route {
    tagged_hash("tf-net route", &[&config.context]).bytes()
}

/// One party's end of all its connections. They share one emulated uplink.
pub struct Switchboard {
    profile: Profile,
    uplink: Option<Arc<Uplink>>,
    routes: Mutex<HashMap<Route, (Config, SyncSender<Call>)>>,
    route_added: Condvar,
}

impl Switchboard {
    /// Every configuration that is used with the result must have this `profile`.
    pub fn new(profile: Profile) -> Arc<Self> {
        let uplink = (profile != Profile::LOOPBACK).then(|| Arc::new(Uplink::new(profile)));
        Arc::new(Self { profile, uplink, routes: Mutex::default(), route_added: Condvar::new() })
    }

    /// Answers calls in the background, for as long as the process runs.
    pub fn listen(self: &Arc<Self>, listener: TcpListener) {
        let (board, strangers) = (Arc::clone(self), Arc::new(()));
        std::thread::spawn(move || {
            let mut threads = Vec::<JoinHandle<_>>::new();
            for stream in listener.incoming() {
                threads.extract_if(.., |thread| thread.is_finished()).for_each(|thread| drop(thread.join()));
                match stream {
                    Ok(stream) if Arc::strong_count(&strangers) <= MAX_WAITING => {
                        let (board, place) = (Arc::clone(&board), Arc::clone(&strangers));
                        // Any failure hangs up on the caller, which is all that there is to do.
                        threads.extend(Builder::new().spawn(move || drop((board.answer(stream), place))));
                    }
                    Ok(_) => {}
                    // Probably out of file descriptors.
                    Err(_) => std::thread::sleep(Duration::from_millis(10)),
                }
            }
        });
    }

    fn answer(&self, stream: TcpStream) -> Result<()> {
        let deadline = Instant::now() + STRANGER_TIMEOUT;
        let mut route = Route::default();
        read_exact(&stream, &mut route, deadline)?;

        // The caller may have heard of the session a little earlier than this party.
        let routes = self.routes.lock().expect(POISONED);
        let waited =
            self.route_added.wait_timeout_while(routes, time_left(deadline)?, |r| !r.contains_key(&route));
        let session = waited.expect(POISONED).0.get(&route).cloned();
        let (config, calls) = session.ok_or(Error::Refused("unknown session"))?;

        let callers = config.me() + 1..config.peers.len();
        let (peer, keys) = Handshake { stream: &stream, config: &config, deadline }
            .answer(|peer| callers.contains(&peer), || ())?;
        let link = TcpLink::new(stream, &keys, self.uplink.clone(), &config)?;
        calls.try_send((peer, link)).map_err(|_| Error::Refused("the session takes no more calls"))
    }

    /// Takes calls from the higher-numbered parties of `config` until the result is dropped.
    pub fn expect(&self, config: &Config) -> Result<Calls<'_>> {
        assert_eq!(config.profile, self.profile);
        check_keys(config.peers.iter().flatten())?;
        let (route, (sender, receiver)) = (route(config), sync_channel(MAX_WAITING));
        match self.routes.lock().expect(POISONED).entry(route) {
            Entry::Occupied(_) => return Err(Error::Refused("a session of this name is already connecting")),
            Entry::Vacant(entry) => entry.insert((config.clone(), sender)),
        };
        self.route_added.notify_all();
        Ok(Calls { board: self, route, receiver })
    }

    /// Makes one attempt to reach the lower-numbered party `peer`.
    pub fn call(&self, config: &Config, peer: usize) -> Result<Box<dyn Link>> {
        assert!(config.profile == self.profile && peer < config.me());
        let deadline = Instant::now() + STRANGER_TIMEOUT;
        let mut stream = TcpStream::connect_timeout(&config.peer(peer).address, STRANGER_TIMEOUT)?;
        stream.write_all(&route(config))?;
        let keys = Handshake { stream: &stream, config, deadline }.call(peer)?;
        Ok(TcpLink::new(stream, &keys, self.uplink.clone(), config)?)
    }

    /// Connects to every peer, all of which must do the same within a few seconds.
    ///
    /// The result's meter counts the CPU time of the calling thread.
    pub fn connect(&self, config: &Config) -> Result<Net> {
        let (calls, me) = (self.expect(config)?, config.me());
        let deadline = Instant::now() + 2 * STRANGER_TIMEOUT;
        // One after another, the handshakes of a large and distant group would miss the deadline.
        let mut links: Vec<_> = std::thread::scope(|scope| -> Result<_> {
            let dial = |peer| Builder::new().spawn_scoped(scope, move || self.call(config, peer));
            let threads: Vec<_> = (0..me).map(dial).collect();
            // Every thread is joined before the first error is returned.
            let calls: Vec<Result<_>> =
                threads.into_iter().map(|thread| thread?.join().expect("a call does not panic")).collect();
            calls.into_iter().map(|call| call.map(Some)).collect()
        })?;
        links.resize_with(config.peers.len(), || None);
        while links[me + 1..].iter().any(Option::is_none) {
            let call = calls.receiver.recv_timeout(time_left(deadline)?);
            let (peer, link) = call.map_err(|_| io::Error::from(ErrorKind::TimedOut))?;
            links[peer].get_or_insert(link);
        }
        Ok(Net::new(links, &config.context))
    }
}

/// The authenticated callers of one session, as an endless iterator.
pub struct Calls<'a> {
    board: &'a Switchboard,
    route: Route,
    receiver: Receiver<Call>,
}

impl Iterator for Calls<'_> {
    type Item = Call;

    fn next(&mut self) -> Option<Call> {
        self.receiver.recv().ok()
    }
}

impl Drop for Calls<'_> {
    fn drop(&mut self) {
        self.board.routes.lock().expect(POISONED).remove(&self.route);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::local_mesh;

    fn boards(parties: usize, profile: Profile) -> Vec<(Arc<Switchboard>, Config)> {
        let start = |(listener, config)| {
            let board = Switchboard::new(profile);
            board.listen(listener);
            (board, Config { profile, ..config })
        };
        local_mesh(parties).unwrap().into_iter().map(start).collect()
    }

    /// Runs `party` for every party of each of `sessions` sessions, all at once.
    fn run(boards: &[(Arc<Switchboard>, Config)], sessions: u8, party: impl Fn(u8, Net) + Sync) {
        std::thread::scope(|scope| {
            for (board, config) in boards.iter().rev() {
                for session in 0..sessions {
                    let (config, party) = (Config { context: vec![session], ..config.clone() }, &party);
                    scope.spawn(move || party(session, board.connect(&config).unwrap()));
                }
            }
        });
    }

    #[test]
    fn concurrent_sessions_stay_apart_despite_silent_strangers() {
        let boards = boards(3, Profile::LOOPBACK);
        let _silent: Vec<_> =
            (0..20).map(|_| TcpStream::connect(boards[1].1.peer(0).address).unwrap()).collect();
        run(&boards, 8, |session, mut net| {
            let me = net.me() as u8;
            assert_eq!(net.exchange(&[session, me]).unwrap(), [[session, 0], [session, 1], [session, 2]]);
        });
    }

    #[test]
    fn a_slow_peer_does_not_delay_the_calls_to_the_others() {
        let boards = boards(3, Profile::LOOPBACK);
        let calls = boards[1].0.expect(&boards[1].1).unwrap();
        std::thread::scope(|scope| {
            let caller = scope.spawn(|| boards[2].0.connect(&boards[2].1).is_ok());
            // Party 0 answers only once party 1 has been called.
            let call = calls.receiver.recv_timeout(2 * STRANGER_TIMEOUT).unwrap();
            drop((boards[0].0.expect(&boards[0].1).unwrap().receiver.recv_timeout(STRANGER_TIMEOUT), call));
            assert!(caller.join().unwrap());
        });
    }

    #[test]
    fn sessions_share_the_uplink() {
        let (profile, length) = (Profile::new(80_000_000, Duration::ZERO), 500_000);
        let (boards, started) = (boards(2, profile), Instant::now());
        run(&boards, 4, |_, mut net| drop(net.exchange(&vec![0; length]).unwrap()));
        assert!(started.elapsed() >= profile.transmission_time(4 * length));
    }

    #[test]
    fn a_route_is_not_a_credential() {
        let boards = boards(2, Profile::LOOPBACK);
        let calls = boards[0].0.expect(&boards[0].1).unwrap();
        assert!(boards[0].0.expect(&boards[0].1).is_err());
        let mut config = boards[1].1.clone();
        config.peers[0].as_mut().unwrap().key[0] ^= 1;
        assert!(boards[1].0.call(&config, 0).is_err() && calls.receiver.try_recv().is_err());
    }

    #[test]
    fn calls_arrive_until_the_route_is_given_up() {
        let boards = boards(2, Profile::LOOPBACK);
        for _ in 0..2 {
            let mut calls = boards[0].0.expect(&boards[0].1).unwrap();
            let _link = boards[1].0.call(&boards[1].1, 0).unwrap();
            assert_eq!(calls.next().map(|call| call.0), Some(1));
        }
    }

    #[test]
    fn a_caller_cannot_take_the_listeners_number() {
        let (listener, config) = local_mesh(2).unwrap().remove(0);
        let board = Switchboard::new(Profile::LOOPBACK);
        let _calls = board.expect(&config).unwrap();
        let mut caller = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        caller.write_all(&[&route(&config)[..], &[0; 4 + 1184 + 32]].concat()).unwrap();
        assert!(board.answer(listener.accept().unwrap().0).is_err());
    }

    #[test]
    fn strangers_beyond_the_limit_are_turned_away_at_once() {
        let turned_away = |_| {
            let address = boards(2, Profile::LOOPBACK)[1].1.peer(0).address;
            let call = |_| {
                std::thread::sleep(Duration::from_millis(1));
                TcpStream::connect(address).unwrap()
            };
            let strangers: Vec<_> = (0..=MAX_WAITING).map(call).collect();
            strangers[MAX_WAITING].set_read_timeout(Some(STRANGER_TIMEOUT / 2)).unwrap();
            strangers[MAX_WAITING].peek(&mut [0]).is_ok_and(|bytes| bytes == 0)
        };
        // On a busy machine the first strangers can time out before the last one calls.
        assert!((0..5).any(turned_away));
    }

    #[test]
    fn one_key_for_two_callers_is_refused() {
        let mut config = local_mesh(3).unwrap().remove(0).1;
        config.peers[2] = config.peers[1].clone();
        assert!(matches!(Switchboard::new(Profile::LOOPBACK).expect(&config), Err(Error::Refused(_))));
    }
}
