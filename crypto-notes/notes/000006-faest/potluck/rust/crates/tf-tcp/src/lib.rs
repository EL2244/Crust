//! Parties as separate processes, connected by encrypted TCP channels.
//!
//! This is one implementation of [`Link`], made for measurements; no protocol depends on it.
//! `docs/protocols/channels.md` specifies the handshake and the record format.

mod accept;
mod emulation;
mod gcm;
mod handshake;
mod link;
mod socket;
mod switchboard;
mod sys;

pub use emulation::Profile;
pub use switchboard::{Calls, Switchboard};

use emulation::Uplink;
use handshake::{Handshake, Keys};
use link::TcpLink;
use socket::time_left;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::Arc;
use std::time::{Duration, Instant};
use tf_core::ct;
use tf_net::{Error, Link, Net, Result, meter};

/// A secret that one pair of parties agreed on beforehand, and that nobody else knows.
pub type ChannelKey = [u8; 32];

/// How long a caller has to authenticate.
const STRANGER_TIMEOUT: Duration = Duration::from_secs(3);

/// The most callers that may be in the middle of a handshake, or be waiting for one session.
const MAX_WAITING: usize = 256;

/// Another party.
#[derive(Clone)]
pub struct Peer {
    /// Where it listens.
    pub address: SocketAddr,
    /// The key shared with it.
    pub key: ChannelKey,
}

/// One party's description of a session.
#[derive(Clone)]
pub struct Config {
    /// `peers[j]` is party `j`; the only `None` marks this party.
    pub peers: Vec<Option<Peer>>,
    /// What the session is for. Parties connect only if they agree on it. It must list the members,
    /// as [`Net::new`] requires. That also keeps a party from being connected to itself in another session.
    pub context: Vec<u8>,
    /// The network to emulate. Parties connect only if they agree on it.
    pub profile: Profile,
    /// How long to wait for the peers to connect, and later for any one record.
    pub timeout: Duration,
    /// How many bytes may be queued for one peer before the next `send` waits for that peer to
    /// read. A single message of any size is accepted.
    pub backlog_limit: usize,
}

impl Config {
    /// No emulation, a timeout of two minutes and a backlog limit of 256 MiB.
    pub fn new(peers: Vec<Option<Peer>>, context: &[u8]) -> Self {
        let timeout = Duration::from_secs(120);
        Self {
            peers,
            context: context.to_vec(),
            profile: Profile::LOOPBACK,
            timeout,
            backlog_limit: 256 << 20,
        }
    }

    fn me(&self) -> usize {
        self.peers.iter().position(Option::is_none).expect("no entry marks this party")
    }

    fn peer(&self, party: usize) -> &Peer {
        self.peers[party].as_ref().expect("two entries mark this party")
    }
}

/// Fails unless each of one party's `peers` has a key of its own.
pub fn check_keys<'a>(peers: impl Iterator<Item = &'a Peer>) -> Result<()> {
    let keys: Vec<_> = peers.map(|peer| &peer.key).collect();
    if (0..keys.len()).any(|i| keys[..i].iter().any(|&earlier| ct::eq(keys[i], earlier))) {
        return Err(Error::Refused("two peers have the same channel key, so each could pose as the other"));
    }
    Ok(())
}

/// Connects to every peer: dials the lower-numbered ones and accepts the others on `listener`,
/// which can serve another session afterwards.
///
/// The result's meter counts the CPU time of the whole process.
pub fn connect(listener: &TcpListener, config: &Config) -> Result<Net> {
    check_keys(config.peers.iter().flatten())?;
    let deadline = Instant::now() + config.timeout;
    let uplink = (config.profile != Profile::LOOPBACK).then(|| Arc::new(Uplink::new(config.profile)));
    let mut links: Vec<Option<Box<dyn Link>>> = config.peers.iter().map(|_| None).collect();
    let dialled = (0..config.me()).map(|peer| dial(config, peer, deadline)).collect::<Result<Vec<_>>>()?;
    for (peer, stream, keys) in dialled.into_iter().chain(accept::callers(listener, config, deadline)?) {
        links[peer] = Some(TcpLink::new(stream, &keys, uplink.clone(), config)?);
    }
    Ok(Net::with_cpu_clock(links, &config.context, meter::process_cpu_time))
}

/// An authenticated connection and the number of the party behind it.
type Connection = (usize, TcpStream, Box<Keys>);

/// Retries until the deadline, since the peer may not have reached this session yet.
fn dial(config: &Config, peer: usize, deadline: Instant) -> Result<Connection> {
    let attempt = || {
        let stream = TcpStream::connect_timeout(&config.peer(peer).address, time_left(deadline)?)?;
        let keys = Handshake { stream: &stream, config, deadline }.call(peer)?;
        Ok((peer, stream, keys))
    };
    let mut pause = Duration::from_micros(500);
    loop {
        match attempt() {
            Err(_) if Instant::now() + 2 * pause < deadline => std::thread::sleep(pause),
            result => return result,
        }
        pause = (2 * pause).min(Duration::from_millis(50));
    }
}

/// Listeners on the loopback interface and matching configurations with fresh keys, one per party.
/// Whoever calls this learns every channel key, so it is for tests and measurements only.
pub fn local_mesh(parties: usize) -> Result<Vec<(TcpListener, Config)>> {
    let listeners =
        (0..parties).map(|_| TcpListener::bind("127.0.0.1:0")).collect::<std::io::Result<Vec<_>>>()?;
    let mut peers = vec![vec![None; parties]; parties];
    for i in 0..parties {
        for j in 0..i {
            let key = tf_core::prg::os_random();
            peers[i][j] = Some(Peer { address: listeners[j].local_addr()?, key });
            peers[j][i] = Some(Peer { address: listeners[i].local_addr()?, key });
        }
    }
    Ok(listeners.into_iter().zip(peers.into_iter().map(|peers| Config::new(peers, b"local mesh"))).collect())
}

#[cfg(test)]
#[path = "../../tf-core/tests/support/remains.rs"]
mod remains;
#[cfg(test)]
#[path = "../../tf-core/tests/support/residue.rs"]
mod residue;
#[cfg(test)]
mod residue_tests;
