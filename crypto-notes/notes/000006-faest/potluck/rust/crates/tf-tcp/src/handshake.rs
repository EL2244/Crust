//! Mutual authentication from a pre-shared key, and forward secrecy from a one-time ML-KEM key.

use crate::Config;
use crate::socket::read_exact;
use std::io::{ErrorKind, Write};
use std::net::TcpStream;
use std::time::Instant;
use tf_core::ct;
use tf_core::guard::guarded_deep;
use tf_core::mlkem::{Matrix, Vector};
use tf_core::prg::os_random;
use tf_core::shake::tagged_hash;
use tf_net::{Error, Result};

type Nonce = [u8; 32];

const REJECTED: Error = Error::Abort("channel handshake: different key, session or network profile");

/// The traffic secrets of one connection.
pub(crate) struct Keys {
    pub sending: [u8; 32],
    pub receiving: [u8; 32],
}

tf_core::spare!(Keys { sending, receiving });

impl Drop for Keys {
    fn drop(&mut self) {
        ct::wipe(&mut self.sending);
        ct::wipe(&mut self.receiving);
    }
}

/// The secret that ML-KEM transports.
struct Ephemeral([u8; 32]);

impl Drop for Ephemeral {
    fn drop(&mut self) {
        ct::wipe(&mut self.0);
    }
}

/// One attempt to authenticate a connection.
pub(crate) struct Handshake<'a> {
    pub stream: &'a TcpStream,
    pub config: &'a Config,
    pub deadline: Instant,
}

impl Handshake<'_> {
    /// The side of the higher-numbered party.
    pub fn call(self, peer: usize) -> Result<Box<Keys>> {
        guarded_deep(|| self.call_inner(peer).map(Box::new))
    }

    fn call_inner(mut self, peer: usize) -> Result<Keys> {
        // The seed of the matrix is also the caller's nonce.
        let rho: Nonce = os_random();
        let matrix = Matrix::expand(rho);
        let key_pair = matrix.key_pair(&os_random(), os_random());
        let hello = [&key_pair.public.to_bytes()[..], &rho].concat();
        let me = (self.config.me() as u32).to_le_bytes();
        self.stream.set_nodelay(true)?;
        self.stream.write_all(&[&me[..], &hello, &self.derive(peer, "hello", &[&hello])].concat())?;

        // A listener that does not accept the hello just hangs up.
        let nonce: Nonce = self.read().map_err(|error| match error.kind() {
            ErrorKind::UnexpectedEof | ErrorKind::ConnectionReset => REJECTED,
            _ => error.into(),
        })?;
        let ciphertext = self.read()?;
        let answer = [&nonce[..], &ciphertext].concat();
        self.expect(self.derive(peer, "answer", &[&hello, &answer]))?;

        let shared = Ephemeral(matrix.decapsulate(&key_pair, &ciphertext));
        let derive = |purpose| self.derive(peer, purpose, &[&hello, &answer, &shared.0]);
        let keys = Keys { sending: derive("from caller"), receiving: derive("to caller") };
        self.stream.write_all(&derive("confirm"))?;
        Ok(keys)
    }

    /// The side of the lower-numbered party. Calls `greeted` once the hello is verified, and also returns
    /// the caller's number.
    pub fn answer(
        self,
        awaited: impl Fn(usize) -> bool,
        greeted: impl FnOnce(),
    ) -> Result<(usize, Box<Keys>)> {
        guarded_deep(|| self.answer_inner(awaited, greeted).map(|(peer, keys)| (peer, Box::new(keys))))
    }

    fn answer_inner(
        mut self,
        awaited: impl Fn(usize) -> bool,
        greeted: impl FnOnce(),
    ) -> Result<(usize, Keys)> {
        let peer = u32::from_le_bytes(self.read()?) as usize;
        if !awaited(peer) {
            return Err(REJECTED);
        }
        let (public, rho) = (self.read()?, self.read()?);
        let hello = [&public[..], &rho].concat();
        self.expect(self.derive(peer, "hello", &[&hello]))?;
        greeted();

        let public = Vector::parse(&public).ok_or(Error::Abort("channel handshake: malformed ML-KEM key"))?;
        let (shared, ciphertext) = Matrix::expand(rho).encapsulate(&public, &os_random());
        let (shared, nonce): (_, Nonce) = (Ephemeral(shared), os_random());
        let answer = [&nonce[..], &ciphertext].concat();
        self.stream.set_nodelay(true)?;
        self.stream.write_all(&[&answer[..], &self.derive(peer, "answer", &[&hello, &answer])].concat())?;

        let derive = |purpose| self.derive(peer, purpose, &[&hello, &answer, &shared.0]);
        self.expect(derive("confirm"))?;
        Ok((peer, Keys { sending: derive("to caller"), receiving: derive("from caller") }))
    }

    /// A pseudorandom function of `inputs` and of everything the two parties must agree on.
    fn derive(&self, peer: usize, purpose: &str, inputs: &[&[u8]]) -> [u8; 32] {
        let Config { peers, context, profile, .. } = self.config;
        let me = self.config.me();
        let numbers = [peers.len(), me.max(peer), me.min(peer)].map(|number| (number as u32).to_le_bytes());
        let (key, profile) = (&self.config.peer(peer).key, profile.to_string());
        let terms = [key, purpose.as_bytes(), context, profile.as_bytes(), numbers.as_flattened()];
        tagged_hash("tf-net channel", &[&terms, inputs].concat()).bytes()
    }

    fn read<const N: usize>(&self) -> std::io::Result<[u8; N]> {
        let mut bytes = [0; N];
        read_exact(self.stream, &mut bytes, self.deadline)?;
        Ok(bytes)
    }

    fn expect(&self, tag: [u8; 32]) -> Result<()> {
        if ct::eq(&self.read::<32>()?, &tag) { Ok(()) } else { Err(REJECTED) }
    }
}

/// Each test plays one side by hand, following `docs/protocols/channels.md`.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::Peer;
    use std::io::Read;
    use std::net::TcpListener;
    use std::thread::JoinHandle;

    const KEY: [u8; 32] = [9; 32];

    fn f(purpose: &str, inputs: &[&[u8]]) -> [u8; 32] {
        let numbers = [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0];
        let terms = [&KEY, purpose.as_bytes(), b"test", b"loopback", &numbers];
        tagged_hash("tf-net channel", &[&terms, inputs].concat()).bytes()
    }

    /// Starts the real code as party `me` of two, and returns the other end of its connection.
    fn start(me: usize) -> (TcpStream, JoinHandle<Result<Box<Keys>>>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        let party = std::thread::spawn(move || {
            let peers = (0..2).map(|party| (party != me).then_some(Peer { address, key: KEY }));
            let (stream, config) = (&listener.accept()?.0, &Config::new(peers.collect(), b"test"));
            let handshake = Handshake { stream, config, deadline: Instant::now() + config.timeout };
            if me == 0 { Ok(handshake.answer(|peer| peer == 1, || ())?.1) } else { handshake.call(0) }
        });
        (TcpStream::connect(address).unwrap(), party)
    }

    #[test]
    fn traffic_secrets_depend_on_a_one_time_key() {
        let [first, second] = [(); 2].map(|_| {
            let (mut wire, caller) = start(1);
            let mut message = [0; 4 + 1184 + 32];
            wire.read_exact(&mut message).unwrap();
            let (hello, tag) = message[4..].split_at(1184);
            assert_eq!(tag, f("hello", &[hello]));

            let (public, rho) = (*hello.first_chunk().unwrap(), *hello.last_chunk().unwrap());
            let (shared, ciphertext) =
                Matrix::expand(rho).encapsulate(&Vector::parse(&public).unwrap(), &[1; 32]);
            let answer = &[&[2; 32][..], &ciphertext].concat()[..];
            wire.write_all(&[answer, &f("answer", &[hello, answer])].concat()).unwrap();

            let mut confirmation = [0; 32];
            wire.read_exact(&mut confirmation).unwrap();
            let keys = caller.join().unwrap().unwrap();
            assert_eq!(
                [confirmation, keys.sending, keys.receiving],
                ["confirm", "from caller", "to caller"].map(|purpose| f(purpose, &[hello, answer, &shared]))
            );
            (public, rho)
        });
        assert!(first.0 != second.0 && first.1 != second.1);
    }

    #[test]
    fn an_authentic_but_malformed_key_is_rejected() {
        let (mut wire, listener) = start(0);
        let hello = &[0xff; 1184][..];
        wire.write_all(&[&[1, 0, 0, 0], hello, &f("hello", &[hello])].concat()).unwrap();
        assert!(matches!(listener.join().unwrap(), Err(Error::Abort(check)) if check.contains("malformed")));
    }

    #[test]
    fn secrets_are_wiped() {
        crate::remains::assert_wiped(Keys { sending: [1; 32], receiving: [2; 32] }, &[&[1; 32], &[2; 32]]);
        crate::remains::assert_wiped(Ephemeral([3; 32]), &[&[3; 32]]);
    }

    #[test]
    fn neither_side_delays_small_writes() {
        let (mesh, deadline) = (crate::local_mesh(2).unwrap(), Instant::now() + 10 * crate::STRANGER_TIMEOUT);
        let caller = TcpStream::connect(mesh[0].0.local_addr().unwrap()).unwrap();
        let listener = mesh[0].0.accept().unwrap().0;
        std::thread::scope(|scope| {
            scope.spawn(|| Handshake { stream: &caller, config: &mesh[1].1, deadline }.call(0).unwrap());
            Handshake { stream: &listener, config: &mesh[0].1, deadline }.answer(|_| true, || ()).unwrap();
        });
        assert!(caller.nodelay().unwrap() && listener.nodelay().unwrap());
    }

    #[test]
    fn strangers_have_three_seconds_and_256_places() {
        assert_eq!((crate::STRANGER_TIMEOUT.as_secs(), crate::MAX_WAITING), (3, 256));
    }
}
