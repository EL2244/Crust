//! Links from the lead to a session: a direct call, or TCP with AES-256-GCM under a shared key.
use crate::prims::*;
use crate::server::Session;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};

pub trait Link {
    fn call(&mut self, msg: &[u8], deltas: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool;
}
impl Link for &mut Session {
    fn call(&mut self, msg: &[u8], deltas: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool {
        self.send(msg, deltas, out)
    }
}

/// One end of an authenticated and encrypted connection, which counts the bytes that it sends and receives.
pub struct Channel {
    s: TcpStream,
    key: Key,
    side: u128,
    n: [u128; 2],
    buf: Vec<u8>,
    pub bytes: [usize; 2],
}
impl Channel {
    pub fn pair() -> (Channel, Channel) {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let a = TcpStream::connect(l.local_addr().unwrap()).unwrap();
        let b = l.accept().unwrap().0;
        let mut key = [0; 32];
        random(&mut key);
        let end = |s: TcpStream, side| {
            s.set_nodelay(true).unwrap();
            Channel { s, key, side, n: [0; 2], buf: vec![], bytes: [0; 2] }
        };
        (end(a, 0), end(b, 1))
    }
    pub fn send(&mut self, m: &[u8]) -> Option<()> {
        self.buf.clear();
        self.buf.extend((m.len() as u32).to_le_bytes());
        self.buf.extend(m);
        let mut tag = [0; 16];
        gcm(&self.key, self.n[0] << 1 | self.side, &mut self.buf[4..], &mut tag, true);
        self.buf.extend(tag);
        self.n[0] += 1;
        self.bytes[0] += self.buf.len();
        self.s.write_all(&self.buf).ok()
    }
    pub fn recv(&mut self) -> Option<&[u8]> {
        let mut l = [0; 4];
        self.s.read_exact(&mut l).ok()?;
        let n = u32::from_le_bytes(l) as usize;
        if self.buf.len() < n + 16 {
            self.buf.resize(n + 16, 0);
        }
        self.s.read_exact(&mut self.buf[..n + 16]).ok()?;
        let (d, tag) = self.buf[..n + 16].split_at_mut(n);
        let ok = gcm(&self.key, self.n[1] << 1 | self.side ^ 1, d, tag.try_into().unwrap(), false);
        self.n[1] += 1;
        self.bytes[1] += n + 20;
        ok.then_some(&self.buf[..n])
    }
}
/// A session in its own thread. An answer ends with a frame of one byte, which says whether the message was taken.
pub fn remote(mut s: Session) -> Channel {
    let (a, mut b) = Channel::pair();
    std::thread::spawn(move || {
        while let Some(m) = b.recv().map(|m| m.to_vec()) {
            let ok = s.send(&m, &[], &mut |p| {
                b.send(p);
            });
            b.send(&[ok as u8]);
        }
    });
    a
}
impl Link for &mut Channel {
    fn call(&mut self, msg: &[u8], _: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool {
        if self.send(msg).is_none() {
            return false;
        }
        loop {
            match self.recv() {
                Some([ok]) => return *ok == 1,
                Some(p) => out(p),
                None => return false,
            }
        }
    }
}
