//! Messages as sequences of AES-GCM records.

use crate::Config;
use crate::emulation::{self, STAMP, Uplink};
use crate::gcm::{Gcm, TAG};
use crate::handshake::Keys;
use crate::socket::Socket;
use std::net::TcpStream;
use std::ops::Range;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tf_core::guard::{Spare, guarded};
use tf_net::{Error, Link, Result};

/// The most message bytes in one record.
const PAYLOAD: usize = 1 << 16;

/// A record starts with the message's depth and the low 32 bits of its remaining length.
const HEADER: usize = 8;

/// The cipher for one direction.
struct Direction {
    gcm: Gcm,
    nonce_mask: [u8; 12],
    records: u128,
}

tf_core::spare!(Direction { gcm, nonce_mask, records });

impl Direction {
    fn new(secret: &[u8; 32]) -> Self {
        let gcm = Gcm::new(std::array::from_fn(|i| secret[i]));
        Self { gcm, nonce_mask: std::array::from_fn(|i| secret[16 + i]), records: 0 }
    }

    fn next_nonce(&mut self) -> [u8; 12] {
        let number = self.records.to_le_bytes();
        self.records += 1;
        std::array::from_fn(|i| self.nonce_mask[i] ^ number[i])
    }
}

/// What a record's tag covers besides its payload. The header is a prefix of this.
fn associated_data(depth: u32, remaining: usize) -> [u8; 12] {
    let mut data = [0; 12];
    data[..4].copy_from_slice(&depth.to_le_bytes());
    data[4..].copy_from_slice(&(remaining as u64).to_le_bytes());
    data
}

/// The part of a message that each record carries. An empty message has one record.
fn records(length: usize) -> impl ExactSizeIterator<Item = Range<usize>> {
    (0..length.max(1)).step_by(PAYLOAD).map(move |start| start..length.min(start + PAYLOAD))
}

pub(crate) struct TcpLink {
    socket: Socket,
    sending: Direction,
    receiving: Direction,
    uplink: Option<Arc<Uplink>>,
    timeout: Duration,
    /// Room for one stamped record.
    buffer: Vec<u8>,
    failed: bool,
}

tf_core::spare!(TcpLink { socket, sending, receiving, uplink, timeout, buffer, failed });

impl TcpLink {
    pub fn new(
        stream: TcpStream,
        keys: &Keys,
        uplink: Option<Arc<Uplink>>,
        config: &Config,
    ) -> Result<Box<Self>> {
        guarded(|| Self::new_inner(stream, keys, uplink, config).map(Box::new))
    }

    fn new_inner(
        stream: TcpStream,
        keys: &Keys,
        uplink: Option<Arc<Uplink>>,
        config: &Config,
    ) -> Result<Self> {
        Ok(Self {
            socket: Socket::new(stream, config.timeout, config.backlog_limit)?,
            sending: Direction::new(&keys.sending),
            receiving: Direction::new(&keys.receiving),
            uplink,
            timeout: config.timeout,
            buffer: vec![0; STAMP + HEADER + PAYLOAD + TAG],
            failed: false,
        })
    }

    /// Where the transmitted part of the buffer begins: stamps exist only under emulation.
    fn first_byte(&self) -> usize {
        if self.uplink.is_some() { 0 } else { STAMP }
    }

    fn send_record(&mut self, depth: u32, remaining: usize, payload: &[u8]) -> Result<()> {
        let associated = associated_data(depth, remaining);
        let (first, end) = (self.first_byte(), STAMP + HEADER + payload.len() + TAG);
        self.buffer[STAMP..][..HEADER].copy_from_slice(&associated[..HEADER]);
        let (cipher, tag) = self.buffer[STAMP + HEADER..end].split_at_mut(payload.len());
        let nonce = self.sending.next_nonce();
        tag.copy_from_slice(&self.sending.gcm.seal(nonce, &associated, payload, cipher));
        if let Some(uplink) = &self.uplink {
            self.buffer[..STAMP].copy_from_slice(&uplink.transmit(end - STAMP));
        }
        Ok(self.socket.write(&self.buffer[first..end])?)
    }

    fn recv_record(&mut self, remaining: usize, payload: &mut [u8]) -> Result<u32> {
        let deadline = Instant::now() + self.timeout;
        let (mut filled, end) = (self.first_byte(), STAMP + HEADER + payload.len() + TAG);
        while filled < STAMP + HEADER {
            filled += self.socket.read(&mut self.buffer[filled..end], deadline)?;
        }
        let depth = u32::from_le_bytes(std::array::from_fn(|i| self.buffer[STAMP + i]));
        let associated = associated_data(depth, remaining);
        // The tag would catch this too, but only after waiting for bytes that may never come.
        if self.buffer[STAMP..][..HEADER] != associated[..HEADER] {
            return Err(Error::Abort("message length"));
        }
        while filled < end {
            filled += self.socket.read(&mut self.buffer[filled..end], deadline)?;
        }
        if self.uplink.is_some() {
            emulation::await_arrival(std::array::from_fn(|i| self.buffer[i]), self.timeout);
        }
        let (cipher, tag) = self.buffer[STAMP + HEADER..end].split_at(payload.len());
        let nonce = self.receiving.next_nonce();
        if !self.receiving.gcm.open(nonce, &associated, cipher, tag, payload) {
            return Err(Error::Abort("channel authentication"));
        }
        Ok(depth)
    }

    /// Makes the first error final, which leaves a forger one attempt per connection.
    fn unless_failed<T: Spare>(&mut self, action: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.failed {
            return Err(Error::Abort("the channel failed earlier"));
        }
        let result = guarded(|| action(self));
        self.failed = result.is_err();
        if self.failed {
            self.socket.hang_up();
        }
        result
    }
}

impl Link for TcpLink {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        self.unless_failed(|link| {
            link.socket.await_room()?;
            records(message.len())
                .try_for_each(|part| link.send_record(depth, message.len() - part.start, &message[part]))
        })
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.unless_failed(|link| {
            records(message.len())
                .try_fold(0, |_, part| link.recv_record(message.len() - part.start, &mut message[part]))
        })
    }

    fn wire_length(&self, length: usize) -> usize {
        length + records(length).len() * (HEADER + TAG)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use tf_core::Prg;

    /// A link with fixed keys, and the raw other end of its connection.
    fn link_and_wire(listener: &TcpListener) -> (Box<TcpLink>, TcpStream) {
        let wire = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let keys = Keys { sending: [7; 32], receiving: [7; 32] };
        // Another program may still be calling an earlier owner of the port.
        let mut callers = std::iter::repeat_with(|| listener.accept().unwrap());
        let (stream, _) = callers.find(|(_, from)| *from == wire.local_addr().unwrap()).unwrap();
        (TcpLink::new(stream, &keys, None, &Config::new(vec![None], b"")).unwrap(), wire)
    }

    /// Whatever happens to the byte stream, the receiver gets exactly the messages that precede the
    /// first changed byte, and then only errors.
    #[test]
    fn mutated_streams_never_deliver_a_wrong_message() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let lengths = [0, 40, 40, 1, 200, 2 * PAYLOAD + 5, 40];
        let messages: Vec<_> = lengths.iter().zip(1..).map(|(&length, byte)| vec![byte; length]).collect();
        let (mut sender, mut wire) = link_and_wire(&listener);
        let (mut record_ends, mut message_ends) = (vec![0], vec![]);
        for (depth, message) in (0..).zip(&messages) {
            sender.send(depth, message).unwrap();
            for part in records(message.len()) {
                record_ends.push(record_ends.last().unwrap() + HEADER + part.len() + TAG);
            }
            message_ends.push(message_ends.last().unwrap_or(&0) + sender.wire_length(message.len()));
        }
        let mut genuine = Vec::new();
        std::thread::scope(|scope| {
            scope.spawn(|| drop(sender));
            wire.read_to_end(&mut genuine).unwrap();
        });
        assert_eq!(Some(&genuine.len()), message_ends.last(), "wire_length is exact");

        let mut prg = Prg::new([5; 32]);
        let mut below = |bound: usize| prg.gf128().to_u128() as usize % bound;
        for trial in 0..5000 {
            let [record, other] =
                [(); 2].map(|_| below(record_ends.len() - 1)).map(|i| record_ends[i]..record_ends[i + 1]);
            let at = [
                record.start + below(HEADER),
                record.start + below(record.len()),
                record.end - 1 - below(TAG),
            ][below(3)];
            let mut stream = genuine.clone();
            match trial % 8 {
                0 => stream[at] ^= 1 << below(8),
                1 => stream.truncate(at),
                2 => stream.insert(at, below(256) as u8),
                3 => drop(stream.remove(at)),
                4 => drop(stream.drain(record)),
                5 => drop(stream.splice(record, genuine[other].iter().copied())),
                6 => drop(stream.splice(record.end..record.end, genuine[record].iter().copied())),
                _ => stream[at..record.end].fill([0, 255][below(2)]),
            }
            let unchanged = stream.iter().zip(&genuine).take_while(|(a, b)| a == b).count();
            let (mut receiver, mut wire) = link_and_wire(&listener);
            let writer = std::thread::spawn(move || drop(wire.write_all(&stream)));
            for ((depth, message), &end) in (0..).zip(&messages).zip(&message_ends) {
                let mut received = vec![0; message.len()];
                let outcome = receiver.recv(&mut received).ok().map(|depth| (depth, &received));
                assert!(outcome == (end <= unchanged).then_some((depth, message)), "trial {trial}");
            }
            drop(receiver);
            writer.join().unwrap();
        }
    }

    fn pair(uplink: Option<Arc<Uplink>>) -> (TcpLink, TcpStream) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let wire = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let keys = Keys { sending: std::array::from_fn(|i| 0xa0 + i as u8), receiving: [0; 32] };
        let config = Config { timeout: Duration::from_secs(5), ..Config::new(vec![None], b"") };
        (*TcpLink::new(listener.accept().unwrap().0, &keys, uplink, &config).unwrap(), wire)
    }

    /// The format of `docs/protocols/channels.md`.
    #[test]
    fn records_follow_the_specification() {
        let (mut link, mut wire) = pair(None);
        let gcm = Gcm::new(std::array::from_fn(|i| 0xa0 + i as u8));
        let message = vec![5; PAYLOAD + 3];
        (0..150).for_each(|depth| link.send(depth, &message[..0]).unwrap());
        link.send(7, &message).unwrap();
        let records = (0..150).map(|depth| (depth, 0, 0)).chain([(7, PAYLOAD + 3, PAYLOAD), (7, 3, 3)]);
        for (number, (depth, remaining, length)) in records.enumerate() {
            let mut nonce: [u8; 12] = std::array::from_fn(|i| 0xb0 + i as u8);
            nonce[0] ^= number as u8;
            let associated = [&u32::to_le_bytes(depth)[..], &(remaining as u64).to_le_bytes()].concat();
            let (mut cipher, mut record) = (vec![0; length], vec![0; 8 + length + 16]);
            let tag = gcm.seal(nonce, &associated, &message[..length], &mut cipher);
            wire.read_exact(&mut record).unwrap();
            assert!(record == [&associated[..8], &cipher, &tag].concat(), "record {number}");
        }
    }

    #[test]
    fn a_stamp_charges_the_record_without_itself() {
        let byte_per_second = crate::Profile::new(8, Duration::ZERO);
        let (mut link, mut wire) = pair(Some(Arc::new(Uplink::new(byte_per_second))));
        let [first, second] = [(); 2].map(|()| {
            let mut record = [0; 8 + 8 + 76 + 16];
            link.send(0, &[0; 76]).unwrap();
            wire.read_exact(&mut record).unwrap();
            Duration::from_nanos(u64::from_le_bytes(*record.first_chunk().unwrap()))
        });
        assert_eq!(second - first, Duration::from_secs(100));
    }

    #[test]
    fn a_wrong_header_is_refused_without_waiting_for_the_rest() {
        let (mut link, mut wire) = pair(None);
        wire.write_all(&[0, 0, 0, 0, 2, 0, 0, 0]).unwrap();
        assert!(matches!(link.recv(&mut [0]), Err(Error::Abort("message length"))));
    }

    #[test]
    fn an_error_closes_the_connection_and_frames_hold_64_kib() {
        let (mut link, mut wire) = pair(None);
        assert_eq!([65536, 65537].map(|length| link.wire_length(length) - length), [24, 48]);
        wire.write_all(&[0xff; 8]).unwrap();
        wire.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        assert!(link.recv(&mut [0]).is_err() && wire.read(&mut [0]).unwrap() == 0);
    }

    #[test]
    fn a_record_can_arrive_byte_by_byte() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let [(mut sender, mut from), (mut receiver, mut to)] = [(); 2].map(|()| link_and_wire(&listener));
        let (mut record, mut message) = ([0; HEADER + 40 + TAG], [0; 40]);
        sender.send(3, &[9; 40]).unwrap();
        from.read_exact(&mut record).unwrap();
        to.set_nodelay(true).unwrap();
        std::thread::scope(|scope| {
            scope.spawn(move || {
                for byte in record {
                    std::thread::sleep(Duration::from_millis(2));
                    let _ = to.write_all(&[byte]);
                }
            });
            assert!(receiver.recv(&mut message).unwrap() == 3 && message == [9; 40]);
        });
    }
}
