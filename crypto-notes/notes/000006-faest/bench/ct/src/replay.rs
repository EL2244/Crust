//! Party 0 of an MPC, run alone on given randomness and messages.

use crate::ops::{Bytes, Work, declassify};
use crate::system;
use std::sync::{Arc, Mutex, atomic::Ordering::Relaxed};
use std::time::Duration;
use tf_core::{BitMatrix, Prg, RECORDING};
use tf_mpc::{Abb, Input, Product, Shared};
use tf_net::{Link, Net, Result, memory};

struct Recorder(Box<dyn Link>, Arc<Mutex<Vec<u8>>>);

impl Link for Recorder {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        self.0.send(depth, message)
    }
    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.0.recv(message).inspect(|_| self.1.lock().unwrap().extend(&*message))
    }
}

/// Hands out its bytes in order, and starts again when too few are left.
struct Player {
    all: &'static [u8],
    rest: &'static [u8],
}

impl Link for Player {
    fn send(&mut self, _: u32, message: &[u8]) -> Result<()> {
        std::hint::black_box(message);
        Ok(())
    }
    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        for part in message.chunks_mut(self.all.len().max(1)) {
            if self.rest.len() < part.len() {
                self.rest = self.all;
            }
            let next = self.rest.split_off(..part.len()).ok_or(tf_net::Error::Abort("no message"))?;
            // The fence keeps the loads of this link out of the timing on Zen 3 and Zen 4.
            let (part, next) = tf_core::ct::settled(part, next);
            part.copy_from_slice(next);
        }
        Ok(0)
    }
}

fn named(links: Vec<Option<Box<dyn Link>>>) -> Net {
    Net::with_cpu_clock(links, b"", || Duration::ZERO)
}

/// Runs `party` for all parties, with randomness from `seed`, and appends what party 0 drew and received.
pub fn record<T: Send>(work: Work, parties: usize, seed: [u8; 32], party: impl Fn(Net) -> T + Sync) -> (Work, Vec<T>) {
    let logs = Vec::from_iter((0..parties).map(|_| Arc::<Mutex<Vec<u8>>>::default()));
    RECORDING.store(true, Relaxed);
    let outputs = std::thread::scope(|scope| {
        let thread = |(me, links): (usize, Vec<Option<Box<dyn Link>>>)| {
            let (logs, party) = (&logs, &party);
            scope.spawn(move || {
                let recorded = |(link, log)| Some(Box::new(Recorder(link?, Arc::clone(log))) as _);
                let links = if me == 0 { links.into_iter().zip(logs).map(recorded).collect() } else { links };
                let mut stream = Prg::new(seed.map(|byte| byte ^ me as u8));
                let mut source = |_, draw: &mut [u8]| {
                    stream.fill(draw);
                    logs[0].lock().unwrap().extend(draw.iter().filter(|_| me == 0));
                };
                system::drawing(&mut source, || party(named(links)))
            })
        };
        let threads = Vec::from_iter(memory::mesh(parties).into_iter().enumerate().map(thread));
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    RECORDING.store(false, Relaxed);
    (logs.iter().fold(work, |work, log| work.section(&log.lock().unwrap())), outputs)
}

/// Runs `party` as party 0 on `tapes`: its draws, and the messages of each peer.
pub fn play<T>(tapes: &[&[u8]], party: impl FnOnce(Net) -> T) -> T {
    // SAFETY: the links are not used after the call.
    let player = |all: &&[u8]| unsafe { std::mem::transmute::<&[u8], &'static [u8]>(all) };
    let player = |all| Some(Box::new(Player { all: player(all), rest: player(all) }) as _);
    let links = [None].into_iter().chain(tapes[1..].iter().map(player)).collect();
    system::drawing(&mut system::from(tapes[0]), || party(named(links)))
}

/// [`play`] on what [`record`] appended.
pub fn replay<T>(work: &mut Bytes, parties: usize, party: impl FnOnce(Net) -> T) -> T {
    play(&Vec::from_iter((0..parties).map(|_| work.section())), party)
}

/// A box whose openings to all parties are public.
pub struct Opening(pub Box<dyn Abb>);

impl Abb for Opening {
    fn net(&mut self) -> &mut Net {
        self.0.net()
    }
    fn corruptions(&self) -> usize {
        self.0.corruptions()
    }
    fn one(&self) -> &[bool] {
        self.0.one()
    }
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.0.random(rows, lanes)
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.0.input(inputs)
    }
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.0.mul(products)
    }
    /// The result stays secret: it is unverified, so nothing may branch on it.
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.0.mul_masked(product, mask)
    }
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.0.gf256_inverse(bytes)
    }
    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.0.chi(rows)
    }
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.0.gf128_mul(x, y)
    }
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.0.open(values).inspect(|values| values.iter().for_each(|value| declassify(value.words())))
    }
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.0.open_to(receiver, value)
    }
}
