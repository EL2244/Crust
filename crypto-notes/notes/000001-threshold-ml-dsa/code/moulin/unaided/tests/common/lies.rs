//! Lies on the wire. An error added to one party's share of a sum is what a corrupt party or a corrupt coordinator
//! can do alike: all parties then see the same false sum, so the zero-shares still cancel.
use harness::{Hop, Meter, Phase};
use moulin_core::field::{Fp, P};
use moulin_core::pack::read_values;
use std::cell::RefCell;
use std::rc::Rc;

/// Replaces value number index in a vector of values of this many bits that starts at a byte.
pub fn replace(message: &mut [u8], start: usize, bits: usize, index: usize, with: impl Fn(u64) -> u64) {
    let place = |k: usize| (start + (bits * index + k) / 8, (bits * index + k) % 8);
    let new =
        with((0..bits).map(place).rev().fold(0, |x, (byte, bit)| 2 * x + (message[byte] >> bit & 1) as u64));
    for (k, (byte, bit)) in (0..bits).map(place).enumerate() {
        message[byte] = message[byte] & !(1 << bit) | ((new >> k & 1) as u8) << bit;
    }
}

/// Adds an error to such a value, mod the modulus.
pub fn add(message: &mut [u8], start: usize, (bits, modulus): (usize, u64), index: usize, error: u64) {
    replace(message, start, bits, index, |x| (x + error) % modulus);
}

pub const MOD_P: (usize, u64) = (44, P);
pub const MOD_Q: (usize, u64) = (23, 8_380_417);

/// The bytes of this many values mod P.
pub const fn bytes(values: usize) -> usize {
    (44 * values).div_ceil(8)
}

/// All messages that crossed the meter, as they arrived.
pub type Log = Rc<RefCell<Vec<(Hop, Vec<u8>)>>>;

/// Passes each message through a change, and keeps it.
pub fn watch(meter: &mut Meter, mut change: impl FnMut(Hop, &mut Vec<u8>) + 'static) -> Log {
    let log = Log::default();
    let kept = log.clone();
    meter.tamper(move |hop, mut message| {
        change(hop, &mut message);
        kept.borrow_mut().push((hop, message.clone()));
        Some(message)
    });
    log
}

/// The one step of a phase in which parties send messages of this length.
pub fn step_of(log: &Log, phase: Phase, length: usize) -> usize {
    let log = log.borrow();
    let sent =
        log.iter().filter(|(hop, message)| hop.phase == phase && hop.from_party && message.len() == length);
    let mut steps: Vec<usize> = sent.map(|(hop, _)| hop.step).collect();
    steps.dedup();
    assert_eq!(steps.len(), 1, "one step sends {length} bytes");
    steps[0]
}

/// What the coordinator learns from the last online round of one attempt: the sum of the parties' messages. It takes
/// the messages out of the log.
pub fn response_sum(log: &Log) -> Option<Vec<Fp>> {
    let last = |(hop, message): &(Hop, Vec<u8>)| {
        hop.from_party && hop.phase == Phase::Online && message.len() == 7_040
    };
    let sent: Vec<Vec<Fp>> =
        log.take().into_iter().filter(last).map(|(_, message)| read_values(&message)).collect();
    sent.into_iter().reduce(|sum, next| sum.iter().zip(next).map(|(&a, b)| a + b).collect())
}
