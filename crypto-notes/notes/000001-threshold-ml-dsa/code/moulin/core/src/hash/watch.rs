//! For tests: a log of the calls of Hash, G and Prf on this thread, and a switch that turns chosen streams into others,
//! as a random oracle with other answers would.
use std::cell::{Cell, RefCell};

use crate::labels::PREFIX;

/// One call.
#[derive(Clone, Debug)]
pub struct Call {
    /// Whether the function is Prf, the label, and the strings after it, each cut to 16 bytes. A key comes first.
    pub prf: bool,
    /// See prf.
    pub label: String,
    /// See prf.
    pub parts: Vec<Vec<u8>>,
    /// The state that has absorbed the whole input, which names it.
    pub input: [u64; 25],
}

type Choice = Box<dyn Fn(&Call) -> bool>;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static LOG: RefCell<Vec<Call>> = const { RefCell::new(Vec::new()) };
    static TURNED: RefCell<Option<Choice>> = const { RefCell::new(None) };
    static SPONGES: Cell<u64> = const { Cell::new(0) };
}

/// The calls of Hash, G, Prf and SHAKE that this thread has made so far.
pub fn sponges() -> u64 {
    SPONGES.get()
}

/// Runs the work, and gives the calls that it made on this thread. Each chosen call gives other output.
pub fn calls<T>(turned: impl Fn(&Call) -> bool + 'static, work: impl FnOnce() -> T) -> (T, Vec<Call>) {
    TURNED.set(Some(Box::new(turned)));
    ON.set(true);
    let out = work();
    ON.set(false);
    (out, LOG.take())
}

pub(super) fn string(strings: &mut Vec<Vec<u8>>, bytes: &[u8]) {
    if ON.get() {
        let label = bytes.starts_with(PREFIX) && strings.len() < 2;
        strings.push(bytes[..if label { bytes.len() } else { bytes.len().min(16) }].to_vec());
    }
}

pub(super) fn finish(mut strings: Vec<Vec<u8>>, state: &mut [u64]) {
    SPONGES.set(SPONGES.get() + 1);
    let Some(at) = strings.iter().take(2).position(|string| string.starts_with(PREFIX)) else { return };
    let (parts, label) = (strings.split_off(at + 1), String::from_utf8_lossy(&strings[at][PREFIX.len()..]));
    let call = Call {
        prf: strings[0] == b"KMAC",
        label: label.into(),
        parts,
        input: core::array::from_fn(|i| state[i]),
    };
    if TURNED.with_borrow(|turned| turned.as_ref().is_some_and(|turned| turned(&call))) {
        state[24] ^= 1;
    }
    LOG.with_borrow_mut(|log| log.push(call));
}
