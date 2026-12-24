//! A host and stores that are cheap and fail on demand.
use crate::fail::Error;
use crate::gate::{Cache, Entry};
use crate::hashing::frame;
use crate::host::{Host, Named, Shape};
use crate::quota::{Rate, Table};
use crate::stretch::Stretch;
use crate::strings::{eq, xor};
use crate::vault::Cell;
use alloc::vec::Vec;
use sylvanite_core::cosim::util::{bytes, widen};

pub const NEVER: u64 = 9999;
pub const COSTS: Stretch = Stretch { kib: 19456, passes: 2, lanes: 1 };
pub const WIDE: [Rate; 2] = [Rate { burst: 99, every_ms: 10 }, Rate { burst: 50, every_ms: 70 }];

/// Call number `bad` fails (the first is 1), and there are no shapes between call number `blank` and the next. Message number `step` is cut at
/// `at` (op 0), changed at `at` (1) or made longer (2). Name number `long` has 256 bytes.
pub struct Rig {
    pub calls: u64,
    pub bad: u64,
    pub blank: u64,
    pub step: u64,
    pub op: u64,
    pub at: usize,
    pub long: u64,
}

pub fn rig() -> Rig {
    Rig { calls: 0, bad: NEVER, blank: NEVER, step: NEVER, op: 0, at: 0, long: NEVER }
}

/// Run 0 has no fault. Runs 1..40 fail a call, 40..80 a shape, 80..90 lengthen a name; the others spoil a message at one of the places.
pub fn plan(n: u64, places: &[usize]) -> Rig {
    let mut r = rig();
    if n < 40 {
        r.bad = n;
    } else if n < 80 {
        r.blank = n - 40;
    } else if n < 90 {
        r.long = n - 80;
    } else {
        let k = 2 * places.len() as u64 + 1;
        r.step = (n - 90) / k;
        let j = (n - 90) % k;
        r.op = if j + 1 == k { 2 } else { j % 2 };
        r.at = places[(j / 2) as usize % places.len()];
    }
    r
}

fn sum(b: &[u8]) -> u8 {
    let mut s = 0u8;
    let mut i = 0;
    while i < b.len() {
        s = s.wrapping_add(b[i]);
        i += 1;
    }
    s
}

/// The first eight bytes xor k, and a checksum.
fn shift(b: &[u8], k: u8) -> Vec<u8> {
    let mut r = xor(&b[..8], &[k; 8]);
    let s = sum(&r);
    r.push(s);
    r
}

impl Rig {
    fn fails(&mut self) -> bool {
        self.calls += 1;
        self.calls == self.bad
    }

    pub fn spoil(&self, step: u64, mut m: Vec<u8>, out: &mut Vec<u64>) -> Vec<u8> {
        note(&m, out);
        if self.step != step {
            return m;
        }
        if self.op == 2 {
            m.push(1);
        } else if self.at < m.len() {
            if self.op == 0 {
                m = m[..self.at].to_vec();
            } else {
                m[self.at] ^= 1;
            }
        }
        m
    }

    pub fn name(&self, k: u64, first: u8) -> Vec<u8> {
        alloc::vec![first; if self.long == k { 256 } else { 2 }]
    }
}

impl Host for Rig {
    type Key = u8;
    type State = u8;
    type Secret = u8;
    fn rand(&mut self, n: usize) -> Result<Vec<u8>, Error> {
        if self.fails() { Err(Error::Host) } else { Ok(bytes(2 * self.calls, n)) }
    }
    fn hard(&mut self, costs: Stretch, salt: &[u8], input: &[u8]) -> Result<Vec<u8>, Error> {
        if self.fails() { Err(Error::Host) } else { Ok(frame(&costs.bytes()).put(salt).put(input).hash(32)) }
    }
    fn shape(&self, kref: &[u8]) -> Option<Shape> {
        if self.calls == self.blank {
            None
        } else {
            Some(Shape { verifiable: kref[0] % 2 == 1, min_request: 9, max_request: 10, response: 9 })
        }
    }
    fn blind(&mut self, _key: &u8, tag: &[u8], x: &[u8]) -> Option<(Vec<u8>, u8)> {
        if self.fails() { None } else { Some((shift(&frame(tag).put(x).hash(8), self.calls as u8), self.calls as u8)) }
    }
    fn finalize(&mut self, state: u8, response: &[u8]) -> Option<Vec<u8>> {
        if self.fails() || sum(&response[..8]) != response[8] { None } else { Some(shift(response, state)) }
    }
    fn evaluate(&mut self, key: &u8, _tag: &[u8], request: &[u8]) -> Option<Vec<u8>> {
        if self.fails() {
            Some(Vec::new())
        } else if sum(&request[..8]) != request[8] {
            None
        } else {
            Some(shift(request, *key))
        }
    }
}

pub struct Seen {
    pub all: Vec<Entry>,
}

impl Cache for Seen {
    fn get(&self, id: &[u8]) -> Option<Vec<u8>> {
        let mut r = None;
        let mut i = 0;
        while i < self.all.len() {
            if eq(&self.all[i].id, id) {
                r = Some(self.all[i].response.clone());
            }
            i += 1;
        }
        r
    }
}

pub fn unseen() -> Seen {
    Seen { all: Vec::new() }
}

/// One entry for all names. Write number `bad` fails.
pub struct One {
    pub at: [u64; 2],
    pub full: bool,
    pub writes: u64,
    pub bad: u64,
}

pub fn table() -> One {
    One { at: [0; 2], full: false, writes: 0, bad: NEVER }
}

impl Table for One {
    fn read(&mut self, _id: &[u8]) -> ([u64; 2], bool) {
        (self.at, self.full)
    }
    fn write(&mut self, _id: &[u8], new: [u64; 2], commit: bool) -> Result<(), Error> {
        self.writes += 1;
        if self.writes == self.bad {
            return Err(Error::Host);
        }
        if commit {
            self.at = new;
        }
        Ok(())
    }
}

/// Access number `bad` fails.
pub struct Disk {
    pub data: Option<Vec<u8>>,
    pub uses: u64,
    pub bad: u64,
}

impl Cell for Disk {
    fn read(&mut self) -> Result<Option<Vec<u8>>, Error> {
        self.uses += 1;
        if self.uses == self.bad {
            return Err(Error::Host);
        }
        Ok(copy(&self.data))
    }
    fn write(&mut self, new: Option<Vec<u8>>) -> Result<(), Error> {
        self.uses += 1;
        if self.uses == self.bad {
            return Err(Error::Conflict);
        }
        self.data = new;
        Ok(())
    }
}

pub fn copy(o: &Option<Vec<u8>>) -> Option<Vec<u8>> {
    match o {
        Some(b) => Some(b.clone()),
        None => None,
    }
}

pub fn code(e: Error) -> u64 {
    match e {
        Error::Malformed => 1001,
        Error::Denied => 1002,
        Error::Limited(s) => 2000u64.wrapping_add(s),
        Error::UnknownKey => 1004,
        Error::Conflict => 1005,
        Error::BadServer => 1006,
        Error::Oprf => 1007,
        Error::Host => 1008,
    }
}

/// Short strings in full, long ones by length and hash.
pub fn note(b: &[u8], out: &mut Vec<u64>) {
    out.push(b.len() as u64);
    if b.len() <= 64 {
        out.extend_from_slice(&widen(b));
    } else {
        out.extend_from_slice(&widen(&frame(b).hash(16)));
    }
}

pub fn put(r: Result<Vec<u8>, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(b) => note(&b, out),
        Err(e) => out.push(code(e)),
    }
}

pub fn status<T>(r: Result<T, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(_) => out.push(0),
        Err(e) => out.push(code(e)),
    }
}

pub fn maybe(o: &Option<Vec<u8>>, out: &mut Vec<u64>) {
    match o {
        Some(b) => note(b, out),
        None => out.push(999),
    }
}

pub fn named(kref: Vec<u8>, key: u8) -> Named<u8> {
    Named { kref, key }
}

pub fn pair<T>(a: T, b: T) -> Vec<T> {
    let mut r = Vec::new();
    r.push(a);
    r.push(b);
    r
}

pub fn single<T>(a: T) -> Vec<T> {
    let mut r = Vec::new();
    r.push(a);
    r
}
