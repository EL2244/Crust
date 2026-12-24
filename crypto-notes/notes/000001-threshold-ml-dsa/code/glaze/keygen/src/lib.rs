//! Key generation with no dealer for Glaze at N > T (specs/glaze-keygen.md): five rounds deal seeds, toss the matrix,
//! check the rests of all listed sets and open the image of the key once all contributions are bound. A party ends with
//! a certified record and a store, from which it takes the keys that glaze signs with.
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate self as glaze_keygen;

/// A list of glaze, as the list of a class.
#[cfg(not(feature = "joined"))]
macro_rules! listed {
    ($list:expr) => {
        $list
    };
}
#[cfg(feature = "joined")]
macro_rules! listed {
    ($list:expr) => {
        &crate::list::List::Centred($list.clone())
    };
}

/// A row of a list, its record, and the denominator of the variances.
#[cfg(not(feature = "joined"))]
macro_rules! row_of {
    ($list:expr, $number:expr) => {
        list::row($number)
    };
}
#[cfg(not(feature = "joined"))]
macro_rules! record_of {
    ($list:expr, $row:expr) => {
        list::record($row)
    };
}
#[cfg(not(feature = "joined"))]
macro_rules! unit {
    ($list:expr) => {
        UNIT
    };
}
#[cfg(feature = "joined")]
macro_rules! row_of {
    ($list:expr, $number:expr) => {
        $list.row($number)
    };
}
#[cfg(feature = "joined")]
macro_rules! record_of {
    ($list:expr, $row:expr) => {
        $list.record($row)
    };
}
#[cfg(feature = "joined")]
macro_rules! unit {
    ($list:expr) => {
        UNIT >> (2 * $list.grid())
    };
}

mod class;
mod draws;
#[cfg(feature = "joined")]
pub mod joined;
#[cfg(feature = "lab")]
pub mod lab;
mod points;
mod rests;
pub mod run;
mod sets;
pub mod store;
mod tables;

use mldsa::keccak::Xof;
/// Why a call ends. Malformed: a wrong length or range. Refused: a request, description, own place, record,
/// certificate or memory is refused, or a job did not run. Test: another test on received or stored values
/// fails. Own: a key check or a run's draw, memory test or signature fails. The text below is pingo's.
pub use pingo::Abort;
use zeroize::Zeroize;
use zeroize::Zeroizing;
#[cfg(not(feature = "joined"))]
use {glaze::list, glaze::params};
#[cfg(feature = "joined")]
use {joined::list, joined::params};

/// Bytes of stack that a call on secrets overwrites when it ends, as a best effort.
const STACK: usize = 1 << 18;

/// A digest of 64 bytes.
pub type Digest = [u8; 64];

/// A part of the work.
#[cfg(not(lean))]
pub type Job<'a> = Box<dyn FnOnce() + Send + 'a>;

/// What runs the parts of the work, in any order or at once. The parts read secrets, so they run in the party's process.
/// Each thread that runs a job or a step needs 1 MB of stack in an optimized build.
pub trait Workers: Sync {
    /// The number of parts to cut the work into. A step takes at least 1 and at most 256. Outside version 3, the forming
    /// of shares and rests takes at most one for each eight pieces, rounded up, since each part keeps sums of its own.
    fn count(&self) -> usize;
    /// Runs each job to its end. A job that is not run ends the step with Refused, as refused memory does.
    #[cfg(not(lean))]
    fn run(&self, jobs: Vec<Job<'_>>);
}

/// One worker, which runs the jobs in turn.
pub struct Alone;

impl Workers for Alone {
    fn count(&self) -> usize {
        1
    }

    #[cfg(not(lean))]
    fn run(&self, jobs: Vec<Job<'_>>) {
        for job in jobs {
            job();
        }
    }
}

/// The most parts into which a step cuts its work.
const PARTS: usize = 1 << 8;

/// The number of parts, for the count that the workers name.
#[allow(clippy::manual_clamp)]
fn part_count(named: usize) -> usize {
    if named == 0 {
        1
    } else if named > PARTS {
        PARTS
    } else {
        named
    }
}

/// An empty vector with this capacity, or a refusal if the allocator refuses. A host that overcommits memory refuses
/// nothing here, and ends the process later.
fn space<T>(count: usize) -> Result<Vec<T>, Abort> {
    let mut out = Vec::new();
    if out.try_reserve_exact(count).is_ok() { Ok(out) } else { Err(Abort::Refused) }
}

/// A vector of zeros for secrets.
fn room<T: Clone + Zeroize>(count: usize, zero: T) -> Result<Zeroizing<Vec<T>>, Abort> {
    let mut out = space(count)?;
    out.resize(count, zero);
    Ok(Zeroizing::new(out))
}

/// cSHAKE256 under a label, on parts whose lengths the description fixes.
fn hash(label: &str, parts: &[&[u8]]) -> Xof {
    let mut x = Xof::labelled(label.as_bytes());
    absorb(&mut x, parts, 0);
    x
}

/// Absorbs the parts from one on. No call has more than six.
fn absorb(x: &mut Xof, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        x.absorb(parts[from]);
        absorb(x, parts, from + 1);
    }
}

fn secret<const N: usize>(x: Xof) -> Zeroizing<[u8; N]> {
    let mut out = Zeroizing::new([0u8; N]);
    x.finish().squeeze(&mut out[..]);
    out
}

/// A party in 2 bytes.
fn number(i: usize) -> [u8; 2] {
    (i as u16).to_le_bytes()
}

/// A set of parties in 8 bytes.
fn named(set: u32) -> [u8; 8] {
    (set as u64).to_le_bytes()
}

/// Absorbs polynomials, 4 bytes a value.
fn absorb_sums(x: &mut Xof, sums: &[gauss::Poly]) {
    let mut bytes = Zeroizing::new([0u8; 1024]);
    for j in 0..sums.len() {
        for c in 0..256 {
            bytes[4 * c..4 * c + 4].copy_from_slice(&(sums[j][c] as u32).to_le_bytes());
        }
        x.absorb(&bytes[..]);
    }
}

/// The digest of all common sums of a party, which its store keeps beside seeds.
fn drawn(salt: &Digest, i: usize, common: &[gauss::Poly]) -> Zeroizing<[u8; 32]> {
    let mut x = hash("glaze/key-drawn", &[salt, &number(i)]);
    absorb_sums(&mut x, common);
    secret(x)
}

/// Whether two strings of one length are equal, with no early exit. The answer is opened.
fn same(a: &[u8], b: &[u8]) -> bool {
    let mut d = 0;
    for i in 0..a.len() {
        d |= a[i] ^ b[i];
    }
    ct::open(core::hint::black_box(d) == 0)
}
