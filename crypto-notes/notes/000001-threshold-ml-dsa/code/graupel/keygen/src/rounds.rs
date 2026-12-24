//! The fields of rounds 23 to 32, which parties and the coordinator both read.
//!
//! In rounds 24 and 26 the first T parties, the uploaders, send fields of their own, which the coordinator sums. These
//! come first in a message and in a reply. In round 24 each uploader also sends dealt points, which come last.
use graupel::fips::{LEN_K, Q};
use graupel::hash::width;
use graupel::sharing;
use graupel_fhe::opening::{LIMBS, PRIMES};
use moulin_mpc::labels::Echo;
use moulin_mpc::parties::{Parties, Side};
use moulin_mpc::rounds::{check_commit, check_open, empty_echo};
use moulin_mpc::task::Kind;
use moulin_mpc::wire::{Field, Route, TAG, Vector};

pub use crate::claims::COIN;
use crate::claims::{ON_SHARES, numbers};
use crate::draws::places::{DIGITS, OPENING, PROJECTION};
use crate::layout::LONG_MASKS;
use crate::projection::{self, ALL_GROUPS};
use crate::upload::rows_in_order;

/// The first round after the engine: all open the secrets less the masks.
pub const MASK: usize = 23;
/// The upload of rows.
pub const UPLOAD: usize = 24;
/// The projections.
pub const PROJECT: usize = 26;
/// The digit sums.
pub const DIGIT_SUMS: usize = 28;
/// The lists on shares.
pub const LIST: usize = 29;
/// The commitments of the MAC check.
pub const COMMIT: usize = 30;
/// Their openings.
pub const OPEN: usize = 31;
/// The last round: tags on the stored key.
pub const STORE: usize = 32;
/// The values of a dealt point.
pub const POINT: usize = OPENING + ON_SHARES;
/// The bytes of a dealt point.
pub const POINT_BYTES: usize = sharing::length(POINT);
/// The echoes of the MAC check.
pub const CHECK_ECHOES: [Echo; 2] = [Echo::KeyCommit, Echo::KeyOpen];

/// All parties of a committee of this size, or its uploaders.
pub fn first(count: usize) -> Parties {
    Parties { kind: Kind::KeyGen, signers: numbers(count), new: 0 }
}

fn below(count: usize, modulus: u64) -> Vector {
    Vector { count, bits: width(modulus), modulus }
}

/// The list of round 29: ten values at each prime of Q.
fn list() -> Vec<Vector> {
    let mut out = Vec::with_capacity(LIMBS);
    for i in 0..LIMBS {
        out.push(below(ON_SHARES / LIMBS, PRIMES[i]));
    }
    out
}

/// The fields that all parties send.
pub fn of_all(round: usize) -> Vec<Field> {
    on_clean_stack!({
        match round {
            MASK => vec![Field::values(LONG_MASKS + COIN)],
            UPLOAD => Vec::new(),
            PROJECT => vec![Field::values(2 * PROJECTION)],
            DIGIT_SUMS => {
                vec![Field::values(DIGITS), empty_echo(Echo::Weights, Side::Signers, Side::Signers)]
            }
            LIST => vec![Field::values(COIN), Field::new(Route::Listed, &list())],
            COMMIT => vec![check_commit(CHECK_ECHOES[0])],
            OPEN => vec![check_open(CHECK_ECHOES[1])],
            STORE => vec![Field::new(Route::Handed, &[Vector::bytes(TAG)])],
            _ => vec![Field::values(COIN)],
        }
    })
}

/// Each limb of each row, and then t.
fn upload() -> Vec<Vector> {
    let (rows, mut entry) = (rows_in_order(), Vec::new());
    for r in 0..rows.len() {
        for i in 0..rows[r].primes.len() {
            entry.push(below(rows[r].count, rows[r].primes[i]));
        }
    }
    entry.push(below(LEN_K, Q));
    entry
}

/// The projections of each group, raised by half their range.
fn projections() -> Vec<Vector> {
    let mut entry = Vec::with_capacity(ALL_GROUPS);
    for b in 0..ALL_GROUPS {
        entry.push(Vector::integers(PROJECTION, projection::width(b)));
    }
    entry
}

/// The field that the uploaders alone send.
pub fn of_uploaders(round: usize) -> Option<Field> {
    if round == UPLOAD {
        Some(Field::new(Route::Summed, &upload()))
    } else if round == PROJECT {
        Some(Field::new(Route::Summed, &projections()))
    } else {
        None
    }
}

/// Whether the point of the party at place to follows from a stream that it shares with the uploader at place from:
/// it is one of the T - 1 parties that follow the uploader in cyclic order.
pub fn streamed(from: usize, to: usize, threshold: usize, parties: usize) -> bool {
    to != from && (to + parties - from) % parties < threshold
}

/// Whether that point travels.
pub fn travels(from: usize, to: usize, threshold: usize, parties: usize) -> bool {
    to != from && !streamed(from, to, threshold, parties)
}
