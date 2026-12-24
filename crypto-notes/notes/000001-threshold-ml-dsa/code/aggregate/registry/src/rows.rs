//! The rows that an index holds: 37 from its key, and 36 from its matrix for each of two primes.
use crate::code::{Q0, Q1};
use aggregate_digest::{KeyMatrix, address, matrix_of, stream};
use alloc::vec::Vec;
use mldsa::encode::pk_decode;
use mldsa::hash::tr;
use mldsa::keccak::Xof;
use mldsa::params::Set;
use mldsa::ring::{Poly, intt};
use mldsa::sample::try_expand_a;

/// The bytes of an ML-DSA-65 public key.
pub const KEY_BYTES: usize = 1952;
pub(crate) const KEY_ROWS: usize = 37;
pub(crate) const MATRIX_ROWS: usize = 36;
const ABSENT: [u8; 20] = *b"aggregate/absent-key";

/// The rows of all indices in order.
pub(crate) struct Rows {
    pub(crate) keys: Vec<Poly>,
    pub(crate) first: Vec<Poly>,
    pub(crate) second: Vec<Poly>,
}

fn negated(t1: &Poly) -> Poly {
    let mut row = [0; 256];
    for u in 0..256 {
        row[u] = ((Q0 - (u64::from(t1[u]) << 13)) % Q0) as u32;
    }
    row
}

fn half_bytes(tr: &[u8; 64]) -> Poly {
    let mut row = [0; 256];
    for u in 0..128 {
        row[u] = u32::from((tr[u / 2] >> (4 * (u % 2))) & 15);
    }
    row
}

fn push_matrix_row(out: &mut Vec<Poly>, row: &[Poly; 7]) {
    for s in 0..5 {
        let mut a = row[s];
        intt(&mut a);
        out.push(a);
    }
}

/// Adds A, -2^13 t1 and the last row. It says false if ExpandA passes its bound.
fn push_key(out: &mut Vec<Poly>, key: &[u8], last: &Poly) -> bool {
    let mut t1 = [[0; 256]; 6];
    let rho = pk_decode(Set::MlDsa65, key, &mut t1);
    let (a, whole) = try_expand_a(Set::MlDsa65, &rho);
    for r in 0..6 {
        push_matrix_row(out, &a.rows[r]);
    }
    for r in 0..6 {
        out.push(negated(&t1[r]));
    }
    out.push(*last);
    whole
}

fn residues<const Q: u64>(entry: &[u64; 256]) -> Poly {
    let mut row = [0; 256];
    for u in 0..256 {
        row[u] = (entry[u] % Q) as u32;
    }
    row
}

fn push_matrix(rows: &mut Rows, m: &KeyMatrix) {
    for i in 0..MATRIX_ROWS {
        rows.first.push(residues::<Q0>(&m.entries()[i]));
        rows.second.push(residues::<Q1>(&m.entries()[i]));
    }
}

fn push_index(rows: &mut Rows, key: &[u8; KEY_BYTES]) -> bool {
    match matrix_of(&stream(&address(key))) {
        Some(m) => {
            push_matrix(rows, &m);
            push_key(&mut rows.keys, key, &half_bytes(&tr(key)))
        }
        None => false,
    }
}

/// The rows of an index with no key: those of a fixed key with a last row that no key has.
fn absent() -> (Vec<Poly>, bool) {
    let mut key = [0; KEY_BYTES];
    Xof::shake256().with(&ABSENT).finish().squeeze(&mut key);
    let mut last = [0; 256];
    for u in 0..128 {
        last[u] = 16;
    }
    let mut out = Vec::new();
    let whole = push_key(&mut out, &key, &last);
    (out, whole)
}

/// The rows of 'size' indices, or the first index whose key has no matrix or no A.
pub(crate) fn rows(keys: &[[u8; KEY_BYTES]], size: usize) -> Result<Rows, usize> {
    let mut rows = Rows { keys: Vec::new(), first: Vec::new(), second: Vec::new() };
    for i in 0..keys.len() {
        if !push_index(&mut rows, &keys[i]) {
            return Err(i);
        }
    }
    let (empty, whole) = absent();
    if !whole {
        return Err(keys.len());
    }
    let zero = KeyMatrix::zero();
    for _ in keys.len()..size {
        push_matrix(&mut rows, &zero);
        rows.keys.extend_from_slice(&empty);
    }
    Ok(rows)
}
