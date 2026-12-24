//! Tests of inner functions with their helpers, for tests/units.rs. The library has no test build of its own.
#![allow(missing_docs)]
pub use crate::admit::units as admit;
pub use crate::cholesky::units as cholesky;
pub use crate::coordinator::units as coordinator;
pub use crate::file::units as file;
pub use crate::fixed::units as fixed;
pub use crate::fixed_set::check_units as check;
pub use crate::fixed_set::keygen_units as keygen;
pub use crate::nonce::units as nonce;
pub use crate::pack::units as pack;
pub use crate::pick::units as pick;
pub use crate::prime::units as prime;
pub use crate::respond::units as respond;
pub use crate::round::units as round;
pub use crate::samples::units as samples;
pub use crate::session::units as session;
pub use crate::spectrum::units as spectrum;
pub use crate::steer::units as steer;
pub use crate::test::units as test;
pub use crate::view::units as view;
pub use crate::wipe::units as wipe;

use crate::group::Group;
use crate::params::{Places, Row};
use crate::spectrum::Tables;
use mldsa::SignedPoly;

/// A test on one row, and a test that takes a group under the matrix of the stored file, and this file.
pub type OnRow = fn(Row);
pub type Keyed = fn(&mut Group, &[u8]);

/// The rows of the tables.
pub fn rows() -> impl Iterator<Item = Row> {
    (0..32).filter_map(Row::find)
}
pub(crate) fn stream(seed: &[u8], n: usize) -> Vec<u8> {
    let mut out = vec![0; n];
    crate::hash::shake256(seed, &mut out);
    out
}
/// n values below the modulus: two bytes each of SHAKE256 on the seed, reduced.
pub(crate) fn below(seed: &[u8], n: usize, modulus: impl Fn(usize) -> u32) -> Vec<u16> {
    let b = stream(seed, 2 * n);
    (0..n).map(|p| (u32::from(u16::from_le_bytes([b[2 * p], b[2 * p + 1]])) % modulus(p)) as u16).collect()
}
/// In scored row number rho, from 0, the places 7 i + 11 rho + n mod 256 for i below m.
pub(crate) fn places(row: &Row, n: usize) -> Places {
    let m = row.m;
    let mut at: Vec<u8> = (0..row.refined()).map(|x| (7 * (x % m) + 11 * (x / m) + n) as u8).collect();
    at.chunks_mut(m).for_each(|row| row.sort());
    Places { m, at }
}
/// (a p^2 + p) mod size - size // 2 at place p.
pub(crate) fn values(polys: usize, a: usize, size: usize) -> Vec<SignedPoly> {
    let value = |p: usize| ((a * p * p + p) % size) as i32 - size as i32 / 2;
    (0..polys).map(|l| core::array::from_fn(|i| value(256 * l + i))).collect()
}
/// The strings of a number in four bytes and zeros, at the length of a value.
pub(crate) fn numbered(row: &Row) -> impl Iterator<Item = Vec<u8>> + use<> {
    let len = row.tilde();
    (0u32..).map(move |x| [&x.to_le_bytes()[..], &vec![0; len - 4]].concat())
}
/// Those that are fit.
pub(crate) fn fit_values(row: &Row) -> impl Iterator<Item = Vec<u8>> + use<> {
    let (row, tables) = (row.clone(), Tables::new());
    numbered(&row).filter(move |x| crate::pick::fit(&row, &tables, x).is_some())
}
/// c' of fit value number n.
pub(crate) fn challenge(row: &Row, n: usize) -> mldsa::Poly {
    crate::pick::short(&fit_values(row).nth(n).unwrap(), row.terms() + 1).unwrap()
}
