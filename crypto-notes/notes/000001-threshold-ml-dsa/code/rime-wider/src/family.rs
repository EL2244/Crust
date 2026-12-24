//! The holder sets of the pieces: every set of g = N - T + 1 parties, or a family of m of them that a hash
//! of T, N and m fixes.
use crate::Parties;
use crate::labels;
use crate::lists;
use crate::params::Estimates;
use crate::params::Row;
use crate::params::Size;

/// The holder sets of a row, in the order in which the dealer draws their seeds.
pub(crate) fn holders(row: &Row) -> Vec<Parties> {
    if row.family == 0 { lists::all(row.n, row.g()) } else { random(row.t, row.n, row.family) }
}

/// m sets of g parties from SHAKE256 on "rime-wider/family", T, N and m in four bytes.
fn random(t: u16, n: u16, m: usize) -> Vec<Parties> {
    let mut head = b"rime-wider/family".to_vec();
    head.extend_from_slice(&[t as u8, n as u8]);
    head.extend_from_slice(&(m as u32).to_le_bytes());
    labels::sets(&head, n, n - t + 1, m)
}

/// The groups of one size of a family.
fn sized(row: &Row, s: &Size) -> Vec<Parties> {
    if s.count == 0 {
        return lists::all(row.n, s.size);
    }
    let mut head = b"rime-wider/groups".to_vec();
    head.extend_from_slice(&[row.t as u8, row.n as u8, s.size as u8]);
    head.extend_from_slice(&(s.count as u32).to_le_bytes());
    labels::sets(&head, row.n, s.size, s.count)
}

/// The groups of all sizes of a family, size after size.
fn all_sizes(row: &Row, sizes: &[Size]) -> Vec<Parties> {
    let mut out = Vec::new();
    for a in 0..sizes.len() {
        out.extend_from_slice(&sized(row, &sizes[a]));
    }
    out
}

/// The groups whose estimates parties subtract: every set of the row's size, or for each size of a family every set of
/// that size or count of them that a hash fixes, drawn as the holder sets are on "rime-wider/groups", T, N and the
/// size, and the count in four bytes.
pub(crate) fn groups(row: &Row) -> Vec<Parties> {
    match &row.estimates {
        Estimates::Every { size, .. } => lists::all(row.n, *size),
        Estimates::Family { sizes, .. } => all_sizes(row, sizes),
    }
}
