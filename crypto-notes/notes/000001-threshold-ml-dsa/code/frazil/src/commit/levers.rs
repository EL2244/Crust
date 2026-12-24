//! Terms of the wide part that are cut to one byte.
use super::places;
use super::spread;
use super::tops;
use crate::Abort;
use crate::profile::Profile;
use mldsa::Q;
use mldsa::ring;
use seed_engine::wire;
use zeroize::Zeroizing;

/// The digits r_y of a term.
const DIGITS: usize = 8;

/// Appends the top digits of the wide terms, and the digits of the narrow ones.
pub fn put(mut wide: Zeroizing<Vec<u32>>, narrow: &[u32], digits: usize, out: &mut Vec<u8>) {
    tops(&mut wide, DIGITS);
    ct::open_slice(&wide);
    ct::open_slice(narrow);
    wire::put_values(out, &wide, DIGITS);
    wire::put_values(out, narrow, digits);
}

/// Adds both parts of holder j, whose length was tested.
pub fn take(
    p: &Profile,
    (attempt, j): (usize, usize),
    b: &[u8],
    e: &mut [u32],
    digits: &mut [u32],
) -> Result<(), Abort> {
    let (first, second) = b.split_at(places(p, 0, attempt, j));
    let narrow = wire::take_values(second, places(p, 1, attempt, j), p.digits)?;
    spread(p, (0, attempt, j), &wire::take_values(first, first.len(), DIGITS)?, e);
    spread(p, (1, attempt, j), &narrow, digits);
    Ok(())
}

/// Puts the middle of the range that each sum of digits names in its place.
pub fn middle(p: &Profile, e: &mut [u32]) {
    for i in 0..e.len() {
        let twice = 2 * (e[i] & ((1 << DIGITS) - 1)) as u64 + p.panels[0] as u64;
        e[i] = ring::reduce((Q as u64 * twice + (1 << DIGITS)) >> (DIGITS + 1));
    }
}
