//! The public tests after the message: the tables of Mark and the count of hints.
use crate::profile::BETA;
use crate::profile::G;
use crate::profile::HIGH_ENTRIES;
use crate::profile::LOW_ENTRIES;
use seed_engine::fp::MOD;

/// The table of a slot. A row is a set of entries of B, one bit for each.
pub struct Table {
    /// The rows that hold all entries, one bit for each.
    pub full: u64,
    /// The other rows that are not empty, with their numbers.
    pub rows: Vec<(usize, u32)>,
}

/// The entries under n.
fn below(n: u32) -> u32 {
    if n < 32 { (1 << n) - 1 } else { u32::MAX }
}

/// The entries l with 32 h + l + v + beta under 2 beta + 1 modulo p.
fn row(v: u32, h: usize) -> u32 {
    let first = ((LOW_ENTRIES * h) as u32 + v + BETA) % MOD;
    below((2 * BETA + 1).saturating_sub(first)) | !below(MOD - first)
}

/// All rows. At most three are not constant.
pub fn table(v: u32) -> Table {
    let mut out = Table { full: 0, rows: Vec::with_capacity(3) };
    for h in 0..HIGH_ENTRIES {
        let row = row(v, h);
        if row == u32::MAX {
            out.full |= 1 << h;
        } else if row != 0 {
            out.rows.push((h, row));
        }
    }
    out
}

/// Whether u gives a hint under the shift e, a coefficient of c t_0.
pub fn hints(u: u32, e: i32, w1: u32) -> bool {
    if e > 0 { (u as i32) < e } else { e < 0 && u as i32 >= G as i32 + e + (w1 == 0) as i32 }
}

/// The result of the count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Count {
    /// The attempt closes.
    Closed,
    /// At most the bound of places can hint.
    Decided,
    /// The places that are sure, by their count, and those in doubt.
    Band(usize, Vec<usize>),
}

/// The least and the greatest value that passes the test on the low part.
const LEAST: u32 = BETA + 1;
const TOP: u32 = G - BETA - 1;

/// Whether an opened value lies outside its range.
fn outside(v: u32, range: u32) -> bool {
    v < LEAST || v > TOP + range
}

/// Whether the least and the greatest value under an opened value give a hint.
fn ends(v: u32, e: i32, w1: u32, range: u32) -> (bool, bool) {
    let low = if v < LEAST + range { LEAST } else { v - range };
    let high = if v > TOP { TOP } else { v };
    (hints(low, e, w1), hints(high, e, w1))
}

/// The count on the reply to Low, for a gate with values up to range.
pub fn count(v: &[u32], e: &[i32], w1: &[u32], range: u32, most: usize) -> Count {
    let (mut sure, mut doubt, mut over) = (0, Vec::new(), false);
    for i in 0..v.len() {
        over |= outside(v[i], range);
        let (a, b) = ends(v[i], e[i], w1[i], range);
        sure += (a & b) as usize;
        if a != b {
            doubt.push(i);
        }
    }
    if over || sure > most {
        Count::Closed
    } else if sure + doubt.len() <= most {
        Count::Decided
    } else {
        Count::Band(sure, doubt)
    }
}

/// Whether an opened mask lies in its range and does not pass the opened value.
fn fits(mask: u32, range: u32, v: u32) -> bool {
    mask <= range && mask <= v
}

/// The test on the reply to Band, which holds the gate on the places in doubt.
pub fn band(
    (v, e, w1): (&[u32], &[i32], &[u32]),
    (sure, doubt): (usize, &[usize]),
    m: &[u32],
    range: u32,
    most: usize,
) -> bool {
    let (mut all, mut good) = (sure, true);
    for k in 0..doubt.len() {
        let (i, mask) = (doubt[k], m[k]);
        good &= fits(mask, range, v[i]);
        all += (good && hints(v[i] - mask, e[i], w1[i])) as usize;
    }
    good && all <= most
}
