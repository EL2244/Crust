//! The parameters of an outer proof, as the system's key holds them (outer proof, sections 6, 7.2 and 10).

use crate::Error;
use crate::Layout;
use crate::layout::MAX_KINDS;
use crate::layout::Stack;
use crate::layout::check_layout;
use crate::outer::keccak_layers::Sizes;
use alloc::vec::Vec;

/// The word that names this format.
const FORMAT: u64 = 5;
/// The points at which both halves are sampled before a fold.
pub(crate) const SAMPLES: usize = 5;
/// The bits from the field's 128 to the target of 142.
const POW_BITS: u32 = 14;

/// The grinding value of Pow(deg).
pub(crate) const fn pow_grind(deg: u32) -> u32 {
    u32::BITS - deg.saturating_sub(1).leading_zeros() + POW_BITS
}
/// The bits of the nonce for a grinding value.
pub(crate) const fn nonce_width(grind: u32) -> u32 {
    grind % 64 + if grind < 64 { 5 } else { 6 }
}

/// One committed level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Level {
    /// The folds.
    pub(crate) k: usize,
    /// The variables left after them.
    pub(crate) n: usize,
    /// The tree has 2^depth rows.
    pub(crate) depth: usize,
    pub(crate) words: usize,
    /// The grinding value of the queries.
    pub(crate) gq: u32,
    /// The queries.
    pub(crate) t: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct Params {
    pub(crate) ix: u64,
    pub(crate) lay: Layout,
    /// The grinding value of step 6.
    pub(crate) gm: u32,
    pub(crate) levels: Vec<Level>,
    pub(crate) acc_vars: usize,
    pub(crate) payload: usize,
    /// NB.
    pub(crate) nonce_bits: usize,
}

/// A grinding value in range.
pub(crate) fn grinding(w: u64) -> Result<u32, Error> {
    if w % 64 >= 1 && w % 64 <= 56 && w / 64 < 8 { Ok(w as u32) } else { Err(Error::Encoding) }
}

impl Params {
    /// Reads the layout, the format, gm, the levels, NV, the payload's length and the number of the set.
    pub(crate) fn from_words(w: &[u64], stack: Stack) -> Result<Self, Error> {
        if w.len() < 8 {
            return Err(Error::Encoding);
        }
        let lay = Layout::from_words(&w[..8])?;
        check_layout(&lay, stack)?;
        if w.len() < 14 || w[8] != FORMAT || w[10] < 2 || w[10] > 4 {
            return Err(Error::Encoding);
        }
        let end = w.len() - 3;
        let (gm, nl, acc_vars, payload, ix) = (w[9], w[10], w[end], w[end + 1], w[end + 2]);
        if (end - 11) as u64 != 4 * nl || acc_vars > 1 << 10 || payload > 1 << 16 || ix >= MAX_KINDS {
            return Err(Error::Encoding);
        }
        let levels = read_levels(&lay, &w[11..end])?;
        let mut kind = Self {
            ix,
            lay,
            gm: grinding(gm)?,
            levels,
            acc_vars: acc_vars as usize,
            payload: payload as usize,
            nonce_bits: 0,
        };
        kind.nonce_bits = front_nonce_bits(&lay)? + kind.nonce_bits_after_front();
        Ok(kind)
    }
    /// The bits of the nonces of steps 4 to 7.
    pub(crate) fn nonce_bits_after_front(&self) -> usize {
        let m = self.lay.m();
        let rows = pow_width(m + 7) + (m - 5) * pow_width(3) + 5 * pow_width(4);
        let (mut levels, mut last) = (0, 0);
        for i in 0..self.levels.len() {
            let l = self.levels[i];
            levels += l.k * pow_width(4) + l.k.saturating_sub(1) * pow_width(1) + nonce_width(l.gq) as usize;
            last = l.n
        }
        rows + nonce_width(self.gm) as usize + levels + last * pow_width(2)
    }
}
fn read_levels(lay: &Layout, w: &[u64]) -> Result<Vec<Level>, Error> {
    let mut levels = Vec::new();
    let mut before = lay.mu as u64;
    for i in 0..w.len() / 4 {
        let level = read_level(lay, i == 0, before, [w[4 * i], w[4 * i + 1], w[4 * i + 2], w[4 * i + 3]])?;
        before = level.n as u64;
        levels.push(level)
    }
    Ok(levels)
}
/// A level, where "before" variables are left.
fn read_level(lay: &Layout, first: bool, before: u64, w: [u64; 4]) -> Result<Level, Error> {
    let (k, rate, gq, t) = (w[0], w[1], w[2], w[3]);
    let most = if first { 26 } else { 27 };
    if k < 1 || k > 8 || k + 3 > before || rate < 1 || rate > most || t < 1 || t > 256 {
        return Err(Error::Encoding);
    }
    let n = before - k;
    let words = if first { lay.top() >> n } else { 2 << k };
    if n + rate > most || first && !(lay.cut.is_multiple_of(1 << n) && words >= 1 && words <= 64) {
        return Err(Error::Encoding);
    }
    Ok(Level {
        k: k as usize,
        n: n as usize,
        depth: (n + rate) as usize,
        words: words as usize,
        gq: grinding(gq)?,
        t: t as usize,
    })
}
fn pow_width(deg: usize) -> usize {
    nonce_width(pow_grind(deg as u32)) as usize
}
/// The bits of the nonces of step 3.
fn front_nonce_bits(lay: &Layout) -> Result<usize, Error> {
    let s = Sizes::of(lay)?;
    let top = pow_width(13 + s.v) + (6 + s.lu) * pow_width(2) + (4 + s.lf) * pow_width(3) + pow_width(5);
    let lower = 9 * pow_width(3) + s.v * pow_width(2) + pow_width(5);
    Ok(top + 5 * lower + (6 + s.lf) * pow_width(2))
}
