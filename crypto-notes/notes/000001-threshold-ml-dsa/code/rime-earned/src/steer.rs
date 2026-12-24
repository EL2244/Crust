//! The coordinator's search for an offset of low score. For each of 128 runs of Centre it screens the 512 turns of
//! the short vector on phases of 16 bits, row by row, and scores the few that are left as a party does. All values are public, and no party relies on the search.
use crate::file::File;
use crate::file::first_column;
use crate::file::turned;
use crate::group::Group;
use crate::params::CELL;
use crate::params::Row;
use crate::view;
use mldsa::Poly;
use mldsa::Q;

/// The image of the short vector, its phases under all rotations, and the bounds of the screen after each row.
pub(crate) struct Steering {
    image: Vec<Poly>,
    /// Entry 512 + i - e of a row is the phase of coefficient i of X^e times the image.
    first: Vec<Vec<u16>>,
    bounds: Vec<u32>,
}

/// An index and its score.
#[derive(Clone, Copy)]
struct Best {
    index: u16,
    score: u32,
}

/// The place of x inside its cell, in units of 2^-16 cells.
fn phase(x: u32) -> u16 {
    ((u64::from(x) * 65536 + u64::from(CELL / 2)) / u64::from(CELL) % 65536) as u16
}
fn phases(a: &Poly) -> Vec<u16> {
    let mut out = Vec::with_capacity(768);
    for y in 0..768 {
        out.push(if y / 256 == 1 { phase((Q - a[y % 256]) % Q) } else { phase(a[y % 256]) });
    }
    out
}
/// The sums of the scores and of their squares over all indices mod L.
fn moments(row: &Row) -> (u64, u64) {
    let (mut one, mut two) = (0, 0);
    for b in 0..row.l {
        let s = u64::from(view::score(row, &[b.min(row.l - b) as u8]));
        one += s;
        two += s * s;
    }
    (one, two)
}
/// The bound after r rows. On an offset that ends at S0 the partial sum has about the mean r S0 over the
/// number of scored rows, and the bound
/// lies 2.5 deviations above it. Three times cap covers the places that phases put into a neighbouring step.
fn bound(row: &Row, r: u64) -> u32 {
    let ((one, two), l, all) = (moments(row), u64::from(row.l), row.scored() as u64);
    let spread = (256 * r * (all - r) * (two * l - one * one) / (all * l * l)).isqrt();
    (r * u64::from(row.s0) / all + 5 * spread / 2 + 3 * u64::from(row.cap)) as u32
}

/// The score of one row, from phases.
#[inline(always)]
fn row_score(row: &Row, x: &[u16], turned: &[u16]) -> u32 {
    let (x, turned) = (&x[..256], &turned[..256]);
    let (l, half, d0, cap) = (row.l & 255, (32768 / row.l) as u16, row.d0 as u16, row.cap as u16);
    let mut lanes = [0u16; 16];
    for a in 0..16 {
        for b in 0..16 {
            let size = (x[16 * a + b].wrapping_add(turned[16 * a + b]) as i16).unsigned_abs();
            let gain = (u32::from(size.wrapping_add(half)).wrapping_mul(l) >> 16) as u16;
            let t = gain.saturating_sub(d0);
            lanes[b] = lanes[b].wrapping_add(t.wrapping_mul(t).wrapping_mul(t).min(cap));
        }
    }
    let mut sum = 0u32;
    for b in 0..16 {
        sum = sum.wrapping_add(u32::from(lanes[b]));
    }
    sum
}

impl Steering {
    pub(crate) fn new(g: &Group, file: &File) -> Self {
        let (image, mut first, mut bounds) = (first_column(g, &file.v0), Vec::new(), Vec::new());
        for s in 0..g.row.scored() {
            first.push(phases(&image[s + 1]));
            bounds.push(bound(&g.row, s as u64 + 1));
        }
        Self { image, first, bounds }
    }
    /// Whether the turn e passes the screen.
    #[inline(always)]
    fn passes(&self, row: &Row, x: &[u16], e: usize) -> bool {
        let (mut sum, mut s, scored) = (0, 0, self.bounds.len());
        while s < scored && (s == 0 || sum <= self.bounds[s - 1]) {
            sum += row_score(row, &x[256 * s..], &self.first[s][512 - e..]);
            s += 1;
        }
        s == scored && sum <= self.bounds[scored - 1]
    }
    /// The turns that pass the screen beside the image of one centre.
    #[inline(never)]
    fn screen(&self, row: &Row, start: &[u16], o: &[u32]) -> Vec<usize> {
        let (mut x, mut out) = (vec![0u16; start.len()], Vec::new());
        for p in 0..start.len() {
            x[p] = start[p].wrapping_add(phase(o[256 + p]));
        }
        for e in 0..512 {
            if self.passes(row, &x, e) {
                out.push(e);
            }
        }
        out
    }
    /// The score under the image of a centre and the turn e.
    fn exact(&self, row: &Row, base: &[u16], o: &[u32], e: usize) -> u32 {
        let mut sum = o.to_vec();
        for p in 256..sum.len() {
            sum[p] = mldsa::ring::add(sum[p], turned(&self.image[p / 256], e, p % 256));
        }
        view::score(row, &view::gains(row, base, &sum))
    }
    /// The better of best and the turns beside centre b.
    fn better(&self, g: &Group, file: &File, base: &[u16], start: &[u16], b: usize, best: Best) -> Best {
        let o = file.image(g, &file.centre_for(g, b, base), b);
        let (left, mut out) = (self.screen(&g.row, start, &o), best);
        for a in 0..left.len() {
            let score = self.exact(&g.row, base, &o, left[a]);
            if score < out.score {
                out = Best { index: (512 * b + left[a]) as u16, score };
            }
        }
        out
    }
    /// The index of least score among those that pass the screen, if it meets (C4). base holds S less the low pads.
    pub(crate) fn steer(&self, g: &Group, file: &File, base: &[u16]) -> Option<u16> {
        let (row, mut start) = (&g.row, Vec::with_capacity(g.row.places()));
        let mut best = Best { index: 0, score: row.s0 + 1 };
        for p in 256..row.places() {
            start.push(((u32::from(base[p]) % row.l * 65536 + row.l / 2) / row.l) as u16);
        }
        for b in 0..128 {
            best = self.better(g, file, base, &start, b, best);
        }
        if best.score <= row.s0 { Some(best.index) } else { None }
    }
}

#[cfg(feature = "trial-rows")]
pub mod units;
