//! Lines of places, and how bands of words fill them.
use super::*;
use crate::outer::field::ED;

/// Lines (instances or row instances) of up to 64 places each, with the free places of each.
pub(super) struct Lines(pub(super) Vec<u64>);
impl Lines {
    /// The places free in all of the h lines from b on.
    #[inline]
    pub(super) fn common(&self, b: usize, h: usize) -> u64 {
        let mut m = !0;
        for &f in &self.0[b..b + h] {
            m &= f;
            if m == 0 {
                break;
            }
        }
        m
    }
    /// Takes the places of m in the h lines from b on.
    pub(super) fn take(&mut self, b: usize, h: usize, m: u64) {
        for f in &mut self.0[b..b + h] {
            *f &= !m
        }
    }
}
impl Lines {
    /// The first block of h lines in from..to whose common free places (at least need of them) satisfy f.
    pub(super) fn find<T>(
        &self,
        h: usize,
        from: usize,
        to: usize,
        need: u32,
        mut f: impl FnMut(usize, u64) -> Option<T>,
    ) -> Option<(usize, T)> {
        let mut b = from;
        'block: while b + h <= to {
            let mut m = !0u64;
            let start = b;
            for i in start..start + h {
                if self.0[i].count_ones() < need {
                    b = i + 1;
                    continue 'block;
                }
                m &= self.0[i];
                if m.count_ones() < need {
                    b += 1;
                    continue 'block;
                }
            }
            if let Some(t) = f(b, m) {
                return Some((b, t));
            }
            b += 1;
        }
        None
    }
}
/// A place for a band of w columns: the shortest free run that takes it, preferring runs that elements cannot
/// use.
pub(super) fn spot(m: u64, w: u32) -> Option<u32> {
    if runs(m, w) == 0 {
        return None;
    }
    let (mut r, mut best) = (m, (u32::MAX, 0));
    while r != 0 {
        let s = r.trailing_zeros();
        let len = (r >> s).trailing_ones();
        if len >= w {
            let small = w < ED as u32;
            let key = len + if small && len % ED as u32 >= w { 0 } else { 64 };
            if key < best.0 {
                best = (key, if small { s + len - w } else { s })
            }
        }
        r &= !(mask(len) << s);
    }
    Some(best.1)
}
/// Offsets for all bands in the mask, widest first.
pub(super) fn fit_all(mut m: u64, bands: &[(u32, u32)]) -> Option<Vec<u32>> {
    let mut idx: Vec<usize> = (0..bands.len()).collect();
    idx.sort_by_key(|&i| std::cmp::Reverse(bands[i].1));
    let mut o = vec![0; bands.len()];
    for i in idx {
        o[i] = spot(m, bands[i].1)?;
        m &= !(mask(bands[i].1) << o[i])
    }
    Some(o)
}
/// A band (slot and position) placed for the lines lo..lo + len of its array: band, lo, len, first instance,
/// column.
pub(super) type Piece = (u32, u32, u32, u32, u32);
/// The free columns while words are placed.
pub(super) struct Words {
    pub(super) l: Lines,
    /// The first instance past the call and AND banks.
    pub(super) w0: usize,
    /// The first instance of the statement.
    pub(super) end: usize,
    /// The most lines of an array that may go past the banks.
    pub(super) tall: usize,
    /// The words placed in the free columns of the AND banks.
    pub(super) in_n: usize,
    /// The words that must go to the free columns of the AND banks for the rest to fit.
    pub(super) must: usize,
}
impl Words {
    /// Places a band of w columns at offset o in the h lines from b on.
    #[expect(
        clippy::too_many_arguments,
        reason = "a piece's block, height, low line, slot, width and offset, and the list it joins"
    )]
    pub(super) fn put(&mut self, b: usize, h: usize, lo: u32, s: u32, w: u32, o: u32, out: &mut Vec<Piece>) {
        self.l.take(b, h, mask(w) << o);
        if b < self.w0 {
            self.in_n += h * w as usize
        }
        out.push((s, lo, h as u32, b as u32, o));
    }
    /// Places bands that fit in one block together, near the given blocks or at the given offsets if it can.
    #[expect(
        clippy::too_many_arguments,
        reason = "the bands, the block range, the preferred blocks and offsets, each a separate input of the search"
    )]
    pub(super) fn single(
        &mut self,
        h: usize,
        bands: &[(u32, u32)],
        from: usize,
        to: usize,
        near: &[usize],
        want: Option<&Vec<u32>>,
        out: &mut Vec<Piece>,
    ) -> Option<Vec<u32>> {
        let total: u32 = bands.iter().map(|b| b.1).sum();
        if total > 64 {
            return None;
        }
        let mut found = near
            .iter()
            .filter(|&&b| b + h <= self.end)
            .find_map(|&b| fit_all(self.l.common(b, h), bands).map(|o| (b, o)));
        if let Some(o) = want.filter(|_| found.is_none()) {
            let w = bands.iter().zip(o).fold(0, |m, (b, &o)| m | mask(b.1) << o);
            found = self.l.find(h, from, to, total, |_, m| (m & w == w).then(|| o.clone()));
        }
        let (b, o) = found.or_else(|| self.l.find(h, from, to, total, |_, m| fit_all(m, bands)))?;
        for (x, &o) in bands.iter().zip(&o) {
            self.put(b, h, 0, x.0, x.1, o, out)
        }
        Some(o)
    }
    /// Fills blocks that have at least least free columns with bands in order, looking ahead to close holes.
    #[expect(
        clippy::too_many_arguments,
        reason = "the band list, the block range and its limits, each a separate input of the search"
    )]
    pub(super) fn fill(
        &mut self,
        h: usize,
        lo: u32,
        bands: &mut Vec<(u32, u32)>,
        mut from: usize,
        to: usize,
        least: u32,
        out: &mut Vec<Piece>,
    ) {
        let (n, mut pos) = (bands.len(), 0);
        let mut done = vec![false; n];
        let mut left: u32 = bands.iter().map(|b| b.1).sum();
        while pos < n {
            let Some((b, mut m)) = self.l.find(h, from, to, least.min(left).max(1), |_, m| Some(m)) else {
                break;
            };
            let (mut k, mut miss, was) = (pos, 0, left);
            while k < n && miss < 48 && m != 0 {
                if !done[k] {
                    let (s, w) = bands[k];
                    match spot(m, w) {
                        Some(o) => {
                            m &= !(mask(w) << o);
                            self.put(b, h, lo, s, w, o, out);
                            done[k] = true;
                            left -= w
                        }
                        None => miss += 1,
                    }
                }
                k += 1;
            }
            while pos < n && done[pos] {
                pos += 1
            }
            from = b + if was == left { 1 } else { h };
        }
        let mut k = 0;
        bands.retain(|_| {
            k += 1;
            !done[k - 1]
        });
    }
    /// Places bands of h lines, splitting them in halves of lines where no block takes them whole.
    pub(super) fn spread(
        &mut self,
        h: usize,
        lo: u32,
        mut bands: Vec<(u32, u32)>,
        out: &mut Vec<Piece>,
    ) -> Option<()> {
        let (w0, end) = (self.w0, self.end);
        if h > self.tall || (h >= 4 && self.in_n < self.must) {
            self.fill(h, lo, &mut bands, 0, w0, 1, out)
        }
        if h <= self.tall {
            self.fill(h, lo, &mut bands, w0, end, 32, out);
            self.fill(h, lo, &mut bands, w0, end, 1, out);
            self.fill(h, lo, &mut bands, 0, w0, 1, out);
        }
        if bands.is_empty() {
            return Some(());
        }
        if h == 1 {
            return None;
        }
        self.spread(h - h / 2, lo, bands.clone(), out)?;
        self.spread(h / 2, lo + (h - h / 2) as u32, bands, out)
    }
}
