//! The key check on all active sets of one party at once, by sums over subsets (proofs/pingo-keys.md, section
//! 6). An active set leaves g - 1 parties idle. The weight of a piece in a rest reads only the count of its idle
//! holders, so it is a sum of terms over the subsets of the idle set, and the noises enter in the same way.
use super::Noises;
use super::Ramp;
use super::WEIGHT;
use crate::Abort;
use crate::memory::room;
use crate::memory::space;
use crate::params::Derived;
use crate::params::K;
use crate::params::KAPPA;
use crate::params::L;
use crate::params::choose;
use crate::shape;
use zeroize::Zeroizing;

/// Coefficients that one pass takes.
const SIDE: usize = 16;
/// The largest variance of a piece at which 16 bits are kept for a coefficient. The sampler stays within 2^15 there.
const NARROW: u64 = 1 << 20;

/// The values of one set in a pass, modulo 2^64.
type Line = [u64; SIDE];
type Lines = Zeroizing<Vec<Line>>;

fn add(to: &mut Line, from: &Line) {
    for i in 0..SIDE {
        to[i] = to[i].wrapping_add(from[i]);
    }
}

/// The terms t_a for which the sum of C(j, a) t_a over a is the weight at j.
fn terms(mut weights: Vec<u64>) -> Vec<u64> {
    for a in 1..weights.len() {
        for j in (a..weights.len()).rev() {
            weights[j] = weights[j].wrapping_sub(weights[j - 1]);
        }
    }
    weights
}

/// The sums of one party. A table has a line for each set of at most m among r parties: first the sets without the
/// first party, then those with it, each part in the same order for the parties after it.
struct Sums {
    n: usize,
    party: usize,
    /// The idle parties of an active set, and the other members of a group.
    idle: usize,
    members: usize,
    /// The lines of a table, by r and m.
    lines: Vec<Vec<usize>>,
    /// The terms of pieces and of noises, by the size of the subset.
    pieces: Vec<u64>,
    noises: Vec<u64>,
}

impl Sums {
    fn new(ramp: &Ramp, party: usize) -> Sums {
        let (g, size) = (ramp.g(), ramp.numbers[2] as usize);
        let mut lines = vec![vec![1; g]; ramp.n];
        for r in 0..ramp.n {
            for m in 1..g {
                let count = lines[r][m - 1] + if m <= r { choose(r, m) } else { 0 };
                lines[r][m] = count;
            }
        }
        // A piece with j idle holders has g - j holders in the active set, and these are T' at most.
        let (mut pieces, mut noises) = (vec![0; g], vec![0; size]);
        for k in 1..g.min(ramp.active) + 1 {
            pieces[g - k] = (((ramp.lcm / k as i64) << WEIGHT) - ramp.lcm * ramp.weight(k)) as u64;
        }
        for j in 0..size {
            noises[j] = (-ramp.lcm * ramp.numbers[7 + size - 1 - j] as i64) as u64;
        }
        let (pieces, noises) = (terms(pieces), terms(noises));
        Sums { n: ramp.n, party, idle: g - 1, members: size - 1, lines, pieces, noises }
    }

    /// The line of a set, read without this party, in the table for at most m among all others.
    fn line(&self, set: u64, mut m: usize) -> usize {
        let (mut out, mut r) = (0, self.n - 1);
        for p in 0..self.n {
            if p != self.party {
                r -= 1;
                if (set >> p) & 1 == 1 {
                    out += self.lines[r][m];
                    m -= 1;
                }
            }
        }
        out
    }

    /// The lines of sets of holders, in the table for the idle parties.
    fn lines_of(&self, held: &[u64]) -> Result<Vec<usize>, Abort> {
        let mut out = space(held.len())?;
        for h in 0..held.len() {
            out.push(self.line(held[h], self.idle));
        }
        Ok(out)
    }

    /// Adds the lines of equal sets, between a table for m and a table for m - 1 among r parties.
    fn pair(&self, more: &mut [Line], fewer: &mut [Line], r: usize, m: usize, to_more: bool) {
        if m > r || m == 1 {
            for a in 0..fewer.len() {
                if to_more {
                    add(&mut more[a], &fewer[a]);
                } else {
                    add(&mut fewer[a], &more[a]);
                }
            }
            return;
        }
        let (more, fewer) =
            (more.split_at_mut(self.lines[r - 1][m]), fewer.split_at_mut(self.lines[r - 1][m - 1]));
        self.pair(more.0, fewer.0, r - 1, m, to_more);
        self.pair(more.1, fewer.1, r - 1, m - 1, to_more);
    }

    /// Takes a table for m among r parties, one party at a time: each set gathers the lines of the sets that hold it,
    /// takes its term and its line of extra, and then gathers the lines of its subsets. extra is a table for e, or empty.
    fn spread(&self, table: &mut [Line], extra: &[Line], r: usize, m: usize, e: usize) {
        if r == 0 || m == 0 {
            for i in 0..SIDE {
                table[0][i] = table[0][i].wrapping_mul(self.pieces[self.idle - m]);
            }
            if !extra.is_empty() {
                add(&mut table[0], &extra[0]);
            }
            return;
        }
        let (without, with) = table.split_at_mut(self.lines[r - 1][m]);
        let extra = extra.split_at(extra.len().min(self.lines[r - 1][e]));
        self.pair(without, with, r - 1, m, true);
        self.spread(without, extra.0, r - 1, m, e);
        self.spread(with, extra.1, r - 1, m - 1, e.saturating_sub(1));
        self.pair(without, with, r - 1, m, false);
    }

    /// One pass. The table holds some coefficients of each piece at the line of its holders, and zeros elsewhere. It
    /// ends with 2^20 times the rest before its rounding at the line of each idle set. extra is room for the noises.
    fn pass(&self, table: &mut [Line], extra: &mut Lines, noises: &Noises, j: usize, from: usize) {
        extra.fill([0; SIDE]);
        for a in 0..noises.len() {
            let (group, noise) = (noises[a].0 & !(1 << self.party), &noises[a].1[j][from..from + SIDE]);
            let (mut part, mut more) = (group, group != noises[a].0);
            while more {
                let (to, term) = (self.line(part, self.members), self.noises[part.count_ones() as usize]);
                for i in 0..SIDE {
                    extra[to][i] = extra[to][i].wrapping_add(term.wrapping_mul(noise[i] as u64));
                }
                more = part != 0;
                part = part.wrapping_sub(1) & group;
            }
        }
        self.spread(table, extra, self.n - 1, self.idle, self.members);
    }
}

/// The rest times D, from the value that a pass gives.
fn rounded(y: u64) -> i64 {
    ((1u64 << (WEIGHT - 1)).wrapping_sub(y) as i64 >> WEIGHT).wrapping_neg()
}

/// One vector for each polynomial.
type Half = Vec<Zeroizing<Vec<i16>>>;

/// Room for both halves of count pieces.
fn halves(count: usize, wide: bool) -> Result<(Half, Half), Abort> {
    let (mut low, mut high) = (Vec::new(), Vec::new());
    for _ in 0..L + K {
        low.push(room(256 * count, 0)?);
        high.push(room(if wide { 256 * count } else { 0 }, 0)?);
    }
    Ok((low, high))
}

/// The pieces of a party, kept by polynomial. The idle sets are the sets of holders without the party.
pub struct Rests {
    sums: Sums,
    scale: i64,
    /// The line of each set of holders.
    at: Vec<usize>,
    /// The low 16 bits of each coefficient as a signed value, and the others unless pieces are narrow.
    low: Half,
    high: Half,
    /// Negative once a piece has not fitted or a rest has left its range.
    outside: Zeroizing<i64>,
}

impl Rests {
    /// Room for the pieces of these sets of holders, which are all those with the party.
    pub fn new(ramp: &Ramp, party: usize, held: &[u64]) -> Result<Rests, Abort> {
        let (sums, wide) = (Sums::new(ramp, party), ramp.numbers[3] > NARROW);
        let (at, (low, high)) = (sums.lines_of(held)?, halves(held.len(), wide)?);
        Ok(Rests { sums, scale: ramp.scale(), at, low, high, outside: Zeroizing::new(0) })
    }

    /// Keeps the piece of the holders at index h.
    pub fn put(&mut self, h: usize, piece: &[[i32; 256]]) {
        for j in 0..L + K {
            let (low, mut lost) = (&mut self.low[j][256 * h..256 * h + 256], 0);
            for i in 0..256 {
                low[i] = piece[j][i] as i16;
                lost |= piece[j][i] ^ low[i] as i32;
            }
            if self.high[j].is_empty() {
                *self.outside |= (lost | lost.wrapping_neg()) as i64;
            } else {
                for i in 0..256 {
                    self.high[j][256 * h + i] = (piece[j][i].wrapping_sub(low[i] as i32) >> 16) as i16;
                }
            }
        }
    }

    /// Writes polynomial j of each rest, cut to 32 bits, and drops this polynomial of the pieces.
    fn polynomial(
        &mut self,
        j: usize,
        noises: &Noises,
        table: &mut [Line],
        extra: &mut Lines,
        out: &mut [[i32; 256]],
    ) {
        let low = core::mem::replace(&mut self.low[j], Zeroizing::new(Vec::new()));
        let high = core::mem::replace(&mut self.high[j], Zeroizing::new(Vec::new()));
        let (most, mut outside) = (shape::range(j, self.scale), 0);
        for from in (0..256).step_by(SIDE) {
            table.fill([0; SIDE]);
            for h in 0..self.at.len() {
                let (line, x) = (&mut table[self.at[h]], 256 * h + from);
                for i in 0..SIDE {
                    line[i] = low[x + i] as u64;
                }
                if !high.is_empty() {
                    for i in 0..SIDE {
                        line[i] = line[i].wrapping_add((high[x + i] as u64) << 16);
                    }
                }
            }
            self.sums.pass(table, extra, noises, j, from);
            for h in 0..self.at.len() {
                for i in 0..SIDE {
                    let rest = rounded(table[self.at[h]][i]);
                    outside |= most.wrapping_sub(rest) | most.wrapping_add(rest);
                    out[h][from + i] = rest as i32;
                }
            }
        }
        *self.outside |= outside;
    }

    /// The sums S_p of Shape for one part, for each idle set.
    fn part(
        &mut self,
        from: usize,
        to: usize,
        noises: &Noises,
    ) -> Result<Zeroizing<Vec<[i128; KAPPA]>>, Abort> {
        let count = self.at.len();
        let mut table = room(self.sums.lines[self.sums.n - 1][self.sums.idle], [0; SIDE])?;
        let mut extra = room(self.sums.lines[self.sums.n - 1][self.sums.members], [0; SIDE])?;
        let (mut rests, mut out) = (room(count, [0; 256])?, room(count, [0; KAPPA])?);
        for j in from..to {
            self.polynomial(j, noises, &mut table, &mut extra, &mut rests);
            for h in 0..count {
                shape::add_square(&rests[h], &mut out[h]);
            }
        }
        Ok(out)
    }

    /// Whether the rest passes the key check in each active set.
    pub fn check(mut self, d: &Derived, noises: &Noises) -> Result<bool, Abort> {
        let second = self.part(L, L + K, noises)?;
        let first = self.part(0, L, noises)?;
        if ct::open(core::hint::black_box(*self.outside) < 0) {
            return Ok(false);
        }
        for h in 0..self.at.len() {
            if shape::check_squares(d, [&first[h], &second[h]], self.scale).is_err() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params;
    use crate::params::Row;
    use crate::ramp::Long;
    use crate::ramp::SIZE;
    use glaze::draw::Draw;

    /// The pieces and noises of a party, from the samplers of the row.
    fn drawn(ramp: &Ramp, party: usize, name: u8) -> (Vec<u64>, Vec<[i32; 256]>, Noises) {
        let held = crate::key::held(ramp, party).unwrap();
        let mut seeds = vec![0; 32 * held.len()];
        Draw::new("test", &[&[name]]).fill(&mut seeds);
        let mut pieces = vec![[0; 256]; (L + K) * held.len()];
        assert!(ramp.pieces(&[1; 64], &[2; 64], &held, &seeds, &mut ramp.lanes().unwrap(), &mut pieces));
        let (noises, good) = crate::key::noises(ramp, [&[1; 64], &[2; 64]], party, &held, &seeds).unwrap();
        assert!(good);
        (held, pieces, noises.to_vec())
    }

    /// The active set that leaves the other holders idle.
    fn active(row: &Row, party: usize, holders: u64) -> u64 {
        ((1 << row.n) - 1) ^ holders | 1 << party
    }

    fn direct(row: &Row, ramp: &Ramp, party: usize, all: &(Vec<u64>, Vec<[i32; 256]>, Noises)) -> Vec<Long> {
        let one = |&holders: &u64| {
            let (set, mut sums) = (active(row, party, holders), vec![0; ramp.width()]);
            ramp.add_pieces(&[set], &all.0, &all.1, &mut sums);
            ramp.finish(party, set, &sums, &all.2).1.clone()
        };
        all.0.iter().map(one).collect()
    }

    fn filled(ramp: &Ramp, party: usize, held: &[u64], pieces: &[[i32; 256]]) -> Rests {
        let mut out = Rests::new(ramp, party, held).unwrap();
        pieces.chunks(L + K).enumerate().for_each(|(h, piece)| out.put(h, piece));
        out
    }

    /// Whether all rests equal the direct ones.
    fn equal(mut rests: Rests, noises: &Noises, want: &[Long]) -> bool {
        let mut table = vec![[0; SIDE]; rests.sums.lines[rests.sums.n - 1][rests.sums.idle]];
        let mut extra = room(rests.sums.lines[rests.sums.n - 1][rests.sums.members], [0; SIDE]).unwrap();
        let mut out = vec![[0; 256]; want.len()];
        (0..L + K).all(|j| {
            rests.polynomial(j, noises, &mut table, &mut extra, &mut out);
            out.iter().zip(want).all(|(x, y)| x.map(i64::from) == y[j])
        }) && *rests.outside >= 0
    }

    #[test]
    fn rests_and_verdicts_equal_those_of_direct_sums_on_each_set() {
        let mut seen = [0; 2];
        for (row, name) in params::ROWS.iter().filter(|r| r.n <= 13).zip(0..) {
            let ramp = Ramp::new(row).unwrap();
            for party in if row.n < 13 { vec![0, row.n / 2, row.n - 1] } else { vec![name as usize] } {
                let all = drawn(&ramp, party, name);
                let want = direct(row, &ramp, party, &all);
                let sets: Vec<u64> = all.0.iter().map(|&h| active(row, party, h)).collect();
                let listed = super::super::subsets(row.n, row.active);
                assert_eq!(listed.iter().filter(|s| (*s >> party) & 1 == 1).count(), sets.len());
                assert!(listed.iter().all(|s| (s >> party) & 1 == 0 || sets.contains(s)));
                assert!(equal(filled(&ramp, party, &all.0, &all.1), &all.2, &want));
                // Controls: without the last term of the pieces, or of the noises, the rests differ.
                for control in 0..2 {
                    let mut cut = filled(&ramp, party, &all.0, &all.1);
                    let terms = if control == 0 { &mut cut.sums.pieces } else { &mut cut.sums.noises };
                    *terms.last_mut().unwrap() = 0;
                    assert!(!equal(cut, &all.2, &want));
                }
                // At a lower B some rests pass and some fail.
                let mut rests = filled(&ramp, party, &all.0, &all.1);
                let (second, first) =
                    (rests.part(L, L + K, &all.2).unwrap(), rests.part(0, L, &all.2).unwrap());
                for share in [100, 94] {
                    let mut d = params::derive(row);
                    d.b = d.b * share / 100;
                    let mut every = true;
                    for h in 0..want.len() {
                        let passes = shape::check(&d, &want[h], ramp.scale()).is_ok();
                        let here = shape::check_squares(&d, [&first[h], &second[h]], ramp.scale());
                        assert_eq!(here.is_ok(), passes);
                        seen[usize::from(passes)] += 1;
                        every &= passes;
                    }
                    assert_eq!(filled(&ramp, party, &all.0, &all.1).check(&d, &all.2), Ok(every));
                }
            }
        }
        assert!(seen[0] > 100 && seen[1] > 100, "{seen:?}");
    }

    /// Under a larger B, a rest with one long coefficient passes up to the end of its range and fails past it.
    #[test]
    fn a_rest_out_of_range_fails_beside_one_that_passes() {
        let row = params::row(5, 7, 5).unwrap();
        let (ramp, mut d) = (Ramp::new(&row).unwrap(), params::derive(&row));
        d.b *= 3;
        let mut all = drawn(&ramp, 3, 0);
        for (j, sign) in [(0, 1), (L - 1, -1), (L, -1), (L + K - 1, 1)] {
            let (old, mut inside, mut past) = (all.1[5 * (L + K) + j][77], 0, 1 << 24);
            while past - inside > 1 {
                let x = (inside + past) / 2;
                all.1[5 * (L + K) + j][77] = sign * x;
                let fits = |r: &Long| r[j][77].abs() <= shape::range(j, ramp.scale());
                *(if direct(&row, &ramp, 3, &all).iter().all(fits) { &mut inside } else { &mut past }) = x;
            }
            for (x, passes) in [(inside, true), (past, false), (i32::MAX, false)] {
                all.1[5 * (L + K) + j][77] = sign * x;
                let want = direct(&row, &ramp, 3, &all);
                assert_eq!(want.iter().all(|r| shape::check(&d, r, ramp.scale()).is_ok()), passes);
                assert_eq!(filled(&ramp, 3, &all.0, &all.1).check(&d, &all.2), Ok(passes));
            }
            all.1[5 * (L + K) + j][77] = old;
        }
    }

    /// Under the least B at which all rests pass, less one, only the longest fails. It lies in the first or the last set.
    #[test]
    fn the_first_and_the_last_set_are_checked() {
        let row = params::row(5, 5, 3).unwrap();
        let (ramp, mut d, mut seen) = (Ramp::new(&row).unwrap(), params::derive(&row), [false; 2]);
        for name in 0..60 {
            let all = drawn(&ramp, 1, name);
            let least = |rest: &Long| {
                let (mut fails, mut passes, mut d) = (0, 1 << 20, d);
                while passes - fails > 1 {
                    d.b = (fails + passes) / 2;
                    *(if shape::check(&d, rest, ramp.scale()).is_ok() { &mut passes } else { &mut fails }) =
                        d.b;
                }
                passes
            };
            let need: Vec<i64> = direct(&row, &ramp, 1, &all).iter().map(least).collect();
            let most = *need.iter().max().unwrap();
            for (end, h) in [0, need.len() - 1].into_iter().enumerate() {
                if need[h] == most && !seen[end] {
                    for (b, passes) in [(most, true), (most - 1, false)] {
                        d.b = b;
                        assert_eq!(filled(&ramp, 1, &all.0, &all.1).check(&d, &all.2), Ok(passes));
                    }
                    seen[end] = true;
                }
            }
            if seen == [true; 2] {
                return;
            }
        }
        panic!("no key has its longest rest at an end");
    }

    #[test]
    fn a_narrow_piece_that_does_not_fit_is_noticed() {
        let ramp = Ramp::new(&params::row(13, 19, 13).unwrap()).unwrap();
        let held = crate::key::held(&ramp, 0).unwrap();
        for (x, fits) in
            [(32_767, true), (-32_768, true), (32_768, false), (-32_769, false), (i32::MIN, false)]
        {
            let (mut rests, mut piece) = (Rests::new(&ramp, 0, &held[..2]).unwrap(), [[0; 256]; L + K]);
            piece[7][9] = x;
            rests.put(1, &piece);
            assert_eq!(*rests.outside >= 0, fits);
        }
        assert!(room(usize::MAX / 4, 0i16).is_err());
    }

    /// One pass on values of 12 bits, against direct sums on some sets.
    #[test]
    fn large_rows_agree_on_sampled_sets() {
        for row in params::ROWS.iter().filter(|r| r.n > 13) {
            let (ramp, party) = (Ramp::new(row).unwrap(), row.n / 3);
            let (held, mut sums) = (crate::key::held(&ramp, party).unwrap(), Sums::new(&ramp, party));
            let value =
                |h: usize, i: usize| ((h * SIDE + i) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) as i64 >> 52;
            let mut r = Draw::new("test", &[b"noise"]);
            let noise = |g: u64| (g, vec![core::array::from_fn(|_| r.u64() as i32 >> 13); L + K]);
            let noises: Noises = ramp.groups().unwrap().into_iter().map(noise).collect();
            for control in [false, true] {
                let mut table = vec![[0; SIDE]; sums.lines[row.n - 1][sums.idle]];
                for h in 0..held.len() {
                    table[sums.line(held[h], sums.idle)] = core::array::from_fn(|i| value(h, i) as u64);
                }
                let mut extra = room(sums.lines[row.n - 1][sums.members], [1; SIDE]).unwrap();
                sums.pass(&mut table, &mut extra, &noises, 4, 32);
                for a in (0..held.len()).step_by(held.len() / 7).chain([held.len() - 1]) {
                    let (set, mut plain) = (active(row, party, held[a]), vec![0; ramp.width()]);
                    for h in 0..held.len() {
                        let at = ((held[h] & set).count_ones() as usize - 1) * SIZE + 4 * 256 + 32;
                        (0..SIDE).for_each(|i| plain[at + i] += value(h, i));
                    }
                    let want = ramp.finish(party, set, &plain, &noises);
                    let got = table[sums.line(held[a], sums.idle)].map(rounded);
                    assert_eq!(got[..] == want.1[4][32..32 + SIDE], !control);
                }
                sums.pieces[2] = sums.pieces[2].wrapping_add(1 << WEIGHT);
            }
        }
    }
}
