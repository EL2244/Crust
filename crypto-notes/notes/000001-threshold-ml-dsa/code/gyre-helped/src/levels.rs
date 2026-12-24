//! How key generation deals values in two forms that it can test against each other, how it tests them, and how
//! helpers hand their points to holders in setting B.
//!
//! A dealer with values v gives each helper its point of two polynomials for each value: a *share* of degree h whose
//! value at 0 is v, and a *level* of degree k' + h - 1 whose values at the k' lanes 0, -1, ..., -(k' - 1) all equal
//! v, which is the form v + Z(x) r(x) with r of degree below h. h helpers take their points of both from streams
//! that they share with the dealer, which fixes both polynomials, and the dealer sends the other points under pads.
//!
//! The test opens, for a coin gamma in F_{q^16}, the combination sum_j gamma^(j + 1) v_j of all dealt values plus
//! the helpers' blinds, once through the shares and once through the levels. Every component must fit its degree,
//! and each lane of the level combination must equal the share combination at 0. The blinds are dealt in the same
//! two forms, so while one helper is honest, the opened polynomials are uniform given the dealt values.
use crate::extension::{Ext, F16};
use crate::field::{add, mul, sub};
use crate::hash::Stream;
use crate::hash::{self, Digest};
use crate::pack::{Geometry, dot, lane, point, weights};
use alloc::vec::Vec;

/// Values of a blind: the 16 components of one element of F_{q^16}.
pub const BLIND: usize = 16;

/// The streams of a dealing.
#[derive(Clone, Copy)]
pub enum Use {
    /// Points of shares at a seeded helper.
    Share = 0,
    /// Points of levels at a seeded helper.
    Level = 1,
    /// Pads on sent points.
    Pad = 2,
    /// Points of a helper's masks at a seeded holder (setting B).
    Mask = 3,
    /// Pads on sent points of masks.
    MaskPad = 4,
}

/// The stream from dealer to receiver (party numbers) for one use in a run.
pub fn stream(key: &[u8; 32], run: &Digest, what: Use, dealer: usize, receiver: usize) -> Stream {
    let (a, b) = ((dealer as u32).to_le_bytes(), (receiver as u32).to_le_bytes());
    hash::stream(b"gyre-helped/forms", &[key, run, &[what as u8], &a, &b])
}

/// The h helpers of m that take their points from streams when party dealer deals. A helper (dealer < m in both
/// settings) skips itself; holder j of setting B starts at helper j mod m.
pub fn seeded(m: usize, h: usize, dealer: usize, is_helper: bool, holder: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(h);
    for t in 0..h {
        out.push(if is_helper { (dealer + 1 + t) % m } else { (holder + t) % m });
    }
    out
}

/// Whether helper a is among the seeded helpers.
pub fn is_seeded(seeds: &[usize], a: usize) -> bool {
    let mut found = false;
    for t in 0..seeds.len() {
        if seeds[t] == a {
            found = true;
        }
    }
    found
}

/// A dealer's public tables: for each helper that is not seeded, the weights over (v, seed points) of its point of a
/// share and of a level; empty rows for seeded helpers.
pub struct Form {
    /// The seeded helpers.
    pub seeds: Vec<usize>,
    share: Vec<Vec<u32>>,
    level: Vec<Vec<u32>>,
}

impl Form {
    /// The tables for m helpers, h corrupt, level k' and the given seeded helpers.
    pub fn new(m: usize, level: usize, seeds: Vec<usize>) -> Form {
        let h = seeds.len();
        let (mut share_nodes, mut level_nodes) = (Vec::with_capacity(h + 1), Vec::with_capacity(level + h));
        share_nodes.push(0);
        for s in 0..level {
            level_nodes.push(lane(s));
        }
        for t in 0..h {
            share_nodes.push(point(seeds[t]));
            level_nodes.push(point(seeds[t]));
        }
        let (mut share, mut levels) = (Vec::with_capacity(m), Vec::with_capacity(m));
        for b in 0..m {
            if is_seeded(&seeds, b) {
                share.push(Vec::new());
                levels.push(Vec::new());
            } else {
                share.push(weights(&share_nodes, &[point(b)])[0].clone());
                levels.push(level_row(&weights(&level_nodes, &[point(b)])[0], level));
            }
        }
        Form { seeds, share, level: levels }
    }
}

/// A row over (lanes, seeds) with the lane weights summed into one weight for v.
fn level_row(row: &[u32], level: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(row.len() - level + 1);
    let mut first = 0;
    for s in 0..level {
        first = add(first, row[s]);
    }
    out.push(first);
    for t in level..row.len() {
        out.push(row[t]);
    }
    out
}

/// The points of a dealer's two polynomials at each helper. Helper b's list holds (share, level) for each value in
/// order; seeded helpers get empty lists.
pub struct Dealt {
    /// For each helper, its share and level points, interleaved.
    pub points: Vec<Vec<u32>>,
}

impl Drop for Dealt {
    fn drop(&mut self) {
        for i in 0..self.points.len() {
            zeroize::Zeroize::zeroize(&mut self.points[i]);
        }
    }
}

/// One value's row at helper b: v times the first weight plus the weighted seed points.
fn at_row(row: &[u32], v: u32, seeds: &[u32]) -> u32 {
    let mut sum = mul(row[0], v);
    for t in 0..seeds.len() {
        sum = add(sum, mul(row[1 + t], seeds[t]));
    }
    sum
}

/// The dealer's points at every helper that is not seeded, before pads. keys[a] is the run key with helper a.
pub fn deal(form: &Form, keys: &[[u8; 32]], run: &Digest, dealer: usize, values: &[u32]) -> Dealt {
    let (m, h) = (form.share.len(), form.seeds.len());
    let (mut shares, mut levels) = (Vec::with_capacity(h), Vec::with_capacity(h));
    for t in 0..h {
        let a = form.seeds[t];
        shares.push(stream(&keys[a], run, Use::Share, dealer, a));
        levels.push(stream(&keys[a], run, Use::Level, dealer, a));
    }
    let mut points = Vec::with_capacity(m);
    for b in 0..m {
        // Each list has its full length at once, so that it leaves no copy behind as it grows.
        points.push(Vec::with_capacity(if form.share[b].is_empty() { 0 } else { 2 * values.len() }));
    }
    let (mut s, mut l) = (alloc::vec![0u32; h], alloc::vec![0u32; h]);
    for c in 0..values.len() {
        for t in 0..h {
            s[t] = hash::uniform(&mut shares[t]);
            l[t] = hash::uniform(&mut levels[t]);
        }
        for b in 0..m {
            if !form.share[b].is_empty() {
                points[b].push(at_row(&form.share[b], values[c], &s));
                points[b].push(at_row(&form.level[b], values[c], &l));
            }
        }
    }
    zeroize::Zeroize::zeroize(&mut s);
    zeroize::Zeroize::zeroize(&mut l);
    Dealt { points }
}

/// Adds (or, to undo, subtracts) the pads from dealer to receiver on a list of points.
pub fn pad(
    key: &[u8; 32],
    run: &Digest,
    what: Use,
    (dealer, receiver): (usize, usize),
    values: &mut [u32],
    add_pads: bool,
) {
    let mut s = stream(key, run, what, dealer, receiver);
    for i in 0..values.len() {
        let p = hash::uniform(&mut s);
        values[i] = if add_pads { add(values[i], p) } else { sub(values[i], p) };
    }
}

/// A seeded helper's points of n values from a dealer: (share, level) interleaved, from the two streams.
pub fn from_streams(key: &[u8; 32], run: &Digest, (dealer, receiver): (usize, usize), n: usize) -> Vec<u32> {
    let mut share = stream(key, run, Use::Share, dealer, receiver);
    let mut level = stream(key, run, Use::Level, dealer, receiver);
    let mut out = Vec::with_capacity(2 * n);
    for _ in 0..n {
        out.push(hash::uniform(&mut share));
        out.push(hash::uniform(&mut level));
    }
    out
}

/// This helper's points of the two combinations: sum over dealt values of gamma^(j + 1) times the point, plus the
/// blinds with weight 1. points[d] holds dealer d's interleaved points, whose first keyed[d] values are a
/// holder's key and whose last BLIND values, if blinds[d], are a blind.
pub fn combination(gamma: F16, points: &[Vec<u32>], keyed: &[usize], blinds: &[bool]) -> (F16, F16) {
    let (mut share, mut level) = (F16::ZERO, F16::ZERO);
    let mut power = gamma;
    for d in 0..points.len() {
        for c in 0..keyed[d] {
            share = share.plus(power.scale(points[d][2 * c]));
            level = level.plus(power.scale(points[d][2 * c + 1]));
            power = power.times(gamma);
        }
        if blinds[d] {
            let (s, l) = blind_of(&points[d], keyed[d]);
            share = share.plus(s);
            level = level.plus(l);
        }
    }
    (share, level)
}

/// The blind's share and level points, which follow the dealer's key values.
fn blind_of(points: &[u32], from: usize) -> (F16, F16) {
    let (mut s, mut l) = ([0u32; BLIND], [0u32; BLIND]);
    for e in 0..BLIND {
        s[e] = points[2 * (from + e)];
        l[e] = points[2 * (from + e) + 1];
    }
    (Ext(s), Ext(l))
}

/// What the test of form refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// A component does not fit its degree.
    Degree,
    /// A lane of the level combination differs from the share combination at 0.
    Lane,
}

/// The test on all helpers' opened points: lists[a] holds helper a's 16 share components and then its 16 level
/// components. The geometry has one lane, at x = 0, and to_levels holds k' rows of m weights to the level's lanes.
pub fn test(geo: &Geometry, lists: &[Vec<u32>], level: usize, to_levels: &[Vec<u32>]) -> Result<(), Refusal> {
    let (m, h) = (geo.m, geo.h);
    let mut column = alloc::vec![0u32; m];
    let (mut degrees_ok, mut lanes_ok) = (true, true);
    for e in 0..BLIND {
        for a in 0..m {
            column[a] = lists[a][e];
        }
        degrees_ok = degrees_ok && geo.fits(&column, h);
        let at_zero = dot(&geo.to_lanes[0], &column);
        for a in 0..m {
            column[a] = lists[a][BLIND + e];
        }
        degrees_ok = degrees_ok && geo.fits(&column, level + h - 1);
        for s in 0..level {
            if dot(&to_levels[s], &column) != at_zero {
                lanes_ok = false;
            }
        }
    }
    if !degrees_ok {
        Err(Refusal::Degree)
    } else if !lanes_ok {
        Err(Refusal::Lane)
    } else {
        Ok(())
    }
}

/// Weights from all m helpers' points to the given places.
pub fn to_places(m: usize, places: &[u32]) -> Vec<Vec<u32>> {
    let mut nodes = Vec::with_capacity(m);
    for a in 0..m {
        nodes.push(point(a));
    }
    weights(&nodes, places)
}

/// The places of the first k' lanes.
pub fn level_places(level: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(level);
    for s in 0..level {
        out.push(lane(s));
    }
    out
}

/// Setting B: the T holders that take helper a's mask points from streams, of N holders.
pub fn mask_seeds(holders: usize, threshold: usize, a: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(threshold);
    for t in 0..threshold {
        out.push((a + t) % holders);
    }
    out
}

/// Setting B: a helper's tables for its masks of degree T - 1: weights from the T seeded holders' points to x = 0
/// (first row) and to each holder (rows of empty length for seeded holders).
pub fn mask_tables(holders: usize, seeds: &[usize]) -> (Vec<u32>, Vec<Vec<u32>>) {
    let mut nodes = Vec::with_capacity(seeds.len());
    for t in 0..seeds.len() {
        nodes.push(point(seeds[t]));
    }
    let zero = weights(&nodes, &[0])[0].clone();
    let mut rows = Vec::with_capacity(holders);
    for j in 0..holders {
        if is_seeded(seeds, j) {
            rows.push(Vec::new());
        } else {
            rows.push(weights(&nodes, &[point(j)])[0].clone());
        }
    }
    (zero, rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// x^degree + 3, a polynomial of exactly that degree.
    fn power(x: u32, degree: usize) -> u32 {
        let mut out = 1;
        for _ in 0..degree {
            out = mul(out, x);
        }
        add(out, 3)
    }

    /// All helpers' lists for values 100, 101, ...: shares v + x g(x) and levels v + Z(x) r(x), where g has degree
    /// h - 1 and r has degree h - 1, but for the component at, whose g and r have the given degrees.
    fn lists(m: usize, h: usize, level: usize, at: usize, degrees: (usize, usize)) -> Vec<Vec<u32>> {
        let mut out = Vec::new();
        for a in 0..m {
            let x = point(a);
            let mut z = 1;
            for s in 0..level {
                z = mul(z, sub(x, lane(s)));
            }
            let mut list = alloc::vec![0u32; 2 * BLIND];
            for e in 0..BLIND {
                let (g, r) = if e == at { degrees } else { (h - 1, h - 1) };
                list[e] = add(100 + e as u32, mul(x, power(x, g)));
                list[BLIND + e] = add(100 + e as u32, mul(z, power(x, r)));
            }
            out.push(list);
        }
        out
    }

    // The edges of both degrees: a level of degree exactly k' + h, or a share of degree exactly h + 1, holds the right
    // values at every lane and is refused for its degree alone. One degree less passes.
    #[test]
    fn one_degree_too_many_is_refused() {
        let (m, h) = (7, 2);
        let geo = Geometry::new(m, h, 1).unwrap();
        for level in 1..4 {
            let to_levels = to_places(m, &level_places(level));
            for at in [0, BLIND - 1] {
                let with = |degrees| test(&geo, &lists(m, h, level, at, degrees), level, &to_levels);
                assert_eq!(with((h - 1, h)), Err(Refusal::Degree), "a level, k' = {level}, component {at}");
                assert_eq!(with((h, h - 1)), Err(Refusal::Degree), "a share, k' = {level}, component {at}");
                assert_eq!(with((h - 1, h - 1)), Ok(()), "the twin, k' = {level}, component {at}");
            }
        }
    }
}
