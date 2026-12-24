//! How helpers make uniform sharings with no dealer that must be trusted. Each helper deals random sharings of
//! degree d and *covers* (sharings of degree m - 1 whose lanes are zero). Most points of a dealing come from a
//! stream that the dealer shares with the receiver, so only the rest is sent, under a pad from a second stream.
//! A Vandermonde matrix then turns m dealings into m - h sharings that are uniform whatever the h corrupt dealers
//! did, and the batch check later tests that the random sharings have degree d.
use crate::field::{add, sub};
use crate::hash::Stream;
use crate::hash::{self, Digest};
use crate::pack::{Geometry, dot};
use crate::shows::wipe_whole;
use alloc::vec::Vec;

/// The streams of a pair in one batch.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Use {
    /// Points of random sharings.
    Random,
    /// Points of covers.
    Cover,
    /// Pads on sent points.
    Pad,
}

/// The stream from dealer to receiver for one use, in one phase of one batch.
pub fn pair_stream(
    key: &[u8; 32],
    rid: &Digest,
    phase: u8,
    what: Use,
    dealer: usize,
    receiver: usize,
) -> Stream {
    let tag = match what {
        Use::Random => 0u8,
        Use::Cover => 1,
        Use::Pad => 2,
    };
    let (a, b) = ((dealer as u32).to_le_bytes(), (receiver as u32).to_le_bytes());
    hash::stream(b"gyre-helped/deal", &[key, rid, &[phase, tag], &a, &b])
}

/// The dealings that each helper makes so that n sharings can be extracted.
pub fn dealings(geo: &Geometry, n: usize) -> usize {
    n.div_ceil(geo.m - geo.h)
}

/// Whether receiver j takes its points of dealer i's random sharings from a stream.
fn seeded(geo: &Geometry, i: usize, j: usize) -> bool {
    let mut found = false;
    for t in 0..geo.seeded[i].len() {
        if geo.seeded[i][t] == j {
            found = true;
        }
    }
    found
}

/// The place of j among the helpers whose points of dealer i's covers are solved, or k if none.
fn solved_at(geo: &Geometry, i: usize, j: usize) -> usize {
    let mut at = geo.k;
    for t in 0..geo.k {
        if geo.solved[i][t] == j {
            at = t;
        }
    }
    at
}

/// What a dealer keeps of its own dealings: its own points.
#[derive(Default)]
pub struct Own {
    /// Its points of its random sharings.
    pub randoms: Vec<u32>,
    /// Its points of its covers.
    pub covers: Vec<u32>,
}

impl Drop for Own {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.randoms);
        zeroize::Zeroize::zeroize(&mut self.covers);
    }
}

/// The next value of a stream that exists.
fn draw(stream: &mut Option<Stream>) -> u32 {
    match stream {
        Some(s) => hash::uniform(s),
        None => 0,
    }
}

/// Dealer i's values for each receiver, already under pads, for the given numbers of random dealings and of
/// cover dealings. keys holds the pair key with each helper (the entry for i itself is unused).
pub fn deal(
    geo: &Geometry,
    i: usize,
    keys: &[[u8; 32]],
    rid: &Digest,
    phase: u8,
    randoms: usize,
    covers: usize,
) -> (Vec<Vec<u32>>, Own) {
    let m = geo.m;
    let mut point_streams: Vec<Option<Stream>> = Vec::with_capacity(m);
    let mut cover_streams: Vec<Option<Stream>> = Vec::with_capacity(m);
    let mut pads: Vec<Option<Stream>> = Vec::with_capacity(m);
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(m);
    for j in 0..m {
        out.push(Vec::with_capacity(sent(geo, i, j, randoms, covers)));
        if j == i {
            point_streams.push(None);
            cover_streams.push(None);
            pads.push(None);
        } else {
            point_streams.push(Some(pair_stream(&keys[j], rid, phase, Use::Random, i, j)));
            cover_streams.push(Some(pair_stream(&keys[j], rid, phase, Use::Cover, i, j)));
            pads.push(Some(pair_stream(&keys[j], rid, phase, Use::Pad, i, j)));
        }
    }
    let mut own = Own { randoms: Vec::with_capacity(randoms), covers: Vec::with_capacity(covers) };
    let mut seeds = alloc::vec![0u32; geo.d + 1];
    for _ in 0..randoms {
        for t in 0..geo.d + 1 {
            seeds[t] = draw(&mut point_streams[geo.seeded[i][t]]);
        }
        for j in 0..m {
            if !seeded(geo, i, j) {
                let p = dot(&geo.fill[i][j], &seeds);
                if j == i {
                    own.randoms.push(p);
                } else {
                    out[j].push(add(p, draw(&mut pads[j])));
                }
            }
        }
    }
    let mut points = alloc::vec![0u32; m];
    for _ in 0..covers {
        for j in 0..m {
            points[j] = if solved_at(geo, i, j) < geo.k { 0 } else { draw(&mut cover_streams[j]) };
        }
        for t in 0..geo.k {
            let p = dot(&geo.cover[i][t], &points);
            let j = geo.solved[i][t];
            if j == i {
                own.covers.push(p);
            } else {
                out[j].push(add(p, draw(&mut pads[j])));
            }
        }
    }
    zeroize::Zeroize::zeroize(&mut seeds);
    zeroize::Zeroize::zeroize(&mut points);
    wipe_whole(&mut point_streams);
    wipe_whole(&mut cover_streams);
    wipe_whole(&mut pads);
    (out, own)
}

/// The number of values that dealer i sends to receiver j.
pub fn sent(geo: &Geometry, i: usize, j: usize, randoms: usize, covers: usize) -> usize {
    if i == j {
        return 0;
    }
    let r = if seeded(geo, i, j) { 0 } else { randoms };
    let c = if solved_at(geo, i, j) < geo.k { covers } else { 0 };
    r + c
}

/// Receiver j's points of dealer i's dealings, from the values i sent.
fn points_of(
    geo: &Geometry,
    (i, j): (usize, usize),
    key: &[u8; 32],
    rid: &Digest,
    phase: u8,
    values: &[u32],
    (randoms, covers): (usize, usize),
) -> (Vec<u32>, Vec<u32>) {
    let mut pad = pair_stream(key, rid, phase, Use::Pad, i, j);
    let (mut r, mut c) = (Vec::with_capacity(randoms), Vec::with_capacity(covers));
    let mut at = 0;
    if seeded(geo, i, j) {
        let mut s = pair_stream(key, rid, phase, Use::Random, i, j);
        for _ in 0..randoms {
            r.push(hash::uniform(&mut s));
        }
    } else {
        for _ in 0..randoms {
            r.push(sub(values[at], hash::uniform(&mut pad)));
            at += 1;
        }
    }
    if solved_at(geo, i, j) < geo.k {
        for _ in 0..covers {
            c.push(sub(values[at], hash::uniform(&mut pad)));
            at += 1;
        }
    } else {
        let mut s = pair_stream(key, rid, phase, Use::Cover, i, j);
        for _ in 0..covers {
            c.push(hash::uniform(&mut s));
        }
    }
    (r, c)
}

/// Receiver j's extracted sharings, from the values each dealer sent it (incoming[i], of the length that sent
/// gives; empty for i = j) and its own dealings: n_random uniform sharings of degree d and n_cover covers.
pub fn receive(
    geo: &Geometry,
    j: usize,
    keys: &[[u8; 32]],
    rid: &Digest,
    phase: u8,
    incoming: &[Vec<u32>],
    own: &Own,
    (n_random, n_cover): (usize, usize),
) -> (Vec<u32>, Vec<u32>) {
    let (m, randoms, covers) = (geo.m, dealings(geo, n_random), dealings(geo, n_cover));
    let mut rand_points: Vec<Vec<u32>> = Vec::with_capacity(m);
    let mut cover_points: Vec<Vec<u32>> = Vec::with_capacity(m);
    for i in 0..m {
        if i == j {
            rand_points.push(own.randoms.clone());
            cover_points.push(own.covers.clone());
        } else {
            let (r, c) = points_of(geo, (i, j), &keys[i], rid, phase, &incoming[i], (randoms, covers));
            rand_points.push(r);
            cover_points.push(c);
        }
    }
    let r = extract(geo, &rand_points, randoms, n_random);
    let c = extract(geo, &cover_points, covers, n_cover);
    for i in 0..m {
        zeroize::Zeroize::zeroize(&mut rand_points[i]);
        zeroize::Zeroize::zeroize(&mut cover_points[i]);
    }
    (r, c)
}

/// The first n outputs of the extraction: for dealing u and row o, sum_i extract[o][i] points[i][u].
fn extract(geo: &Geometry, points: &[Vec<u32>], dealings: usize, n: usize) -> Vec<u32> {
    let (m, rows) = (geo.m, geo.m - geo.h);
    let mut out = Vec::with_capacity(n);
    let mut column = alloc::vec![0u32; m];
    for u in 0..dealings {
        for i in 0..m {
            column[i] = points[i][u];
        }
        for o in 0..rows {
            if out.len() < n {
                out.push(dot(&geo.extract[o], &column));
            }
        }
    }
    zeroize::Zeroize::zeroize(&mut column);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    type Extracted = Vec<(Vec<u32>, Vec<u32>)>;

    fn run(m: usize, h: usize, k: usize, n: (usize, usize)) -> (Geometry, Extracted) {
        let geo = Geometry::new(m, h, k).unwrap();
        let key = |a: usize, b: usize| {
            let (lo, hi) = if a < b { (a, b) } else { (b, a) };
            let mut key = [0u8; 32];
            key[0] = lo as u8;
            key[1] = hi as u8;
            key
        };
        let rid = [7u8; 64];
        let (dr, dc) = (dealings(&geo, n.0), dealings(&geo, n.1));
        let mut sentv = Vec::new();
        let mut owns = Vec::new();
        for i in 0..m {
            let keys: Vec<[u8; 32]> = (0..m).map(|j| key(i, j)).collect();
            let (out, own) = deal(&geo, i, &keys, &rid, 0, dr, dc);
            for j in 0..m {
                assert_eq!(out[j].len(), sent(&geo, i, j, dr, dc));
            }
            sentv.push(out);
            owns.push(own);
        }
        let mut got = Vec::new();
        for j in 0..m {
            let keys: Vec<[u8; 32]> = (0..m).map(|i| key(i, j)).collect();
            let incoming: Vec<Vec<u32>> = (0..m).map(|i| sentv[i][j].clone()).collect();
            got.push(receive(&geo, j, &keys, &rid, 0, &incoming, &owns[j], n));
        }
        (geo, got)
    }

    #[test]
    fn extracted_sharings_fit_and_covers_vanish() {
        for (m, h, k) in [(5, 2, 1), (9, 2, 3), (13, 4, 3)] {
            let (geo, got) = run(m, h, k, (23, 17));
            for u in 0..23 {
                let points: Vec<u32> = (0..m).map(|j| got[j].0[u]).collect();
                assert!(geo.fits(&points, geo.d));
                assert!(!geo.fits(&points, geo.d - 1) || geo.d == 0);
            }
            for u in 0..17 {
                let points: Vec<u32> = (0..m).map(|j| got[j].1[u]).collect();
                assert_eq!(geo.lanes(&points), alloc::vec![0; k]);
            }
        }
    }
}
