//! The pairs of the key check: a uniform c' among those that pass the filters, and a uniform set in each scored row.
//! They are independent of the key and may show.
use crate::Digest;
use crate::Key;
use crate::frame::AGAIN;
use crate::frame::CHECK;
use crate::frame::h;
use crate::hash;
use crate::params::MOST_M;
use crate::params::MOST_SCORED;
use crate::params::Row;
use crate::pick;
use crate::spectrum::ROOTS;
use crate::spectrum::Sparse;
use crate::spectrum::Tables;

/// The tries of a sample, and the samples under one label, as powers of 2.
const TRIES: u32 = 8;
const PART: u32 = 20;
/// The most samples of one batch.
pub(crate) const BATCH: u64 = 64;

/// A sample that did not run out.
pub(crate) struct Sample {
    pub c: Sparse,
    pub auto: [i32; ROOTS],
    pub sets: [u8; MOST_SCORED * MOST_M],
}

/// The place of the first byte from at on that is at most last, or the length if there is none.
#[inline(always)]
fn scan(b: &[u8], mut at: usize, last: usize) -> usize {
    while at < b.len() && usize::from(b[at]) > last {
        at += 1;
    }
    at
}
/// Terms, or None if the bytes run out.
pub(crate) fn terms(b: &[u8; 136], count: usize) -> Option<[i16; 256]> {
    let (mut c, mut at) = ([0i16; 256], 8);
    for n in 0..count {
        at = scan(b, at, 255 - count + n);
        if at < 136 {
            let x = usize::from(b[at]);
            c[256 - count + n] = c[1 + x];
            c[1 + x] = 1 - 2 * ((b[n / 8] >> (n % 8)) & 1) as i16;
        }
        at += 1;
    }
    if at <= 136 { Some(c) } else { None }
}
/// Writes a uniform set of places, in the order in which they are added, and gives the place after its last byte.
fn read_set(b: &[u8], mut at: usize, set: &mut [u8]) -> usize {
    let (m, mut taken) = (set.len(), [false; 256]);
    for n in 0..m {
        let i = 256 - m + n;
        at = scan(b, at, i);
        if at < b.len() {
            let x = usize::from(b[at]);
            let added = if taken[x] { i } else { x };
            taken[added] = true;
            set[n] = added as u8;
        }
        at += 1;
    }
    at
}
/// The sets of the scored rows from three blocks, or None if the bytes run out.
fn read_sets(row: &Row, blocks: &[[u8; 136]]) -> Option<[u8; MOST_SCORED * MOST_M]> {
    let (mut b, mut sets, mut at, m) = ([0u8; 408], [0; MOST_SCORED * MOST_M], 0, row.m);
    for a in 0..3 {
        b[136 * a..136 * (a + 1)].copy_from_slice(&blocks[a]);
    }
    for r in 0..row.scored() {
        at = read_set(&b, at, &mut sets[m * r..m * (r + 1)]);
    }
    if at <= 408 { Some(sets) } else { None }
}
/// c' of one try with its autocorrelation, if it passes.
fn passing(row: &Row, tables: &Tables, b: &[u8; 136]) -> Option<(Sparse, [i32; ROOTS])> {
    let c = Sparse::of_signs(&terms(b, row.terms())?);
    let auto = c.auto();
    if pick::flat(row, &auto) && pick::low(row, &c.spectrum(tables)) { Some((c, auto)) } else { None }
}
/// Try number r of the sample at place s under its label.
fn attempt(
    row: &Row,
    tables: &Tables,
    key: &Key,
    label: &Digest,
    s: u32,
    r: u32,
) -> Option<(Sparse, [i32; ROOTS])> {
    let mut block = [[0u8; 136]; 1];
    hash::f(key, AGAIN, (s << TRIES) + r, label, &mut block[..]);
    ct::open_slice(&block);
    passing(row, tables, &block[0])
}
/// The sample at place s under its label, from the three blocks of its sets, or None if it runs out.
fn sample(
    row: &Row,
    tables: &Tables,
    key: &Key,
    label: &Digest,
    s: u32,
    blocks: &[[u8; 136]],
) -> Option<Sample> {
    let (mut found, mut r) = (None, 0);
    while found.is_none() && r < 1 << TRIES {
        found = attempt(row, tables, key, label, s, r);
        r += 1;
    }
    let (c, auto) = found?;
    Some(Sample { c, auto, sets: read_sets(row, blocks)? })
}
/// The number of samples of the batch that starts at first, below the end to. A batch lies under one label.
pub(crate) fn batch_len(first: u64, to: u64) -> u64 {
    let room = BATCH - first % BATCH;
    if to - first < room { to - first } else { room }
}
/// The samples of a batch that do not run out, and the number of those that do.
pub(crate) fn batch(
    row: &Row,
    tables: &Tables,
    key: &Key,
    label: &Digest,
    first: u64,
    count: usize,
) -> (Vec<Sample>, u64) {
    let part: Digest = h(b"part").part(label).part(&(first >> PART).to_le_bytes()).public();
    let (s, mut blocks) = ((first % (1 << PART)) as u32, vec![[0u8; 136]; 3 * count]);
    hash::f(key, CHECK, 3 * s, &part, &mut blocks);
    ct::open_slice(&blocks);
    let (mut out, mut short) = (Vec::with_capacity(count), 0);
    for a in 0..count {
        match sample(row, tables, key, &part, s + a as u32, &blocks[3 * a..3 * a + 3]) {
            Some(x) => out.push(x),
            None => short += 1,
        }
    }
    (out, short)
}

#[cfg(feature = "trial-rows")]
pub mod units;
