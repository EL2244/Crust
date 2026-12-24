//! The points and terms of dots. Both sides are laid out so that a sum is one pass over words.
use crate::fp;
use crate::fp::ROOM;
use crate::program::Dot;
use crate::program::View;
use crate::small::Small;
use crate::store::Store;
use crate::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// len bits, from 1 to 64, of a plane from bit from on.
#[inline(always)]
pub fn take(plane: &[u64], from: usize, len: usize) -> u64 {
    let (at, shift) = (from / 64, from % 64);
    let mut x = plane[at] >> shift;
    if shift + len > 64 {
        x |= plane[at + 1] << (64 - shift);
    }
    x & (u64::MAX >> (64 - len))
}

/// Entries of up to this many lanes share words.
const SHORT: usize = 64;

/// A side as units of m planes of len words each. A unit is a row with its terms side by side, or one long entry.
struct Laid {
    words: Zeroizing<Vec<u64>>,
    /// For long entries, the first word of the unit of row i and term b, at i inner + b.
    at: Vec<Option<usize>>,
}

/// Adds one plane to another.
#[inline(always)]
fn add_plane(into: &mut [u64], from: &[u64]) {
    for w in 0..from.len() {
        into[w] ^= from[w];
    }
}

/// Adds the planes b of a unit with bit b of h set.
#[inline(always)]
fn add_planes(unit: &[u64], m: usize, h: u32, into: &mut [u64]) {
    let len = into.len();
    for b in 0..m {
        if (h >> b) & 1 == 1 {
            add_plane(into, &unit[b * len..(b + 1) * len]);
        }
    }
}

fn turn_into(words: &[u64], m: usize, len: usize, h: u32, out: &mut [u64]) {
    for i in 0..words.len() / len {
        let a = i % m;
        add_planes(&words[(i - a) * len..], m, h >> a, &mut out[i * len..(i + 1) * len]);
    }
}

/// In each unit, plane a becomes the sum of the planes b with bit a + b of h set.
fn turned(words: &[u64], m: usize, len: usize, h: u32) -> Zeroizing<Vec<u64>> {
    let mut out = Zeroizing::new(vec![0u64; words.len()]);
    turn_into(words, m, len, h, &mut out);
    out
}

/// Words of a plane of a unit. Short entries stand at a stride that divides 64.
fn width(d: &Dot) -> usize {
    if d.outer > SHORT {
        4 * d.outer.div_ceil(256)
    } else {
        (d.inner * d.outer.next_power_of_two()).div_ceil(64)
    }
}

/// One plane of row i, with its terms at a stride.
#[inline(always)]
fn lay_plane(plane: &[u64], view: &View, i: usize, entries: usize, stride: usize, d: &Dot, into: &mut [u64]) {
    for b in 0..d.inner {
        if let Some(e) = view.entry(i, b, entries) {
            into[b * stride / 64] |= take(plane, e * d.outer, d.outer) << (b * stride % 64);
        }
    }
}

/// All planes of count rows of short entries.
fn lay_rows(planes: &[u64], m: usize, view: &View, count: usize, d: &Dot, words: &mut [u64]) {
    let (w, len) = (planes.len() / m, width(d));
    let (entries, stride) = (64 * w / d.outer, d.outer.next_power_of_two());
    for i in 0..count * m {
        let (from, into) = (i % m * w, &mut words[i * len..(i + 1) * len]);
        lay_plane(&planes[from..from + w], view, i / m, entries, stride, d, into);
    }
}

/// The first word of the unit of an entry, which takes the next unit at its first use.
#[inline(always)]
fn unit_of(
    entry: Option<usize>,
    size: usize,
    unit: &mut [Option<usize>],
    used: &mut Vec<usize>,
) -> Option<usize> {
    let e = entry?;
    let old = unit[e];
    if old.is_some() {
        return old;
    }
    let new = Some(used.len() * size);
    unit[e] = new;
    used.push(e);
    new
}

/// The first word of the unit of each row and term, and the entry of each unit.
fn units(
    view: &View,
    count: usize,
    entries: usize,
    size: usize,
    d: &Dot,
) -> (Vec<Option<usize>>, Vec<usize>) {
    let (mut at, mut unit, mut used) = (Vec::new(), vec![None; entries], Vec::new());
    for i in 0..count * d.inner {
        at.push(unit_of(view.entry(i / d.inner, i % d.inner, entries), size, &mut unit, &mut used));
    }
    (at, used)
}

/// All planes of these long entries.
fn lay_units(planes: &[u64], m: usize, used: &[usize], d: &Dot, words: &mut [u64]) {
    let (w, len) = (planes.len() / m, width(d));
    for i in 0..used.len() * m {
        let (from, into) = (i % m * w, &mut words[i * len..(i + 1) * len]);
        wire::copy_bits(into, 0, &planes[from..from + w], used[i / m] * d.outer, d.outer);
    }
}

/// Lanes past the last one of a wire hold zeros, so they may count as entries.
fn lay(planes: &[u64], m: usize, view: &View, count: usize, d: &Dot) -> Laid {
    let len = width(d);
    if d.outer <= SHORT {
        let mut words = Zeroizing::new(vec![0u64; count * m * len]);
        lay_rows(planes, m, view, count, d, &mut words);
        return Laid { words, at: Vec::new() };
    }
    let (at, used) = units(view, count, 64 * (planes.len() / m) / d.outer, m * len, d);
    let mut words = Zeroizing::new(vec![0u64; used.len() * m * len]);
    lay_units(planes, m, &used, d, &mut words);
    Laid { words, at }
}

/// The sum of a[i] and b[i] over all words.
#[inline(always)]
fn meet(a: &[u64], b: &[u64]) -> u64 {
    let mut sum = 0;
    for i in 0..a.len() {
        sum ^= a[i] & b[i];
    }
    sum
}

/// The sum of the parts of a word at a stride, in its lowest part.
#[inline(always)]
fn halves(mut x: u64, stride: usize) -> u64 {
    let mut half = 32;
    while half >= stride {
        x ^= x >> half;
        half /= 2;
    }
    x
}

/// The lanes of row r.
#[inline(always)]
fn short_row(a: &[u64], right: &[u64], r: usize, stride: usize, d: &Dot, out: &mut [u64]) {
    let len = a.len();
    for c in 0..d.cols {
        let x = halves(meet(a, &right[c * len..(c + 1) * len]), stride);
        wire::copy_bits(out, (r * d.cols + c) * d.outer, &[x], 0, d.outer);
    }
}

fn short(left: &[u64], right: &[u64], d: &Dot, out: &mut [u64]) {
    let (len, stride) = (left.len() / d.rows, d.outer.next_power_of_two());
    for r in 0..d.rows {
        short_row(&left[r * len..(r + 1) * len], right, r, stride, d, out);
    }
}

/// Sums N words from word at on over all pairs of planes.
#[inline(always)]
fn run<const N: usize>(a: &[u64], b: &[u64], pairs: &[(usize, usize)], at: usize, out: &mut [u64]) {
    let mut sum = [0u64; N];
    for t in 0..pairs.len() {
        let (x, y) = (&a[pairs[t].0 + at..][..N], &b[pairs[t].1 + at..][..N]);
        for i in 0..N {
            sum[i] ^= x[i] & y[i];
        }
    }
    out[at..at + N].copy_from_slice(&sum);
}

/// The same for all words of a row.
#[inline(always)]
fn runs(a: &[u64], b: &[u64], pairs: &[(usize, usize)], row: &mut [u64]) {
    let (len, mut done) = (row.len(), 0);
    while done < len {
        if len - done >= 16 {
            run::<16>(a, b, pairs, done, row);
            done += 16;
        } else {
            run::<4>(a, b, pairs, done, row);
            done += 4;
        }
    }
}

/// Appends the pairs of planes of two units.
#[inline(always)]
fn add_units(x: usize, y: usize, m: usize, len: usize, pairs: &mut Vec<(usize, usize)>) {
    for c in 0..m {
        pairs.push((x + c * len, y + c * len));
    }
}

/// The same, if both are there.
#[inline(always)]
fn add_term(x: Option<usize>, y: Option<usize>, m: usize, len: usize, pairs: &mut Vec<(usize, usize)>) {
    if let (Some(x), Some(y)) = (x, y) {
        add_units(x, y, m, len, pairs);
    }
}

/// The pairs of planes of all terms of a row and a column.
#[inline(always)]
fn pair(
    left: &[Option<usize>],
    right: &[Option<usize>],
    m: usize,
    len: usize,
    pairs: &mut Vec<(usize, usize)>,
) {
    pairs.clear();
    for b in 0..left.len() {
        add_term(left[b], right[b], m, len, pairs);
    }
}

fn long(a: &[u64], b: &[u64], left: &Laid, right: &Laid, m: usize, d: &Dot, out: &mut [u64]) {
    let (len, mut pairs) = (width(d), Vec::with_capacity(m * d.inner));
    let mut row = vec![0u64; len];
    for i in 0..d.rows * d.cols {
        let (r, c) = (i / d.cols * d.inner, i % d.cols * d.inner);
        pair(&left.at[r..r + d.inner], &right.at[c..c + d.inner], m, len, &mut pairs);
        runs(a, b, &pairs, &mut row);
        wire::copy_bits(out, i * d.outer, &row, 0, d.outer);
    }
    row.zeroize();
}

/// The sums of products of the words a of the left side and the words b of the right side.
fn meet_all(a: &[u64], b: &[u64], left: &Laid, right: &Laid, m: usize, d: &Dot, out: &mut [u64]) {
    if d.outer > SHORT {
        long(a, b, left, right, m, d, out);
    } else {
        short(a, b, d, out);
    }
}

/// The plane of one map. The smaller side takes the map.
fn image(left: &Laid, right: &Laid, m: usize, h: u32, d: &Dot, out: &mut [u64]) {
    if left.words.len() < right.words.len() {
        let other = turned(&left.words, m, width(d), h);
        meet_all(&other, &right.words, left, right, m, d, out);
    } else {
        let other = turned(&right.words, m, width(d), h);
        meet_all(&left.words, &other, left, right, m, d, out);
    }
}

/// Writes one plane for each map h into zeros: the image of the points of the dot, where bit k of h is that of z^k.
pub fn bits(store: &Store, d: &Dot, m: usize, maps: &[u32], out: &mut [u64]) {
    let left = lay(store.point(d.left.wire).words(), m, &d.left, d.rows, d);
    let right = lay(store.point(d.right.wire).words(), m, &d.right, d.cols, d);
    let w = out.len() / maps.len();
    for k in 0..maps.len() {
        image(&left, &right, m, maps[k], d, &mut out[k * w..(k + 1) * w]);
    }
}

/// Sets bit k of map c to bit c of a power.
fn mark(maps: &mut [u32; 8], m: usize, k: usize, power: u8) {
    for c in 0..m {
        maps[c] |= ((power >> c) as u32 & 1) << k;
    }
}

/// Writes the m planes of the points of a dot into zeros.
pub fn points(store: &Store, d: &Dot, e: Small, out: &mut [u64]) {
    let (mut maps, mut power) = ([0u32; 8], 1u8);
    for k in 0..2 * e.m - 1 {
        mark(&mut maps, e.m, k, power);
        power = e.double(power);
    }
    bits(store, d, e.m, &maps[..e.m], out);
}

/// Row i of a side modulo p.
#[inline(always)]
fn side_row(values: &[u32], view: &View, i: usize, d: &Dot, into: &mut [u32]) {
    for b in 0..d.inner {
        if let Some(e) = view.entry(i, b, values.len() / d.outer) {
            into[b * d.outer..(b + 1) * d.outer].copy_from_slice(&values[e * d.outer..(e + 1) * d.outer]);
        }
    }
}

fn side_rows(values: &[u32], view: &View, count: usize, d: &Dot, out: &mut [u32]) {
    let len = d.inner * d.outer;
    for i in 0..count {
        side_row(values, view, i, d, &mut out[i * len..(i + 1) * len]);
    }
}

/// Each of count rows of a side modulo p, with its terms in turn.
pub fn side(values: &[u32], view: &View, count: usize, d: &Dot) -> Zeroizing<Vec<u32>> {
    let mut out = Zeroizing::new(vec![0u32; count * d.inner * d.outer]);
    side_rows(values, view, count, d, &mut out);
    out
}

/// s plus the inner product, with no reduction.
#[inline(always)]
fn add_inner(mut s: u32, a: &[u32], b: &[u32]) -> u32 {
    for t in 0..a.len() {
        s = s.wrapping_add(a[t].wrapping_mul(b[t]));
    }
    s
}

/// Adds the products lane by lane, with no reduction.
#[inline(always)]
fn add_lanes(sum: &mut [u32], u: &[u32], v: &[u32]) {
    for o in 0..sum.len() {
        sum[o] = sum[o].wrapping_add(u[o].wrapping_mul(v[o]));
    }
}

#[inline(always)]
fn add_entries(sum: &mut [u32], a: &[u32], b: &[u32], from: usize, end: usize) {
    let outer = sum.len();
    for t in from..end {
        add_lanes(sum, &a[t * outer..(t + 1) * outer], &b[t * outer..(t + 1) * outer]);
    }
}

/// Adds the terms from number from up to end.
#[inline(always)]
fn add_terms(sum: &mut [u32], a: &[u32], b: &[u32], from: usize, end: usize) {
    if sum.len() == 1 {
        sum[0] = add_inner(sum[0], &a[from..end], &b[from..end]);
    } else {
        add_entries(sum, a, b, from, end);
    }
}

#[inline(always)]
fn reduce(sum: &mut [u32]) {
    for o in 0..sum.len() {
        sum[o] = fp::reduce(sum[o]);
    }
}

/// The sums over all terms of a row and a column.
#[inline(always)]
fn sums(sum: &mut [u32], a: &[u32], b: &[u32], inner: usize) {
    for part in 0..inner.div_ceil(ROOM) {
        let end = if inner < ROOM * (part + 1) { inner } else { ROOM * (part + 1) };
        add_terms(sum, a, b, ROOM * part, end);
        reduce(sum);
    }
}

fn all_sums(x: &[u32], y: &[u32], d: &Dot, out: &mut [u32]) {
    let len = d.inner * d.outer;
    for i in 0..d.rows * d.cols {
        let (r, c) = (i / d.cols * len, i % d.cols * len);
        sums(&mut out[i * d.outer..(i + 1) * d.outer], &x[r..r + len], &y[c..c + len], d.inner);
    }
}

/// The points of a dot modulo p, from those of its two wires.
fn residues(left: &[u32], right: &[u32], d: &Dot) -> Vec<u32> {
    let (x, y) = (side(left, &d.left, d.rows, d), side(right, &d.right, d.cols, d));
    let mut out = vec![0u32; d.rows * d.cols * d.outer];
    all_sums(&x, &y, d, &mut out);
    out
}

/// The same, from the store.
fn stored(store: &Store, d: &Dot) -> Vec<u32> {
    residues(store.point(d.left.wire).residues(), store.point(d.right.wire).residues(), d)
}

/// The points of a dot modulo p. If there is an inner dot, its points stand for those of the right wire.
pub fn shorts(store: &Store, d: &Dot, inner: Option<&Dot>) -> Vec<u32> {
    match inner {
        None => stored(store, d),
        Some(inner) => {
            residues(store.point(d.left.wire).residues(), &Zeroizing::new(stored(store, inner)), d)
        }
    }
}
