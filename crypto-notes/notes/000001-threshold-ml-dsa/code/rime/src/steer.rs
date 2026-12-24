//! Steering: a public choice of an offset of the summed commitment W, and of the bucket of up to four of its
//! coefficients, so that the signature needs few hints. All inputs are public.
use crate::Digest;
use crate::arith::Turns;
use crate::arith::conj;
use crate::arith::isqrt;
use crate::arith::mul_turns;
use crate::arith::start;
use crate::arith::turns;
use crate::arith::zeros;
use crate::fips::Matrix;
use crate::fips::Poly;
use crate::fips::entry;
use crate::fips::sample_in_ball;
use crate::frame::commitment_hash;
use crate::params::Level;

const Q: u64 = 8_380_417;

/// The tables of one key. Each row is laid out so that a product with a power of X is a slice.
pub(crate) struct Table {
    /// Row l is (-a, a, -a), where a holds the phases of row l of A's first column.
    first: Vec<[u16; 768]>,
    /// The same for A's second column.
    second: Vec<[u16; 768]>,
    /// The coarse phase of each entry of first.
    coarse: Vec<[u8; 768]>,
    /// Row l is (-a, a, -a), where a is row l of t0 in units of q / 2^19.
    low: Vec<[i16; 768]>,
}

/// What steering picks for one attempt.
pub(crate) struct Pick {
    /// The number of the offset, below 4,096.
    pub shift: u32,
    /// The buckets, with values in 0..15.
    pub w1: Vec<Poly>,
    pub ctilde: Vec<u8>,
    pub c: Poly,
}

/// The value x / q in 16 bits, for x in 0..q-1.
fn phase(x: i32) -> u16 {
    ((x as u64 * (1 << 16) + Q / 2) / Q) as u16
}

/// The position of a phase inside its bucket, in 8 bits.
fn co(v: u16) -> u8 {
    (v.wrapping_add(8) >> 4) as u8
}

fn phases(p: &Poly) -> [u16; 256] {
    let mut o = [0u16; 256];
    for i in 0..256 {
        o[i] = phase(p[i]);
    }
    o
}

fn column_row(p: &Poly) -> [u16; 768] {
    let a = phases(p);
    let mut o = [0u16; 768];
    for i in 0..256 {
        o[i] = 0u16.wrapping_sub(a[i]);
        o[256 + i] = a[i];
        o[512 + i] = 0u16.wrapping_sub(a[i]);
    }
    o
}

fn coarse_row(r: &[u16; 768]) -> [u8; 768] {
    let mut o = [0u8; 768];
    for i in 0..768 {
        o[i] = co(r[i]);
    }
    o
}

/// (x 2^19 + q / 2) / q, rounded down. Adding q first keeps the numerator positive and adds 2^19.
fn fine(x: i32) -> i16 {
    ((((x as i64 + Q as i64) as u64 * (1 << 19) + Q / 2) / Q) as i64 - (1 << 19)) as i16
}

fn low_row(p: &Poly) -> [i16; 768] {
    let mut o = [0i16; 768];
    for i in 0..256 {
        let v = fine(p[i]);
        o[i] = -v;
        o[256 + i] = v;
        o[512 + i] = -v;
    }
    o
}

/// The tables for A and t0, the signed low part of the key t.
pub(crate) fn table(a: &Matrix, t0: &[Poly]) -> Table {
    let mut t = Table { first: Vec::new(), second: Vec::new(), coarse: Vec::new(), low: Vec::new() };
    for l in 0..a.k {
        t.first.push(column_row(&entry(a, l, 0)));
        t.second.push(column_row(&entry(a, l, 1)));
        t.coarse.push(coarse_row(&t.first[l]));
        t.low.push(low_row(&t0[l]));
    }
    t
}

/// max(reach - |g|, 0), for the byte g read in -128..127.
fn closeness(g: u8, reach: u8) -> u8 {
    let back = 0u8.wrapping_sub(g);
    let size = if g < back { g } else { back };
    reach.saturating_sub(size)
}

/// The sum wraps only so that the loop has no test of overflow; it stays below 2^24.
fn squares(t: &[u8; 256]) -> u32 {
    let mut s = 0i32;
    for i in 0..256 {
        let x = t[i] as i16 as i32;
        s = s.wrapping_add(x.wrapping_mul(x));
    }
    s as u32
}

fn row_score(base: &[u8; 256], column: &[u8; 768], at: usize, reach: u8) -> u32 {
    let turned = &column[at..at + 256];
    let mut t = [0u8; 256];
    for i in 0..256 {
        t[i] = closeness(base[i].wrapping_add(turned[i]), reach);
    }
    squares(&t)
}

/// The score of one offset, or a part of it that has reached best.
fn shift_score(base: &[[u8; 256]], column: &[[u8; 768]], at: usize, reach: u8, best: u32) -> u32 {
    let mut s = 0u32;
    let mut l = 0;
    while l < base.len() && s < best {
        s += row_score(&base[l], &column[l], at, reach);
        l += 1;
    }
    s
}

fn base_row(w: &[u16; 256], column: &[u16; 768], at: usize) -> [u8; 256] {
    let mut o = [0u8; 256];
    for i in 0..256 {
        o[i] = co(w[i].wrapping_add(column[at + i])) ^ 128;
    }
    o
}

/// co(a) xor 128, for a = the phases of W plus the second column times X^e: the rows for e = 0, then for e = 1, up to 7.
fn bases(t: &Table, w: &[[u16; 256]]) -> Vec<[u8; 256]> {
    let mut o = vec![[0u8; 256]; 8 * w.len()];
    for p in 0..8 * w.len() {
        o[p] = base_row(&w[p % w.len()], &t.second[p % w.len()], start(p / w.len()));
    }
    o
}

fn lift_row(base: &[u8; 256], cut: u8) -> [u8; 256] {
    let mut o = [0u8; 256];
    for i in 0..256 {
        o[i] = base[i].wrapping_add(cut);
    }
    o
}

fn lift(base: &[[u8; 256]], cut: u8) -> Vec<[u8; 256]> {
    let mut o = vec![[0u8; 256]; base.len()];
    for l in 0..base.len() {
        o[l] = lift_row(&base[l], cut);
    }
    o
}

/// The lesser of u and max(top - u, 0). With top = 2 cut and u = g + cut, it is max(cut - |g|, 0).
fn tent(u: u8, top: u8) -> u8 {
    let down = top.saturating_sub(u);
    if u < down { u } else { down }
}

/// Adds tent(a + turned) and tent(b + turned) to 32 sums each. A sum stops at 255.
fn add_tents(a: &[u8], b: &[u8], turned: &[u8], top: u8, sa: &mut [u8; 32], sb: &mut [u8; 32]) {
    for i in 0..32 {
        sa[i] = sa[i].saturating_add(tent(a[i].wrapping_add(turned[i]), top));
        sb[i] = sb[i].saturating_add(tent(b[i].wrapping_add(turned[i]), top));
    }
}

fn add_row(a: &[u8; 256], b: &[u8; 256], turned: &[u8], top: u8, sa: &mut [u8; 32], sb: &mut [u8; 32]) {
    for m in 0..8 {
        let (from, to) = (32 * m, 32 * m + 32);
        add_tents(&a[from..to], &b[from..to], &turned[from..to], top, sa, sb);
    }
}

fn total<const N: usize>(sums: &[u8; N]) -> u32 {
    let mut s = 0u32;
    for i in 0..N {
        s = s.wrapping_add(sums[i] as u32);
    }
    s
}

/// For the lifted bases a and b and one turn of the column: at most the sums of the tents over all rows.
fn tents(a: &[[u8; 256]], b: &[[u8; 256]], column: &[[u8; 768]], at: usize, top: u8) -> (u32, u32) {
    let (mut sa, mut sb) = ([0u8; 32], [0u8; 32]);
    for l in 0..a.len() {
        add_row(&a[l], &b[l], &column[l][at..at + 256], top, &mut sa, &mut sb);
    }
    (total(&sa), total(&sb))
}

/// A lower bound on the score of each offset. Since x^2 >= 4 h (x - h) for all x and h, a score is at least 4 h times
/// the sum of max(reach - h - |g|, 0), which takes no product. Two bases share each turn of the column.
fn floors(base: &[[u8; 256]], column: &[[u8; 768]], reach: u8) -> Vec<u32> {
    let (h, k) = (reach / 3, column.len());
    let lifted = lift(base, reach - h);
    let mut o = vec![0u32; 4096];
    for p in 0..2048 {
        let (e, turn) = (2 * (p / 512), p % 512);
        let (a, b) = (&lifted[k * e..k * (e + 1)], &lifted[k * (e + 1)..k * (e + 2)]);
        let (x, y) = tents(a, b, column, start(turn), 2 * (reach - h));
        let (x, y) = (4 * h as u32 * x, 4 * h as u32 * y);
        o[512 * e + turn] = x;
        o[512 * (e + 1) + turn] = y;
    }
    o
}

/// The place of a least value.
fn lowest(x: &[u32]) -> usize {
    let mut at = 0;
    for p in 0..x.len() {
        if x[p] < x[at] {
            at = p;
        }
    }
    at
}

/// Adds x and max(x - 2 h, 0) to each of 64 sums, for x = max(cut - |base + turned|, 0). A sum stops at 255.
fn add_steps(base: &[u8], turned: &[u8], cut: u8, h: u8, sums: &mut [u8; 64]) {
    for i in 0..64 {
        let x = tent(base[i].wrapping_add(turned[i]).wrapping_add(cut), 2 * cut);
        sums[i] = sums[i].saturating_add(x).saturating_add(x.saturating_sub(2 * h));
    }
}

fn steps_row(base: &[u8; 256], turned: &[u8], cut: u8, h: u8, sums: &mut [u8; 64]) {
    for m in 0..4 {
        add_steps(&base[64 * m..64 * m + 64], &turned[64 * m..64 * m + 64], cut, h, sums);
    }
}

/// A closer lower bound on the score of one offset, by x^2 >= 4 h (x - h) + 4 h max(x - 3 h, 0).
fn closer_floor(base: &[[u8; 256]], column: &[[u8; 768]], at: usize, reach: u8) -> u32 {
    let h = reach / 5;
    let mut sums = [0u8; 64];
    for l in 0..base.len() {
        steps_row(&base[l], &column[l][at..at + 256], reach - h, h, &mut sums);
    }
    4 * h as u32 * total(&sums)
}

/// The score of offset kappa, or a lower bound on it that has reached best.
fn score(base: &[[u8; 256]], column: &[[u8; 768]], kappa: usize, reach: u8, best: u32) -> u32 {
    let (k, e, at) = (column.len(), kappa / 512, start(kappa % 512));
    let rows = &base[k * e..k * (e + 1)];
    let floor = closer_floor(rows, column, at, reach);
    if floor >= best { floor } else { shift_score(rows, column, at, reach, best) }
}

/// The first offset of least score. hidden is the deviation of the error that shows only with the responses. The
/// offset of least bound sets a first target, and only an offset whose bound lies below the target needs its score.
fn best_offset(level: &Level, t: &Table, hidden: u64, w: &[[u16; 256]]) -> u32 {
    let total = isqrt(hidden * hidden + level.tau as u64 * (1 << 26) / 12);
    let reach = ((total * 24 / 10 * 4096 + Q / 2) / Q) as u8;
    let base = bases(t, w);
    let floor = floors(&base, &t.coarse, reach);
    let mut best = score(&base, &t.coarse, lowest(&floor), reach, u32::MAX) + 1;
    let mut kappa = 0u32;
    for p in 0..4096 {
        if floor[p] < best {
            let s = score(&base, &t.coarse, p, reach, best);
            if s < best {
                best = s;
                kappa = p as u32;
            }
        }
    }
    kappa
}

/// The buckets of one row, and the places inside them, under the offset whose slices start at a0 and a1.
fn cell_row(
    w: &[u16; 256],
    first: &[u16; 768],
    a0: usize,
    second: &[u16; 768],
    a1: usize,
) -> (Poly, [i16; 256]) {
    let mut w1 = [0i32; 256];
    let mut off = [0i16; 256];
    for i in 0..256 {
        let v = w[i].wrapping_add(second[a1 + i]).wrapping_add(first[a0 + i]).wrapping_add(2048);
        w1[i] = (v / 4096) as i32;
        off[i] = 8 * ((v % 4096) as i16 - 2048);
    }
    (w1, off)
}

fn cells(t: &Table, w: &[[u16; 256]], kappa: usize) -> (Vec<Poly>, Vec<[i16; 256]>) {
    let mut w1 = zeros(w.len());
    let mut off = vec![[0i16; 256]; w.len()];
    for l in 0..w.len() {
        let (a, b) = cell_row(&w[l], &t.first[l], start(kappa % 512), &t.second[l], start(kappa / 512));
        w1[l] = a;
        off[l] = b;
    }
    (w1, off)
}

fn size(x: i32) -> i32 {
    if x < 0 { -x } else { x }
}

/// The place p of the least pair (16384 - |off_p|, p), among those other than a, b and c.
fn least_but(off: &[[i16; 256]], a: usize, b: usize, c: usize) -> usize {
    let mut most = -1i32;
    let mut at = 0;
    for p in 0..256 * off.len() {
        let s = size(off[p / 256][p % 256] as i32);
        if s > most && p != a && p != b && p != c {
            most = s;
            at = p;
        }
    }
    at
}

/// The four places nearest an edge. Only masks from 8 on move the fourth.
fn nearest(off: &[[i16; 256]]) -> [usize; 4] {
    let none = 256 * off.len();
    let a = least_but(off, none, none, none);
    let b = least_but(off, a, a, a);
    let c = least_but(off, a, b, b);
    [a, b, c, least_but(off, a, b, c)]
}

/// The buckets and places after the moves that the mask names. Each move reads the values before any move.
fn flipped(w1: &[Poly], off: &[[i16; 256]], near: &[usize; 4], mask: usize) -> (Vec<Poly>, Vec<[i16; 256]>) {
    let mut w = w1.to_vec();
    let mut o = off.to_vec();
    for e in 0..4 {
        if (mask >> e) % 2 == 1 {
            let (l, i) = (near[e] / 256, near[e] % 256);
            let s = if off[l][i] >= 0 { 1 } else { -1 };
            let (bucket, place) = ((w1[l][i] + s + 16) % 16, (off[l][i] as i32 - 32768 * s) as i16);
            w[l][i] = bucket;
            o[l][i] = place;
        }
    }
    (w, o)
}

fn add_low(turned: &[i16], o: &mut [i16; 64]) {
    for i in 0..64 {
        o[i] = o[i].wrapping_add(turned[i]);
    }
}

/// The 64 values of off + c low from place at on, in 16-bit words.
fn predicted(low: &[i16; 768], c: &Turns, off: &[i16; 256], at: usize) -> [i16; 64] {
    let mut o = [0i16; 64];
    o.copy_from_slice(&off[at..at + 64]);
    for m in 0..c.count {
        let from = c.starts[m] as usize + at;
        add_low(&low[from..from + 64], &mut o);
    }
    o
}

/// The sum over x of g^2 inside the bucket and of 2 (reach / 4)^2 - g^2 outside it, where g is a quarter of what reach
/// exceeds the distance to the edge by, for reach below 2^14. The sums wrap only so that the loop has no test of
/// overflow.
fn hint_part(x: &[i16; 64], reach: u16) -> i64 {
    let (mut s, mut outside) = (0i32, 0u16);
    for i in 0..64 {
        let m = if x[i] < 0 { 0u16.wrapping_sub(x[i] as u16) } else { x[i] as u16 };
        let over = m.saturating_sub(16384);
        let g = (reach.saturating_sub(over | 16384u16.saturating_sub(m)) >> 2) as i16;
        let signed = if over == 0 { g } else { 0i16.wrapping_sub(g) };
        s = s.wrapping_add((g as i32).wrapping_mul(signed as i32));
        outside = outside.wrapping_add(u16::from(over != 0));
    }
    s as i64 + 2 * (reach / 4) as i64 * (reach / 4) as i64 * outside as i64
}

fn hint_row(low: &[i16; 768], c: &Turns, off: &[i16; 256], reach: u16) -> i64 {
    let mut s = 0i64;
    for m in 0..4 {
        s += hint_part(&predicted(low, c, off, 64 * m), reach);
    }
    s
}

/// The expected trouble with hints, on x = o + c t0 in 16-bit words, or a part of it that has reached best.
fn hint_score(low: &[[i16; 768]], c: &Turns, o: &[[i16; 256]], reach: u16, best: i64) -> i64 {
    let mut s = 0i64;
    let mut l = 0;
    while l < low.len() && s < best {
        s += hint_row(&low[l], c, &o[l], reach);
        l += 1;
    }
    s
}

/// The filter on challenges: the squares of coefficients 1 to 127 of c conj(c) sum to at most the bound. SampleInBall
/// gives tau terms unless its bytes run out, and the test of that weight refuses the rest.
pub(crate) fn admissible(level: &Level, filter: i64, c: &Poly) -> bool {
    let terms = turns(c);
    let a = mul_turns(&terms, &conj(c));
    let mut s = 0i64;
    for m in 1..128 {
        s += a[m] as i64 * a[m] as i64;
    }
    terms.count == level.tau && s <= filter
}

/// The attempt for these buckets.
fn candidate(level: &Level, mu: &Digest, offset: u32, w1: Vec<Poly>) -> Pick {
    let ctilde = commitment_hash(level, mu, &w1);
    let c = sample_in_ball(&ctilde, level.tau);
    Pick { shift: offset, w1, ctilde, c }
}

fn vec_phases(w: &[Poly]) -> Vec<[u16; 256]> {
    let mut o = vec![[0u16; 256]; w.len()];
    for l in 0..w.len() {
        o[l] = phases(&w[l]);
    }
    o
}

/// The pick for the message hash mu and W in 0..q-1: among the first choices subsets of moves, the first of least
/// score whose challenge is admissible, if there is one. hidden is below 2^16.
pub(crate) fn steer(
    level: &Level,
    t: &Table,
    hidden: u64,
    filter: i64,
    choices: usize,
    mu: &Digest,
    w: &[Poly],
) -> Option<Pick> {
    let phased = vec_phases(w);
    let kappa = best_offset(level, t, hidden, &phased);
    let (w1, off) = cells(t, &phased, kappa as usize);
    let near = nearest(&off);
    let reach = (hidden * 24 / 10 * (1 << 19) / Q) as u16;
    let mut best = i64::MAX;
    let mut pick = None;
    for mask in 0..choices {
        let (w, o) = flipped(&w1, &off, &near, mask);
        let next = candidate(level, mu, kappa, w);
        let score = hint_score(&t.low, &turns(&next.c), &o, reach, best);
        if score < best && admissible(level, filter, &next.c) {
            best = score;
            pick = Some(next);
        }
    }
    pick
}

/// X^e, with a coefficient of 1 or -1, for e in 0..511.
fn monomial(e: usize) -> Poly {
    let mut p = [0i32; 256];
    p[e % 256] = if e < 256 { 1 } else { -1 };
    p
}

/// The offset (X^(kappa mod 512), X^(kappa / 512), 0, ..).
pub(crate) fn offset(level: &Level, kappa: u32) -> Vec<Poly> {
    let mut y = zeros(level.l);
    y[0] = monomial(kappa as usize % 512);
    y[1] = monomial(kappa as usize / 512);
    y
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rows of bytes from a counter, or all equal to one value, which makes the sums of the bounds stop at 255.
    fn rows<const N: usize>(count: usize, seed: u64, flat: Option<u8>) -> Vec<[u8; N]> {
        let mut x = seed;
        let mut next = move || {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            flat.unwrap_or((x >> 56) as u8)
        };
        (0..count).map(|_| std::array::from_fn(|_| next())).collect()
    }

    #[test]
    fn the_bounds_lie_below_the_scores_and_close_to_them() {
        for (k, reach, flat) in [(6, 33, None), (8, 29, None), (6, 80, None), (6, 2, None), (8, 33, Some(0))]
        {
            let (base, column) = (rows::<256>(8 * k, 1, flat), rows::<768>(k, 2, flat));
            let floor = floors(&base, &column, reach);
            let (mut first, mut closer, mut exact) = (0u64, 0u64, 0u64);
            for p in 0..4096 {
                let (part, at) = (&base[k * (p / 512)..k * (p / 512 + 1)], start(p % 512));
                let s = shift_score(part, &column, at, reach, u32::MAX);
                let c = closer_floor(part, &column, at, reach);
                assert!(floor[p] <= s && c <= s);
                (first, closer, exact) = (first + floor[p] as u64, closer + c as u64, exact + s as u64);
            }
            if reach >= 29 && reach <= 33 && flat.is_none() {
                assert!(100 * first > 85 * exact && 100 * closer > 93 * exact);
            }
        }
    }
}
