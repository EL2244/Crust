//! The rows of dots, as Dot::checked reads them. The columns of one row r and lane o lie along the basis under one
//! weight, so all products join into one product of whole values for each term b and lane o, at b outer + o.
use super::bits::transpose;
use crate::fp;
use crate::fp::DEGREE;
use crate::fp::P;
use crate::fp::ROOM;
use crate::k::K;
use crate::k::times_into;
use crate::program::Dot;
use crate::program::Line;
use crate::program::Plan;
use crate::program::View;
use crate::store::Store;
use crate::terms::dot;
use crate::terms::dot::take;
use core::hint::black_box;
use zeroize::Zeroize;

#[cfg(test)]
mod tests;

/// How planes of bits read as a side. Place b outer + o of a row is lane o of its term b.
struct Side {
    m: usize,
    view: View,
    outer: usize,
}

#[inline(always)]
fn least(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// Cuts up to 64 places from place from on into runs inside terms: term, first lane, length and first place.
fn cut(outer: usize, from: usize, len: usize, runs: &mut Vec<[usize; 4]>) {
    let (mut b, mut o, mut done) = (from / outer, from % outer, 0);
    runs.clear();
    while done < len {
        let here = least(outer - o, len - done);
        runs.push([b, o, here, done]);
        (b, o, done) = (b + 1, 0, done + here);
    }
}

/// Writes len lanes from lane from on into the word of each plane, from bit at on.
#[inline(always)]
fn add_run(planes: &[u64], m: usize, from: usize, len: usize, at: usize, out: &mut [u64]) {
    let w = planes.len() / m;
    for c in 0..m {
        out[c] |= take(planes, 64 * (c * w) + from, len) << at;
    }
}

impl Side {
    /// Writes the planes of row i on these runs.
    #[inline(always)]
    fn read(&self, planes: &[u64], i: usize, entries: usize, runs: &[[usize; 4]], out: &mut [u64]) {
        out.fill(0);
        for k in 0..runs.len() {
            let run = runs[k];
            if let Some(e) = self.view.entry(i, run[0], entries) {
                add_run(planes, self.m, e * self.outer + run[1], run[2], run[3], out);
            }
        }
    }

    /// Its entries. Lanes past the last one hold zeros.
    fn entries(&self, planes: &[u64]) -> usize {
        64 * (planes.len() / self.m) / self.outer
    }
}

/// Words whose masks are formed at once.
const RUN: usize = 8;

#[inline(always)]
fn kept(x: &K, mask: u64) -> K {
    K([x.0[0] & mask, x.0[1] & mask, x.0[2] & mask, x.0[3] & mask])
}

/// The sum of the factors whose word has bit a set. The barrier keeps the compiler from turning a mask into a jump.
#[inline(always)]
fn masked(factors: &[K], words: &[u64], a: usize) -> K {
    let mut sum = K::ZERO;
    for i in 0..words.len() / RUN {
        let (these, bits) = (&factors[RUN * i..RUN * (i + 1)], &words[RUN * i..RUN * (i + 1)]);
        let mut masks = [0u64; RUN];
        for k in 0..RUN {
            masks[k] = ((bits[k] >> a) & 1).wrapping_neg();
        }
        masks = black_box(masks);
        for k in 0..RUN {
            sum = sum.plus(&kept(&these[k], masks[k]));
        }
    }
    sum
}

/// Appends, for each of count places, the sum of the points of all rows there times their factors. Those of lane o
/// start at o each, list the planes of a row next to each other, and can be read up to a multiple of RUN.
fn weighed(
    planes: &[u64],
    side: &Side,
    (rows, count): (usize, usize),
    factors: &[K],
    each: usize,
    out: &mut Vec<K>,
) {
    let (m, entries, mut runs) = (side.m, side.entries(planes), Vec::with_capacity(64));
    let mut words = vec![0u64; RUN * (rows * m).div_ceil(RUN)];
    for block in 0..count.div_ceil(64) {
        let here = least(count - 64 * block, 64);
        cut(side.outer, 64 * block, here, &mut runs);
        for i in 0..rows {
            side.read(planes, i, entries, &runs, &mut words[i * m..(i + 1) * m]);
        }
        let mut o = 64 * block % side.outer;
        for a in 0..here {
            out.push(masked(&factors[o * each..], &words, a));
            o = if o + 1 == side.outer { 0 } else { o + 1 };
        }
    }
    words.zeroize();
}

/// The products x^c z^i for up to RUN planes of columns.
fn few(m: usize, cols: usize, z: &[K; 8]) -> [K; RUN] {
    let (mut factors, mut power) = ([K::ZERO; RUN], K::ONE);
    for i in 0..cols * m {
        factors[i] = power.times(&z[i % m]);
        if (i + 1) % m == 0 {
            power = power.times(&K::GENERATOR);
        }
    }
    factors
}

/// Turns len columns of four planes, and writes word q of 64 elements for each of count planes from plane first on.
#[inline(always)]
fn turn(
    v: &mut [K; 64],
    len: usize,
    turned: &mut [K; 64],
    (first, count, q): (usize, usize, usize),
    parts: &mut [K; 8 * 64],
) {
    v[len..].fill(K::ZERO);
    transpose(v, turned);
    for w in 0..count {
        for a in 0..64 {
            parts[64 * (first + w) + a].0[q] = turned[a].0[w];
        }
    }
}

/// Appends, for each of count places, the sum of x^c times the point of column c.
fn packed(planes: &[u64], side: &Side, cols: usize, count: usize, z: &[K; 8], out: &mut Vec<K>) {
    if cols * side.m <= RUN {
        weighed(planes, side, (cols, count), &few(side.m, cols, z), 0, out);
    } else {
        many(planes, side, cols, count, z, out);
    }
}

/// The same by transpositions.
fn many(planes: &[u64], side: &Side, cols: usize, count: usize, z: &[K; 8], out: &mut Vec<K>) {
    let (m, mut low, mut high) = (side.m, [K::ZERO; 64], [K::ZERO; 64]);
    let (mut turned, mut parts) = ([K::ZERO; 64], [K::ZERO; 8 * 64]);
    let (entries, mut runs, mut words) = (side.entries(planes), Vec::with_capacity(64), [0u64; 8]);
    for block in 0..count.div_ceil(64) {
        let here = least(count - 64 * block, 64);
        cut(side.outer, 64 * block, here, &mut runs);
        parts[..64].fill(K::ZERO);
        for q in 0..cols.div_ceil(64) {
            let len = least(cols - 64 * q, 64);
            for i in 0..len {
                side.read(planes, 64 * q + i, entries, &runs, &mut words[..m]);
                low[i] = K([words[0], words[1], words[2], words[3]]);
                high[i] = K([words[4], words[5], words[6], words[7]]);
            }
            turn(&mut low, len, &mut turned, (0, least(m, 4), q), &mut parts);
            if m > 4 {
                turn(&mut high, len, &mut turned, (4, 4, q), &mut parts);
            }
        }
        clmul::mix(&mut parts, &z[..m], 64, here);
        out.extend_from_slice(&parts[..here]);
    }
    low.zeroize();
    high.zeroize();
    turned.zeroize();
    parts.zeroize();
    words.zeroize();
}

/// The weights of the rows times the powers of z, lane by lane.
fn factors(w: &[K], z: &[K; 8], m: usize, rows: usize, outer: usize) -> Vec<K> {
    let (mut left, mut right) = (vec![K::ZERO; rows * m], vec![K::ZERO; rows * m]);
    let mut out = vec![K::ZERO; outer * (rows * m) + RUN];
    for i in 0..rows * m {
        right[i] = z[i % m];
    }
    for o in 0..outer {
        for i in 0..rows * m {
            left[i] = w[i / m * outer + o];
        }
        times_into(&mut out[o * (rows * m)..(o + 1) * (rows * m)], &left, &right);
    }
    out
}

fn add_words(sum: &mut [u64], x: &[u64]) {
    for i in 0..x.len() {
        sum[i] ^= x[i];
    }
}

/// The planes of the linear parts of a line of bits.
fn plain_bits(store: &Store, line: &Line, m: usize) -> Vec<u64> {
    let mut out = vec![0u64; m * line.count.div_ceil(64)];
    if let Some(a) = line.form.linear {
        add_words(&mut out, store.point(a).words());
    }
    if let Some(a) = line.wire {
        add_words(&mut out, store.point(a).words());
    }
    if let Some(a) = line.public {
        add_words(&mut out, store.public(a).words());
    }
    out
}

/// The whole products of a dot of bits, and the weighted linear parts and other products of its line.
pub fn bits(plan: &Plan, store: &Store, line: &Line, w: &[K], x: &mut Vec<K>, y: &mut Vec<K>) -> K {
    let Some(d) = line.dot else { return K::ZERO };
    let ((d, own), e, outer) = (d.checked(256), plan.terms.small(), d.outer);
    let (m, z) = (e.m, K::powers(e));
    let (factors, side) = (factors(w, &z, m, d.rows, outer), Side { m, view: d.left, outer });
    weighed(store.point(d.left.wire).words(), &side, (d.rows, d.inner * outer), &factors, d.rows * m, x);
    let side = Side { m, view: d.right, outer };
    packed(store.point(d.right.wire).words(), &side, d.cols, d.inner * outer, &z, y);
    let (mut plain, mut rows) = (plain_bits(store, line, m), Vec::with_capacity(d.rows * outer));
    packed(&plain, &Side { m, view: own, outer }, d.cols, d.rows * outer, &z, &mut rows);
    let out = K::dot(&w[..rows.len()], &rows);
    plain.zeroize();
    rows.zeroize();
    out
}

/// Appends, for each place of the rows of a laid side, the element whose coefficients are its columns.
fn columns(laid: &[u32], cols: usize, out: &mut Vec<P>) {
    let len = laid.len() / cols;
    for n in 0..len {
        let mut x = [0; DEGREE];
        for c in 0..cols {
            x[c] = laid[c * len + n];
        }
        out.push(P(x));
    }
}

#[inline(always)]
fn add_scaled(sum: &mut [u32; DEGREE], a: u32, weight: &P) {
    for k in 0..DEGREE {
        sum[k] = sum[k].wrapping_add(a.wrapping_mul(weight.0[k]));
    }
}

#[inline(always)]
fn reduce_all(sum: &mut [u32; DEGREE]) {
    for k in 0..DEGREE {
        sum[k] = fp::reduce(sum[k]);
    }
}

/// Appends, for each place of the rows of a laid side, the sum of these rows times their weights.
fn scaled(laid: &[u32], d: &Dot, w: &[P], out: &mut Vec<P>) {
    let len = d.inner * d.outer;
    for n in 0..len {
        let mut sum = [0; DEGREE];
        for r in 0..d.rows {
            add_scaled(&mut sum, laid[r * len + n], &w[r * d.outer + n % d.outer]);
            if (r + 1) % ROOM == 0 || r + 1 == d.rows {
                reduce_all(&mut sum);
            }
        }
        out.push(P(sum));
    }
}

fn take_off(x: &mut [u32], less: &[u32]) {
    for i in 0..less.len() {
        x[i] = fp::sub(x[i], less[i]);
    }
}

/// The linear parts of a line modulo p, which has a wire or a public vector.
fn plain_shorts(store: &Store, line: &Line) -> Vec<u32> {
    let mut out = vec![0u32; line.count];
    if let Some(a) = line.form.linear {
        out.copy_from_slice(store.point(a).residues());
    }
    if let Some(a) = line.public {
        take_off(&mut out, store.public(a).residues());
    } else if let Some(a) = line.wire {
        take_off(&mut out, store.point(a).residues());
    }
    out
}

/// The whole products and the weighted linear parts of a line modulo p.
pub fn shorts(store: &Store, line: &Line, w: &[P], x: &mut Vec<P>, y: &mut Vec<P>) -> P {
    let Some(d) = line.dot else { return P::ZERO };
    let (d, own) = d.checked(DEGREE);
    scaled(&dot::side(store.point(d.left.wire).residues(), &d.left, d.rows, &d), &d, w, x);
    columns(&dot::side(store.point(d.right.wire).residues(), &d.right, d.cols, &d), d.cols, y);
    let (mut plain, mut rows) = (plain_shorts(store, line), Vec::with_capacity(d.rows * d.outer));
    columns(&dot::side(&plain, &own, d.cols, &Dot { inner: d.rows, ..d }), d.cols, &mut rows);
    let out = P::dot(&w[..rows.len()], &rows);
    plain.zeroize();
    rows.zeroize();
    out
}
