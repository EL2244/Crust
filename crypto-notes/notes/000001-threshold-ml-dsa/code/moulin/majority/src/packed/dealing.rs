//! The deal of a packed batch. All parties deal. Each receiver reads a value from a stream for each dealing. Degree + 1
//! of these fix the polynomial, and for the other receivers the dealer tells the coordinator the difference to the true
//! point. The coordinator mixes the differences of all dealers, and hands each receiver one sum for each value.
use moulin_core::field::{Fp, Scalar};
use moulin_core::ntt::N;
use moulin_core::pack::write_values;
use moulin_core::secret::Secret;
use moulin_core::shamir::{mix, numbers};

use super::layout::{Layout, over_256, slots, sylvester, tells, weights};
use crate::channel::{Channel, Entry};
use crate::deal::{Both, Deal, per, vandermonde};
use crate::group::position;
use crate::suite::{DEAL, POINT};

/// One row of count draws for each place of the side, from the own place to it or from it. The own row is 0.
fn streams<F: Scalar>(
    ch: &Channel,
    label: &str,
    kept: bool,
    side: &[usize],
    count: usize,
    out: bool,
) -> Secret<Vec<F>> {
    let (mut pairs, mut starts) = (Vec::new(), Vec::new());
    for j in 0..side.len() {
        if side[j] != ch.me {
            pairs.push(if out { [ch.me, side[j]] } else { [side[j], ch.me] });
            starts.push(count * j);
        }
    }
    let mut rows = Secret::new(vec![F::ZERO; count * side.len()]);
    ch.draw(label, &Deal::name(kept), &pairs, true, count, &mut rows, &starts);
    rows
}

/// The rows that a dealer reads for its polynomials.
fn dealt<F: Scalar>(ch: &Channel, kept: bool, side: &[usize], count: usize) -> Secret<Vec<F>> {
    streams(ch, POINT, kept, side, count, true)
}

/// The rows that it reads for its covers.
fn covering(ch: &Channel, side: &[usize], count: usize) -> Secret<Vec<Fp>> {
    streams(ch, DEAL, false, side, count, true)
}

/// The own points of count values: the rows from all dealers, with the own row, mixed by the Vandermonde matrix.
fn outputs<F: Scalar>(
    ch: &Channel,
    l: &Layout,
    label: &str,
    kept: bool,
    own: &[F],
    count: usize,
) -> Secret<Vec<F>> {
    let mut rows = streams::<F>(ch, label, kept, &ch.group.olds(), own.len(), false);
    rows[own.len() * ch.me..own.len() * (ch.me + 1)].copy_from_slice(own);
    let mut points = Secret::new(vec![F::ZERO; count]);
    mix(&rows, own.len(), &vandermonde(&ch.group.old, l.width), &mut points, [l.width, 1]);
    points
}

/// The positions that fix the polynomials of a class of dealings, and those that are evaluated: told ones and the own.
fn roles(me: usize, class: usize, m: usize, open: usize) -> (Vec<usize>, Vec<usize>) {
    let (mut nodes, mut targets) = (Vec::new(), Vec::new());
    for j in 0..m {
        if j == me || tells(me, j, class, m, open) {
            targets.push(j);
        } else {
            nodes.push(j);
        }
    }
    (nodes, targets)
}

/// The numbers of these positions of the side.
fn points<F: Scalar>(all: &[u8], positions: &[usize]) -> Vec<F> {
    let mut out = Vec::with_capacity(positions.len());
    for j in 0..positions.len() {
        out.push(F::small(all[positions[j]] as i64));
    }
    out
}

/// Dealing g: each target row gets the polynomial's value less the draw that it holds, and extra the values at further points.
fn evaluate<F: Scalar>(
    rows: &mut [F],
    count: usize,
    g: usize,
    roles: &(Vec<usize>, Vec<usize>),
    weights: &[Vec<F>],
    extra: &mut [F],
) {
    let (nodes, targets) = roles;
    let mut column = Secret::new(Vec::with_capacity(nodes.len()));
    for a in 0..nodes.len() {
        column.push(rows[count * nodes[a] + g]);
    }
    for t in 0..targets.len() {
        rows[count * targets[t] + g] = F::dot(&weights[t], &column) - rows[count * targets[t] + g];
    }
    for e in 0..extra.len() {
        extra[e] = F::dot(&weights[targets.len() + e], &column);
    }
}

/// The dealings of one class among count, of which those below first give values at the points at.
fn deal_class<F: Scalar>(
    rows: &mut [F],
    extra: &mut [F],
    all: &[u8],
    at: &[F],
    roles: &(Vec<usize>, Vec<usize>),
    [class, count, first]: [usize; 3],
) {
    let (m, mut targets) = (all.len(), points::<F>(all, &roles.1));
    targets.extend_from_slice(at);
    let weights = weights(&points::<F>(all, &roles.0), roles.0.len(), &targets);
    for n in 0..(count + m - 1 - class) / m {
        let g = class + m * n;
        let [a, b] = if g < first { [at.len() * g, at.len() * (g + 1)] } else { [0, 0] };
        evaluate(rows, count, g, roles, &weights, &mut extra[a..b]);
    }
}

/// Deals vector v. It appends the entries, and gives the own points and the values of the first dealings at the points at.
fn deal<F: Scalar>(
    ch: &Channel,
    l: &Layout,
    v: usize,
    at: &[F],
    first: usize,
    entry: &mut Entry,
) -> (Secret<Vec<F>>, Secret<Vec<F>>) {
    let ((side, open), count) = (l.side(&ch.group, v), per(l.counts[v], l.width));
    let (m, me, all) = (side.len(), position(&side, ch.me), ch.group.points(&side));
    let (mut rows, mut extra) =
        (dealt::<F>(ch, v > 0, &side, count), Secret::new(vec![F::ZERO; at.len() * first]));
    for class in 0..m {
        deal_class(&mut rows, &mut extra, &all, at, &roles(me, class, m, open), [class, count, first]);
    }
    let mut told = Secret::new(Vec::new());
    for n in 0..m * count {
        if tells(me, n / count, n % count, m, open) {
            told.push(rows[n]);
        }
    }
    entry.extend_from_slice(&write_values(&told));
    if me == m {
        return (Secret::new(Vec::new()), extra);
    }
    (outputs(ch, l, POINT, v > 0, &rows[count * me..count * (me + 1)], l.counts[v]), extra)
}

/// The dealer's ties, k for each tied cover: the masks of mixed values under the inverse of Sylvester's matrix, and the
/// values at 0 of kept polynomials.
fn ties(l: &Layout, at_slots: &[Fp], at_zero: &[Fp]) -> Secret<Vec<Fp>> {
    let (mut out, mut unit) =
        (Secret::new(vec![Fp::ZERO; at_slots.len()]), Secret::new(vec![Fp::ZERO; l.c * l.k]));
    let over = over_256();
    for u in 0..l.mixing / l.c {
        for p in 0..unit.len() {
            unit[p] = at_slots[l.k * (l.c * u + p % l.c) + p / l.c];
        }
        sylvester(&mut unit);
        for p in 0..unit.len() {
            out[l.k * (l.c * u + p % l.c) + p / l.c] = if p < N { over * unit[p] } else { unit[p] };
        }
    }
    out.extend_from_slice(at_zero);
    out
}

/// The dealer's own points, which put each tie into slot 0.
fn own_row(row: &mut [Fp], k: usize, over: Fp, ties: &[Fp], others: &[Fp]) {
    for g in 0..row.len() {
        let tie = if k * g < ties.len() { ties[k * g] } else { Fp::ZERO };
        row[g] = over * (tie - others[g]);
    }
}

/// Deals the covers. The dealer's own point puts the tie into slot 0, and it tells the other slots less their ties.
fn covers(ch: &Channel, l: &Layout, ties: &[Fp], entry: &mut Entry) -> Secret<Vec<Fp>> {
    let (count, olds, me) = (l.coverings(), ch.group.olds(), ch.me);
    let (nodes, mut rows) = (numbers::<Fp>(&ch.group.old), covering(ch, &olds, count));
    let weights = weights(&nodes, nodes.len(), &slots(0, l.k));
    let (over, mut others) = (weights[0][me].inv(), Secret::new(vec![Fp::ZERO; count]));
    mix(&rows, count, &weights[..1], &mut others, [1, 0]);
    own_row(&mut rows[count * me..count * (me + 1)], l.k, over, ties, &others);
    let mut told = Secret::new(vec![Fp::ZERO; (l.k - 1) * count]);
    mix(&rows, count, &weights[1..], &mut told, [l.k - 1, 1]);
    for n in 0..ties.len() / l.k * (l.k - 1) {
        told[n] = told[n] - ties[l.k * (n / (l.k - 1)) + n % (l.k - 1) + 1];
    }
    entry.extend_from_slice(&write_values(&told));
    outputs(ch, l, DEAL, false, &rows[count * me..count * (me + 1)], l.width * count)
}

/// A party's entry, and its points before the coordinator's sums join them: plain values, covers, and kept values in both fields.
pub fn send(ch: &Channel, l: &Layout) -> (Entry, Secret<Vec<Fp>>, Secret<Vec<Fp>>, Both) {
    let mut entry = Secret::new(Vec::new());
    let (plain, at_slots) = deal(ch, l, 0, &slots(0, l.k), l.mixing, &mut entry);
    let (kept, at_zero) = deal(ch, l, 1, &[Fp::ZERO], l.k * l.tied, &mut entry);
    let (kept_q, _) = deal(ch, l, 2, &[], 0, &mut entry);
    let covers = covers(ch, l, &ties(l, &at_slots, &at_zero), &mut entry);
    (entry, plain, covers, (kept, kept_q))
}
