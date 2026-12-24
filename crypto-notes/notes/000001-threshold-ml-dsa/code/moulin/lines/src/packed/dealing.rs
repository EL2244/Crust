//! The deals of a packed batch, as in packed Moulin: values by corrections in round 2, with the covers whose ties are
//! known then. The covers of the nonces follow in round 4, once the audit has drawn the live rounding pairs.
use moulin_core::field::{Fp, Scalar};
use moulin_core::pack::write_values;
use moulin_core::secret::Secret;
use moulin_core::shamir::{mix, numbers};
use moulin_majority::channel::{Channel, Entry};
use moulin_majority::deal::{Both, Deal, per, vandermonde};
use moulin_majority::group::position;
use moulin_majority::suite::{DEAL, POINT};

use super::Points;
use super::layout::{Layout, slots, tells, weights};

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
    entry.extend_from_slice(&Secret::new(write_values(&told)));
    if me == m {
        return (Secret::new(Vec::new()), extra);
    }
    (outputs(ch, l, POINT, v > 0, &rows[count * me..count * (me + 1)], l.counts[v]), extra)
}

/// The dealer's own points, which put each tie into slot 0.
fn own_row(row: &mut [Fp], k: usize, over: Fp, ties: &[Fp], others: &[Fp]) {
    for g in 0..row.len() {
        let tie = if k * g < ties.len() { ties[k * g] } else { Fp::ZERO };
        row[g] = over * (tie - others[g]);
    }
}

/// Deals the covers of round 2, or the late ones on a stream of their own. The dealer's own point puts the tie into slot
/// 0, and it tells the other slots less their ties.
fn covers(ch: &Channel, l: &Layout, late: bool, ties: &[Fp], entry: &mut Entry) -> Points {
    let (count, olds, me) = (l.coverings()[late as usize], ch.group.olds(), ch.me);
    let (nodes, mut rows) = (numbers::<Fp>(&ch.group.old), streams(ch, DEAL, late, &olds, count, true));
    let weights = weights(&nodes, nodes.len(), &slots(0, l.k));
    let (over, mut others) = (weights[0][me].inv(), Secret::new(vec![Fp::ZERO; count]));
    mix(&rows, count, &weights[..1], &mut others, [1, 0]);
    own_row(&mut rows[count * me..count * (me + 1)], l.k, over, ties, &others);
    let mut told = Secret::new(vec![Fp::ZERO; (l.k - 1) * count]);
    mix(&rows, count, &weights[1..], &mut told, [l.k - 1, 1]);
    for n in 0..ties.len() / l.k * (l.k - 1) {
        told[n] = told[n] - ties[l.k * (n / (l.k - 1)) + n % (l.k - 1) + 1];
    }
    entry.extend_from_slice(&Secret::new(write_values(&told)));
    outputs(ch, l, DEAL, late, &rows[count * me..count * (me + 1)], l.width * count)
}

/// Round 2: a party's entry, its points before the coordinator's sums join them (plain values, covers, and kept values
/// in both fields), and the secrets of its own polynomials under the rounding pairs.
pub fn send(ch: &Channel, l: &Layout) -> (Entry, Points, Points, Both, Points) {
    let (mut entry, tied) = (Secret::new(Vec::new()), l.k * l.tied);
    let (plain, _) = deal(ch, l, 0, &[], 0, &mut entry);
    let (kept, at_zero) = deal(ch, l, 1, &[Fp::ZERO], tied + l.each * l.candidates, &mut entry);
    let (kept_q, _) = deal(ch, l, 2, &[], 0, &mut entry);
    let covers = covers(ch, l, false, &at_zero[..tied], &mut entry);
    (entry, plain, covers, (kept, kept_q), Secret::new(at_zero[tied..].to_vec()))
}

/// Round 4: the covers of the nonces. Slot s of the covers of place g hides the pair of attempt g of block s.
pub fn late(ch: &Channel, l: &Layout, live: &[usize], secrets: &[Fp]) -> (Entry, Points) {
    let (mut entry, mut ties) = (Secret::new(Vec::new()), Secret::new(Vec::new()));
    for n in 0..l.k * l.coverings()[1] {
        let (s, g, t) = (n % l.k, n / l.k / l.each, n / l.k % l.each);
        ties.push(secrets[l.each * live[l.groups * s + g] + t]);
    }
    let covers = covers(ch, l, true, &ties, &mut entry);
    (entry, covers)
}
