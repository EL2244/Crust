//! What the coordinator computes in a packed batch of lines. It reads each opened value from the points of all parties.
//! Roots of squares, nonces less their pairs and the values of round 11 go to all in clear, and the rest returns as points.
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::pack::{Vector, len, read_into, read_values, write_values};
use moulin_core::shamir::{mix, numbers};
use moulin_majority::deal::{per, vandermonde};
use moulin_majority::group::{Group, position};
use moulin_majority::prepare::Early;
use moulin_majority::wire::Cut;

use super::layout::{Layout, NONCES, RESULTS, rank, slots, tells, weights};
use super::{LATE_FIELD, shown_at};

/// The coordinator's state.
pub struct Desk {
    l: Layout,
    /// The mixed differences between covers and ties, by deal, and then by dealing, slot and output.
    covers: [Vec<Fp>; 2],
}

/// The sums of told entries of vector v for the party at position j of its side. told holds each dealer's entries, and
/// next the place of the first that is not yet used.
fn sums_for<F: Scalar>(
    group: &Group,
    l: &Layout,
    v: usize,
    j: usize,
    told: &[Vec<F>],
    next: &mut [usize],
) -> Vec<F> {
    let ((side, open), mut dealings) = (l.side(group, v), Vec::new());
    for g in 0..per(l.counts[v], l.width) {
        if rank(j, g, side.len()) < open {
            dealings.push(g);
        }
    }
    let mut rows = vec![F::ZERO; told.len() * dealings.len()];
    for i in 0..told.len() {
        let at = position(&side, i);
        for n in 0..dealings.len() {
            if tells(at, j, dealings[n], side.len(), open) {
                rows[dealings.len() * i + n] = told[i][next[i]];
                next[i] += 1;
            }
        }
    }
    let mut out = vec![F::ZERO; l.got(group, 2, v, side[j]).len()];
    mix(&rows, dealings.len(), &vandermonde(&group.old, l.width), &mut out, [l.width, 1]);
    out
}

/// Vector v of the deal's field in each message.
fn told<F: Scalar>(forms: &[Vec<Vector>], v: usize, messages: &[Cut]) -> Vec<Vec<F>> {
    let mut told = Vec::with_capacity(messages.len());
    for i in 0..messages.len() {
        let start = len(&forms[i][..v]);
        told.push(read_values(&messages[i].at(0)[start..start + forms[i][v].len()]));
    }
    told
}

/// Appends to each party's piece its sums of vector v.
fn sums<F: Scalar>(e: &Early, l: &Layout, v: usize, messages: &[Cut], given: &mut [Vec<u8>]) {
    let (told, side) = (told::<F>(&e.ch.fields()[0].entry, v, messages), l.side(&e.ch.group, v).0);
    let mut next = vec![0; told.len()];
    for j in 0..side.len() {
        given[side[j]].extend_from_slice(&write_values(&sums_for(&e.ch.group, l, v, j, &told, &mut next)));
    }
}

/// Appends to each party's piece its points of polynomials of vector v. Polynomial g has its count values of y at the
/// first slots, and 0 at the first f parties of the side rotated by g.
fn share(group: &Group, l: &Layout, v: usize, count: usize, y: &[Fp], given: &mut [Vec<u8>]) {
    let side = l.side(group, v).0;
    let (m, all, mut table) = (side.len(), numbers::<Fp>(&group.points(&side)), Vec::new());
    for class in 0..m {
        let mut nodes = slots(0, count);
        for z in 0..group.f {
            nodes.push(all[(class + z) % m]);
        }
        table.push(weights(&nodes, count, &all));
    }
    for j in 0..m {
        let mut points = Vec::with_capacity(y.len() / count);
        for g in 0..y.len() / count {
            if rank(j, g, m) >= group.f {
                points.push(Fp::dot(&table[g % m][j], &y[count * g..count * (g + 1)]));
            }
        }
        given[side[j]].extend_from_slice(&write_values(&points));
    }
}

/// The roots of the opened squares, if each is a nonzero square.
fn roots(mut squares: Vec<Fp>) -> Option<Vec<Fp>> {
    let (inverses, mut all) = (Fp::inverse_roots(&squares), true);
    for n in 0..squares.len() {
        all = all && inverses[n] != Fp::ZERO;
        squares[n] = squares[n] * inverses[n];
    }
    if all { Some(squares) } else { None }
}

impl Desk {
    /// The state before round 1.
    pub fn new(l: Layout) -> Self {
        Self { l, covers: [Vec::new(), Vec::new()] }
    }

    /// The mixed differences of a deal of covers, from one row for each dealer.
    fn mixed(&self, group: &Group, told: Vec<Vec<Fp>>) -> Vec<Fp> {
        let (length, mut rows) = (told[0].len(), Vec::new());
        for i in 0..told.len() {
            rows.extend_from_slice(&told[i]);
        }
        let mut out = vec![Fp::ZERO; self.l.width * length];
        mix(&rows, length, &vandermonde(&group.old, self.l.width), &mut out, [self.l.width, 1]);
        out
    }

    /// All slots of the values that round n opens, each less the tie of its cover.
    fn read(&self, e: &Early, n: usize, messages: &[Cut]) -> Vec<Fp> {
        let (l, mut rows) = (&self.l, Vec::new());
        let (count, start) = (l.shown(n), l.start(n));
        for i in 0..messages.len() {
            read_into::<Fp>(messages[i].at(2 * shown_at(n)), &mut rows);
        }
        let (nodes, mut values) = (numbers::<Fp>(&e.ch.group.old), vec![Fp::ZERO; l.k * count]);
        mix(&rows, count, &weights(&nodes, nodes.len(), &slots(0, l.k)), &mut values, [l.k, 1]);
        for j in 0..count {
            let [deal, cover] = l.cover_of(n, start, j);
            let at = l.width * (l.k - 1) * (cover / l.width) + cover % l.width;
            for s in 1..l.k {
                values[l.k * j + s] = values[l.k * j + s] + self.covers[deal][at + l.width * (s - 1)];
            }
        }
        values
    }

    /// The values in clear, and what each place is given, for the messages of round n. None if a square fails its test.
    pub fn give(&mut self, e: &Early, n: usize, messages: &[Cut]) -> Option<(Vec<u8>, Vec<Vec<u8>>)> {
        let (l, group) = (self.l, &e.ch.group);
        if n < 2 || n > RESULTS {
            return Some((Vec::new(), Vec::new()));
        }
        let mut given = vec![Vec::new(); group.size()];
        if n == 2 {
            sums::<Fp>(e, &l, 0, messages, &mut given);
            sums::<Fp>(e, &l, 1, messages, &mut given);
            sums::<Fq>(e, &l, 2, messages, &mut given);
            self.covers[0] = self.mixed(group, told(&e.ch.fields()[0].entry, 3, messages));
            return Some((Vec::new(), given));
        } else if n == 4 {
            let mut rows = Vec::with_capacity(messages.len());
            for i in 0..messages.len() {
                rows.push(read_values(messages[i].at(2 * LATE_FIELD)));
            }
            self.covers[1] = self.mixed(group, rows);
        }
        let values = self.read(e, n, messages);
        if n == 3 {
            return Some((write_values(&roots(values)?), given));
        } else if n == RESULTS {
            return Some((write_values(&values), given));
        }
        let lead = if n == NONCES { l.k * l.b } else { 0 };
        share(group, &l, 0, l.k, &values[lead..], &mut given);
        Some((write_values(&values[..lead]), given))
    }
}
