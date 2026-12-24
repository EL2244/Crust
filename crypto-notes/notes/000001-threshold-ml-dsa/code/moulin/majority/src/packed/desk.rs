//! What the coordinator computes in a packed batch. It reads each opened value from the points of all parties, and
//! shares it again on a polynomial that vanishes at f parties, which then need no message for it.
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::pack::{Vector, len, read_into, read_values, write_values};
use moulin_core::shamir::{mix, numbers};

use super::layout::{Layout, rank, slots, sylvester, tells, weights};
use crate::committee::Task;
use crate::deal::{per, vandermonde};
use crate::group::{Group, position};
use crate::prepare::Early;
use crate::rounding::rounded;
use crate::wire::Cut;

/// The coordinator's state. In a plain batch it gives nothing.
pub struct Desk {
    layout: Option<Box<Layout>>,
    /// The mixed differences between covers and ties, by dealing, slot and output.
    covers: Vec<Fp>,
    /// The rounded opened parts of the nonces.
    nonces: Vec<Fq>,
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

/// The roots of the opened squares and their inverses, if each is a nonzero square.
fn roots(squares: &[Fp]) -> Option<Vec<Fp>> {
    let (inverses, mut out, mut all) =
        (Fp::inverse_roots(squares), Vec::with_capacity(2 * squares.len()), true);
    for n in 0..squares.len() {
        all = all && inverses[n] != Fp::ZERO;
        out.push(squares[n] * inverses[n]);
    }
    out.extend_from_slice(&inverses);
    if all { Some(out) } else { None }
}

/// Sylvester's matrix on each unit of c polynomials among the first b.
fn mix_units(l: &Layout, values: &mut [Fp]) {
    let mut unit = vec![Fp::ZERO; l.c * l.k];
    for u in 0..l.b / l.c {
        for p in 0..unit.len() {
            unit[p] = values[l.k * (l.c * u + p % l.c) + p / l.c];
        }
        sylvester(&mut unit);
        for p in 0..unit.len() {
            values[l.k * (l.c * u + p % l.c) + p / l.c] = unit[p];
        }
    }
}

impl Desk {
    /// The state before round 1.
    pub fn new(task: &Task) -> Self {
        let layout = if task.group.k == 0 { None } else { Some(Box::new(Layout::of(task))) };
        Self { layout, covers: Vec::new(), nonces: Vec::new() }
    }

    /// Round 2: the sums of entries, and the mixed differences of covers.
    fn deal(&mut self, e: &Early, l: &Layout, messages: &[Cut], given: &mut [Vec<u8>]) {
        sums::<Fp>(e, l, 0, messages, given);
        sums::<Fp>(e, l, 1, messages, given);
        sums::<Fq>(e, l, 2, messages, given);
        let (told, length, mut rows) =
            (told::<Fp>(&e.ch.fields()[0].entry, 3, messages), (l.k - 1) * l.coverings(), Vec::new());
        for i in 0..told.len() {
            rows.extend_from_slice(&told[i]);
        }
        self.covers = vec![Fp::ZERO; l.width * length];
        mix(&rows, length, &vandermonde(&e.ch.group.old, l.width), &mut self.covers, [l.width, 1]);
    }

    /// All slots of the values that round n opens, each less the tie of its cover.
    fn read(&self, e: &Early, l: &Layout, n: usize, messages: &[Cut]) -> Vec<Fp> {
        let (mut rows, count, start) = (Vec::new(), l.shown(n), l.start(n));
        for i in 0..messages.len() {
            read_into::<Fp>(messages[i].at(if n == 7 { 2 } else { 0 }), &mut rows);
        }
        let (nodes, mut values) = (numbers::<Fp>(&e.ch.group.old), vec![Fp::ZERO; l.k * count]);
        mix(&rows, count, &weights(&nodes, nodes.len(), &slots(0, l.k)), &mut values, [l.k, 1]);
        for j in 0..count {
            let cover = l.cover_of(&e.audit.live, n, start, j);
            let at = l.width * (l.k - 1) * (cover / l.width) + cover % l.width;
            for s in 1..l.k {
                values[l.k * j + s] = values[l.k * j + s] + self.covers[at + l.width * (s - 1)];
            }
        }
        values
    }

    /// Round 6: the opened parts of the nonces, rounded to Z_q.
    fn round_nonces(&mut self, e: &Early, l: &Layout, values: &[Fp]) {
        for i in 0..e.task.attempts {
            let mut y = Vec::with_capacity(COORDINATES);
            for g in 0..COORDINATES {
                let [p, s] = l.coordinate(i, g);
                y.push(values[l.k * p + s]);
            }
            self.nonces.extend_from_slice(&rounded(&e.params, &y, &[0; COORDINATES]));
        }
    }

    /// The values in clear, and what each place is given, for the messages of round n. None if a square fails its test.
    pub fn give(&mut self, e: &Early, n: usize, messages: &[Cut]) -> Option<(Vec<u8>, Vec<Vec<u8>>)> {
        let (l, group) = match &self.layout {
            Some(l) if n >= 2 && n <= 11 => (**l, &e.ch.group),
            _ => return Some((Vec::new(), Vec::new())),
        };
        let mut given = vec![Vec::new(); group.size()];
        if n == 2 {
            self.deal(e, &l, messages, &mut given);
            return Some((Vec::new(), given));
        }
        let mut values = self.read(e, &l, n, messages);
        if n == 11 {
            return Some((write_values(&values), given));
        } else if n == 3 {
            values = roots(&values)?;
        } else if n == 5 {
            mix_units(&l, &mut values);
        }
        let lead = if n == 6 { l.k * l.b } else { 0 };
        share(group, &l, 0, l.k, &values[lead..], &mut given);
        if n == 6 {
            share(group, &l, 1, 1, &values[..lead], &mut given);
            self.round_nonces(e, &l, &values);
        }
        Some((Vec::new(), given))
    }

    /// x plus the rounded opened part of the nonce of attempt i, which parties of a packed batch do not see.
    pub fn plus_nonce(&self, i: usize, x: &[Fq]) -> Vec<Fq> {
        let mut out = x.to_vec();
        for g in 0..if self.nonces.is_empty() { 0 } else { out.len() } {
            out[g] = out[g] + self.nonces[COORDINATES * i + g];
        }
        out
    }
}

#[cfg(test)]
mod tests;
