//! Random sharings with one value in each polynomial.
//!
//! In each dealing a dealer fixes a polynomial by the points of degree + 1 parties, which read them from a stream, and
//! sends each other receiver its point under a pad. A receiver mixes the points of all dealers by a Vandermonde matrix.
//! At most f dealers are corrupt, so as many outputs as there are further dealers are uniform.
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::pack::{Vector, read_into};
use moulin_core::secret::Secret;
use moulin_core::shamir::{lagrange, mix, numbers, powers};

use crate::channel::{Channel, Entry};
use crate::group::{Group, has, position};
use crate::suite::{DEAL, POINT};
use crate::wire::{Field, Landed, Route};

/// Values in both fields.
pub type Both = (Secret<Vec<Fp>>, Secret<Vec<Fq>>);

/// No values.
pub fn none() -> Both {
    (Secret::new(Vec::new()), Secret::new(Vec::new()))
}

/// The quotient, rounded up.
pub fn per(n: usize, c: usize) -> usize {
    n.div_ceil(c)
}

/// Row r holds the r-th power of each point, for r below width.
pub fn vandermonde<F: Scalar>(points: &[u8], width: usize) -> Vec<Vec<F>> {
    let mut rows = vec![Vec::new(); width];
    for d in 0..points.len() {
        let column = powers(F::small(points[d] as i64), width);
        for r in 0..width {
            rows[r].push(column[r]);
        }
    }
    rows
}

/// The streams from one place to these, with the start of row first + k for the k-th.
fn streams(me: usize, to: &[usize], count: usize, first: usize) -> (Vec<[usize; 2]>, Vec<usize>) {
    let (mut pairs, mut starts) = (Vec::new(), Vec::new());
    for k in 0..to.len() {
        pairs.push([me, to[k]]);
        starts.push(count * (first + k));
    }
    (pairs, starts)
}

/// The Lagrange weights on the nodes at the own point, and then at each further point.
fn weights<F: Scalar>(nodes: &[F], own: u8, points: &[u8]) -> Vec<Vec<F>> {
    let mut weights = Vec::new();
    weights.push(lagrange(nodes, F::small(own as i64)));
    for k in 0..points.len() {
        weights.push(lagrange(nodes, F::small(points[k] as i64)));
    }
    weights
}

/// A deal of so many values mod P and mod q. Plain values serve inside a session and go to the dealers. Kept values
/// outlast it and go to all of S, or to the new committee.
#[derive(Clone, Copy)]
pub struct Deal {
    /// Whether the values are kept.
    pub kept: bool,
    /// The counts mod P and mod q.
    pub counts: [usize; 2],
}

impl Deal {
    /// The name that the streams of the deal read.
    pub fn name(kept: bool) -> Vec<u8> {
        if kept { b"kept".to_vec() } else { b"plain".to_vec() }
    }

    fn receivers(&self, group: &Group) -> Vec<usize> {
        if !self.kept {
            group.dealers()
        } else if group.new > 0 {
            group.news()
        } else {
            group.olds()
        }
    }

    fn count<F: Scalar>(&self) -> usize {
        self.counts[if F::MODULUS == Fp::MODULUS { 0 } else { 1 }]
    }

    fn dealings<F: Scalar>(&self, group: &Group) -> usize {
        per(self.count::<F>(), group.dealers().len() - group.f)
    }

    fn to_new(&self, group: &Group) -> bool {
        if self.kept { group.new > 0 } else { false }
    }

    /// The places whose points of dealer i's polynomials come from streams. They follow i in a circle.
    fn seeded(&self, group: &Group, i: usize) -> Vec<usize> {
        let (dealers, to_new) = (group.dealers(), self.to_new(group));
        let circle = if to_new { group.news() } else { group.dealers() };
        let (start, mut out) = (position(&dealers, i) + 1, Vec::new());
        for k in 0..if to_new { group.new_f + 1 } else { group.f + 1 } {
            out.push(circle[(start + k) % circle.len()]);
        }
        out
    }

    /// The places to which dealer i sends points.
    fn unseeded(&self, group: &Group, i: usize) -> Vec<usize> {
        let (receivers, seeded, mut out) = (self.receivers(group), self.seeded(group, i), Vec::new());
        for k in 0..receivers.len() {
            if receivers[k] != i && !has(&seeded, receivers[k]) {
                out.push(receivers[k]);
            }
        }
        out
    }

    /// The field of the deal.
    pub fn field(&self, group: &Group) -> Field {
        let form = [Vector::values(self.dealings::<Fp>(group)), Vector::values_q(self.dealings::<Fq>(group))];
        let dealers = group.dealers();
        let mut field = Field::plain(group, Route::Hand, &dealers, &form);
        for d in 0..dealers.len() {
            field.to[dealers[d]] = self.unseeded(group, dealers[d]);
        }
        field
    }

    /// A dealer's own row of values, at its point or at 0 if it receives nothing, and then one padded row for each
    /// unseeded receiver.
    fn rows<F: Scalar>(&self, ch: &Channel) -> Secret<Vec<F>> {
        let (group, me, count, name) =
            (&ch.group, ch.me, self.dealings::<F>(&ch.group), Self::name(self.kept));
        let (seeded, sent) = (self.seeded(group, me), self.unseeded(group, me));
        let (pairs, starts) = streams(me, &seeded, count, 0);
        let mut fixed = Secret::new(vec![F::ZERO; count * seeded.len()]);
        ch.draw(POINT, &name, &pairs, true, count, &mut fixed, &starts);
        let nodes = numbers(&group.points(&seeded));
        let own = if ch.among(&self.receivers(group)) { group.point(me) } else { 0 };
        let (weights, (pairs, starts)) =
            (weights(&nodes, own, &group.points(&sent)), streams(me, &sent, count, 1));
        let mut rows = Secret::new(vec![F::ZERO; count * weights.len()]);
        mix(&fixed, count, &weights, &mut rows, [1, count]);
        ch.draw(DEAL, &name, &pairs, true, count, &mut rows, &starts);
        rows
    }

    /// A dealer's own values and its entry. Another party has neither.
    pub fn send(&self, ch: &Channel) -> (Both, Entry) {
        let mut entry = Secret::new(Vec::new());
        if !ch.among(&ch.group.dealers()) {
            return (none(), entry);
        }
        let (p, q) = (self.rows::<Fp>(ch), self.rows::<Fq>(ch));
        let (a, b) = (self.dealings::<Fp>(&ch.group), self.dealings::<Fq>(&ch.group));
        for k in 1..self.unseeded(&ch.group, ch.me).len() + 1 {
            Vector::values(a).write_values(&mut entry, &p[a * k..a * (k + 1)]);
            Vector::values_q(b).write_values(&mut entry, &q[b * k..b * (k + 1)]);
        }
        ((Secret::new(p[..a].to_vec()), Secret::new(q[..b].to_vec())), entry)
    }

    /// A receiver's points in one field, from its own values and the pieces in field n, where this field's vector
    /// starts at byte start of each piece.
    fn points<F: Scalar>(
        &self,
        ch: &Channel,
        own: &[F],
        landed: &Landed,
        n: usize,
        start: usize,
        piece: usize,
    ) -> Secret<Vec<F>> {
        let (group, me, count, dealers) =
            (&ch.group, ch.me, self.dealings::<F>(&ch.group), ch.group.dealers());
        let (sources, length) = (landed.fields[n].sources(me), Vector::of::<F>(count).len());
        let mut held = Secret::new(Vec::with_capacity(count * dealers.len() + 1));
        let (mut seeded, mut seeded_at, mut sent, mut sent_at) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for d in 0..dealers.len() {
            if dealers[d] == me {
                held.extend_from_slice(own);
            } else if has(&sources, dealers[d]) {
                read_into(&landed.piece(n, sent.len(), piece)[start..start + length], &mut held);
                sent.push([dealers[d], me]);
                sent_at.push(count * d);
            } else {
                held.extend_from_slice(&vec![F::ZERO; count]);
                seeded.push([dealers[d], me]);
                seeded_at.push(count * d);
            }
        }
        ch.draw(POINT, &Self::name(self.kept), &seeded, true, count, &mut held, &seeded_at);
        ch.draw(DEAL, &Self::name(self.kept), &sent, false, count, &mut held, &sent_at);
        let (width, mut points) = (dealers.len() - group.f, Secret::new(vec![F::ZERO; self.count::<F>()]));
        mix(&held, count, &vandermonde(&group.points(&dealers), width), &mut points, [width, 1]);
        points
    }

    /// A receiver's points of the dealt values. Another party has none.
    pub fn take(&self, ch: &Channel, own: &Both, landed: &Landed, n: usize) -> Both {
        if !ch.among(&self.receivers(&ch.group)) {
            return none();
        }
        let p = Vector::values(self.dealings::<Fp>(&ch.group)).len();
        let piece = p + Vector::values_q(self.dealings::<Fq>(&ch.group)).len();
        (self.points(ch, &own.0, landed, n, 0, piece), self.points(ch, &own.1, landed, n, p, piece))
    }

    /// The part that a dealer's own values at 0 have in the dealt values.
    pub fn part<F: Scalar>(&self, ch: &Channel, own: &[F]) -> Secret<Vec<F>> {
        let width = ch.group.dealers().len() - ch.group.f;
        let (powers, mut out) =
            (powers(F::small(ch.group.point(ch.me) as i64), width), Secret::new(Vec::new()));
        for n in 0..self.count::<F>() {
            out.push(powers[n % width] * own[n / width]);
        }
        out
    }
}

#[cfg(test)]
pub(crate) mod tests;
