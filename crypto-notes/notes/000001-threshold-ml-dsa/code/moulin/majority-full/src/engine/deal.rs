//! Deals shared values from the dealers to a group of parties, modulo P and modulo q, following Algorithm 1
//! (Deal) in section 3 of specs/moulin-majority.md.
//!
//! In each dealing a dealer fixes a polynomial by its values at the receivers that read them from a stream of
//! their run key, one more than the degree. It sends each other receiver its share, masked by a second
//! stream. A receiver then holds one value of each dealer's polynomial, and combines them with the weights
//! i^h into its shares of as many dealt values as there are dealers beyond f.
use core::ops::Range;

use crate::field::{Fp, Fq, P, Scalar};
use crate::hash::draws_into;
use crate::link::{Link, Received};
use crate::quorum::Side::Dealers;
use crate::quorum::{Quorum, Side};
use crate::secret::Secret;
use crate::shamir::{lagrange, mix, numbers, powers};
use crate::wire::{Field, Route, Vector, len, read_values};

/// A deal from the dealers to a group of parties, with a given count of values modulo P and modulo q.
#[derive(Clone, Copy)]
pub struct Deal {
    /// Whether this deal gives output values rather than working values. It also sets the name that the
    /// deal's streams read.
    kept: bool,
    counts: [usize; 2],
    to: Side,
}

/// Shares in both fields, modulo P and modulo q.
pub type Both = (Secret<Vec<Fp>>, Secret<Vec<Fq>>);

fn within(places: Range<usize>, place: usize) -> bool {
    places.start <= place && place < places.end
}

impl Deal {
    pub const fn new(kept: bool, to: &Side, counts: [usize; 2]) -> Self {
        Self { kept, counts, to: *to }
    }

    /// The name under which the deal's streams are derived, which keeps the output deal apart from the
    /// working deal.
    fn name(&self) -> Vec<u8> {
        if self.kept { b"kept".to_vec() } else { b"plain".to_vec() }
    }

    /// The number of values that one dealing gives, the count of dealers less f.
    fn width(&self, quorum: &Quorum) -> usize {
        let dealers = quorum.places(Dealers);
        dealers.end - dealers.start - quorum.f
    }

    fn count<F: Scalar>(&self) -> usize {
        if F::MODULUS == P { self.counts[0] } else { self.counts[1] }
    }

    /// The number of dealings in the field of `F`: the count of values divided by the width of a dealing,
    /// rounded up.
    pub fn dealings<F: Scalar>(&self, quorum: &Quorum) -> usize {
        let (count, width) = (self.count::<F>(), self.width(quorum));
        count / width + if count % width == 0 { 0 } else { 1 }
    }

    pub fn field(&self, quorum: &Quorum) -> Field {
        let form =
            vec![Vector::values(self.dealings::<Fp>(quorum)), Vector::values_q(self.dealings::<Fq>(quorum))];
        Field::of(Route::Dealt, form).between(Dealers, self.to)
    }

    /// Steps 1 and 2 of the deal at a dealer. Returns the dealer's own value in each of its dealings, and its
    /// entries for the receivers that read no stream for their shares, each masked by a second stream. The
    /// own value is the polynomial at the dealer's index, or at 0 if the dealer does not receive the deal. A
    /// party that is no dealer returns empty values.
    pub fn send(&self, link: &Link) -> (Both, Vec<u8>) {
        if !link.quorum.is_dealer(link.place) {
            return ((Secret::new(Vec::new()), Secret::new(Vec::new())), Vec::new());
        }
        let (rows, rows_q, field) = (self.rows::<Fp>(link), self.rows::<Fq>(link), self.field(&link.quorum));
        let (form, form_q) = (field.entry[0], field.entry[1]);
        let strings = rows.len() / form.count;
        let mut out = Vec::with_capacity(strings * (form.len() + form_q.len()));
        for k in 1..strings {
            let (string, string_q) = (
                &rows[form.count * k..form.count * (k + 1)],
                &rows_q[form_q.count * k..form_q.count * (k + 1)],
            );
            form.write_values(&mut out, string);
            form_q.write_values(&mut out, string_q);
        }
        let (mut own, mut own_q) =
            (Secret::new(Vec::with_capacity(form.count)), Secret::new(Vec::with_capacity(form_q.count)));
        own.extend_from_slice(&rows[..form.count]);
        own_q.extend_from_slice(&rows_q[..form_q.count]);
        ((own, own_q), out)
    }

    /// A dealer's own row of values in one field, followed by one row for each receiver it sends to, in
    /// rising order. The stream values of the receivers that read their shares fix the polynomial, and the
    /// sent rows are masked by the second stream.
    fn rows<F: Scalar>(&self, link: &Link) -> Secret<Vec<F>> {
        let (quorum, me, count, to) = (&*link.quorum, link.place, self.dealings::<F>(&link.quorum), self.to);
        let (seeded, places) = (quorum.seeded(to, me), quorum.places(to));
        let mut sent = Vec::new();
        for j in places.start..places.end {
            if quorum.deals(to, me, j) {
                sent.push(j);
            }
        }
        let mut given = Secret::new(vec![F::ZERO; count * seeded.len()]);
        let (mut pairs, mut starts, mut nodes) = (Vec::new(), Vec::new(), Vec::new());
        for k in 0..seeded.len() {
            pairs.push([me, seeded[k]]);
            starts.push(count * k);
            nodes.push(quorum.point(seeded[k]));
        }
        self.add_streams(link, "point", true, &pairs, &mut given, &starts, count);
        let nodes = numbers(&nodes);
        let mut parties = Vec::with_capacity(1 + sent.len());
        parties.push(own_point(link, places));
        for k in 0..sent.len() {
            parties.push(quorum.point(sent[k]));
        }
        let parties = numbers(&parties);
        let mut weights = Vec::with_capacity(parties.len());
        for k in 0..parties.len() {
            weights.push(lagrange(&nodes, parties[k]));
        }
        let mut formed = Secret::new(vec![F::ZERO; count * weights.len()]);
        mix(&given, count, &weights, &mut formed, [1, count]);
        drop(given);
        let (mut pairs, mut starts) = (Vec::with_capacity(sent.len()), Vec::with_capacity(sent.len()));
        for k in 0..sent.len() {
            pairs.push([me, sent[k]]);
            starts.push(count * (k + 1));
        }
        self.add_streams(link, "deal", true, &pairs, &mut formed, &starts, count);
        formed
    }

    /// Step 3 of the deal: a receiver's shares of the dealt values, from its own values if it dealt and from
    /// the entries of field `i` that it received. The vector modulo P has capacity for `room` more values. A
    /// party outside the receivers gets none.
    pub fn take_at(&self, link: &Link, own: Both, received: &Received, i: usize, room: usize) -> Both {
        self.take_entries(link, own, &received.field(i).entry, received.private(i), room)
    }

    /// Step 3 of the deal on the form of an entry and on the entries that this receiver got, one after
    /// another.
    pub fn take_entries(
        &self,
        link: &Link,
        (own, own_q): Both,
        form: &[Vector],
        got: &[u8],
        room: usize,
    ) -> Both {
        if !within(link.quorum.places(self.to), link.place) {
            return (Secret::new(Vec::new()), Secret::new(Vec::new()));
        }
        (self.points(link, own, form, got, room), self.points(link, own_q, form, got, 0))
    }

    fn points<F: Scalar>(
        &self,
        link: &Link,
        own: Secret<Vec<F>>,
        form: &[Vector],
        got: &[u8],
        room: usize,
    ) -> Secret<Vec<F>> {
        let (quorum, me, count, to) = (&*link.quorum, link.place, self.dealings::<F>(&link.quorum), self.to);
        // An entry holds the vector modulo P and then the one modulo q.
        let vector = if F::MODULUS == P { 0 } else { 1 };
        let (size, start, length) = (len(form), len(&form[..vector]), form[vector].len());
        let dealers = quorum.places(Dealers);
        let mut held = Secret::new(vec![F::ZERO; count * (dealers.end - dealers.start)]);
        let (mut seeded, mut seeded_at, mut sent, mut sent_at) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for i in dealers.start..dealers.end {
            let at = count * (i - dealers.start);
            if i == me {
                held[at..at + count].copy_from_slice(&own);
            } else if quorum.deals(to, i, me) {
                copy_values(&mut held[at..at + count], &got[size * sent.len()..][start..][..length]);
                sent.push([i, me]);
                sent_at.push(at);
            } else {
                seeded.push([i, me]);
                seeded_at.push(at);
            }
        }
        self.add_streams(link, "point", true, &seeded, &mut held, &seeded_at, count);
        self.add_streams(link, "deal", false, &sent, &mut held, &sent_at, count);
        let (nodes, width) = (numbers(&quorum.points(Dealers)), self.width(quorum));
        let mut table = Vec::with_capacity(nodes.len());
        for d in 0..nodes.len() {
            table.push(powers(nodes[d], width));
        }
        let mut weights = Vec::with_capacity(width);
        for r in 0..width {
            let mut row = Vec::with_capacity(nodes.len());
            for d in 0..nodes.len() {
                row.push(table[d][r]);
            }
            weights.push(row);
        }
        let mut points = Secret::new(Vec::with_capacity(self.count::<F>() + room));
        for _ in 0..self.count::<F>() {
            points.push(F::ZERO);
        }
        mix(&held, count, &weights, &mut points, [width, 1]);
        points
    }

    /// A dealer's part i^h p(0) of each dealt value, from its own values at 0, which it keeps in step 2 of
    /// resharing.
    pub fn totals<F: Scalar>(&self, link: &Link, own: &[F]) -> Secret<Vec<F>> {
        let (powers, total) =
            (powers(F::small(link.party() as i64), self.width(&link.quorum)), self.count::<F>());
        // A party that deals nothing here has no own values and reserves no capacity.
        let mut out = Secret::new(Vec::with_capacity(total.min(own.len() * powers.len())));
        for k in 0..own.len() {
            for m in 0..powers.len() {
                if out.len() < total {
                    out.push(powers[m] * own[k]);
                }
            }
        }
        out
    }

    /// Adds the values of the streams of this label, each from a dealer to a receiver, to the row of `count`
    /// values that starts at the matching offset in `starts`, or subtracts them if `adds` is false.
    fn add_streams<F: Scalar>(
        &self,
        link: &Link,
        label: &str,
        adds: bool,
        pairs: &[[usize; 2]],
        into: &mut [F],
        starts: &[usize],
        count: usize,
    ) {
        let (name, modulus) = (self.name(), F::MODULUS.to_le_bytes());
        let mut first = 0;
        while first < pairs.len() {
            let last = if pairs.len() - first < 4 { pairs.len() } else { first + 4 };
            let mut streams = Vec::with_capacity(last - first);
            for k in first..last {
                streams.push(link.stream_of_two(label, pairs[k][0], pairs[k][1], &name, &modulus));
            }
            draws_into(streams, count, into, &starts[first..last], &[adds; 4][..last - first]);
            first = last;
        }
    }
}

/// The index at which a dealer's own values lie: its own if it receives the deal, and 0 if not.
fn own_point(link: &Link, places: Range<usize>) -> u8 {
    if within(places, link.place) { link.party() } else { 0 }
}

/// Sets each entry of `into` to the next value read from the bytes.
fn copy_values<F: Scalar>(into: &mut [F], bytes: &[u8]) {
    into.copy_from_slice(&Secret::new(read_values::<F>(bytes))[..into.len()]);
}
