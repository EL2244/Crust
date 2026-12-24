//! Opens shared values after the commit point, as in section 2 of specs/moulin-majority.md. A short vector opens by
//! OpenShort, one echo of shares. A long one opens by OpenLong: the first round hands each party the shares
//! of its values G(j), and the second round echoes those values.
//!
//! Tags make each honest entry its party's own, and f + 1 honest shares fix a polynomial of degree f, so a
//! party that passes the tests holds the true values.
use core::hint::black_box;
use core::ops::Range;

use crate::coordinator::Relay;
use crate::field::Scalar;
use crate::guard::hold;
use crate::identify::{Column, Misfit};
use crate::link::{Link, Received};
use crate::prep::Running;
use crate::quorum::{Quorum, Side};
use crate::secret::Secret;
use crate::shamir::{Fit, groups, symbols};
use crate::wire::{Field, Name, Route, Vector, len, read_values, write_values};
use crate::{End, Test, check, holds};

/// A field in which values open, with the form in which the decoding of an inconsistent list takes its
/// shares.
pub trait Opens: Scalar {
    fn column(points: Vec<Self>) -> Column;
}

impl Opens for crate::field::Fp {
    fn column(points: Vec<Self>) -> Column {
        Column::P(points)
    }
}

impl Opens for crate::field::Fq {
    fn column(points: Vec<Self>) -> Column {
        Column::Q(points)
    }
}

/// What only a party or only the coordinator does in an opening.
pub trait Opener: Running {
    /// The rows of shares that the role tests after the first round of OpenLong, one row per sender. A
    /// party's rows hold the shares of its own values G(j), and the coordinator's rows hold the shares of the
    /// whole vector.
    fn spread_rows<F: Scalar>(&self, received: &Received, i: usize, own: &[F]) -> Secret<Vec<F>>;

    /// At the coordinator, records the coordinates from `first` on whose shares do not fit, for the decoding
    /// of an inconsistent list. A party does nothing.
    fn misfits<F: Opens>(&mut self, _rows: &[F], _first: usize) {}

    /// At the coordinator, identifies as a cheater each party whose listed values G(j) differ from those that
    /// the first round gave, and fails `Test::OpenedDegree` if there is one. A party does nothing.
    fn meet<F: Scalar>(&mut self, _listed: &[F], _values: &[F]) -> Result<(), End> {
        Ok(())
    }
}

impl Opener for Link {
    fn spread_rows<F: Scalar>(&self, received: &Received, i: usize, own: &[F]) -> Secret<Vec<F>> {
        // The rows come in the order of the senders, with this party's own values G(j), computed from its own
        // shares, in its place.
        let mut rows = Secret::new(Vec::new());
        for k in 0..self.place {
            append(&mut rows, received.direct(i, k));
        }
        rows.extend_from_slice(&symbols(own, &[self.party()], self.quorum.f));
        for k in self.place..self.quorum.old.len() - 1 {
            append(&mut rows, received.direct(i, k));
        }
        rows
    }
}

impl Opener for Relay {
    fn spread_rows<F: Scalar>(&self, received: &Received, i: usize, _: &[F]) -> Secret<Vec<F>> {
        let (held, mut rows) = (received.held(i), Secret::new(Vec::new()));
        for k in 0..held.len() {
            append(&mut rows, &held[k]);
        }
        rows
    }

    fn misfits<F: Opens>(&mut self, rows: &[F], first: usize) {
        let (parties, degree) = (self.quorum.points(Side::Old), self.quorum.f);
        let (fit, length, mut values) =
            (Fit::at_zero(&parties, degree), rows.len() / parties.len(), Vec::new());
        for k in first..length {
            let (mut column, mut at) = (Vec::with_capacity(parties.len()), k);
            while at < rows.len() {
                column.push(rows[at]);
                at += length;
            }
            if fit.open(&column).is_none() {
                values.push(F::column(column));
            }
        }
        self.misfit(Misfit { values, parties, degree });
    }

    fn meet<F: Scalar>(&mut self, listed: &[F], values: &[F]) -> Result<(), End> {
        let (due, length) =
            (symbols(values, &self.quorum.old, self.quorum.f), groups(values.len(), self.quorum.f));
        let mut identified = Vec::new();
        let mut place = 0;
        while length * place < listed.len() && length * place < due.len() {
            if differs(listed, &due, length * place, length) {
                identified.push(place);
            }
            place += 1;
        }
        self.name(&identified);
        if holds(Test::OpenedDegree, identified.is_empty()) { Ok(()) } else { Err(End::BadMessage) }
    }
}

/// Whether the pieces of `a` and `b` of this length from `first` on differ. A piece may end early at the end
/// of its slice.
fn differs<F: Scalar>(a: &[F], b: &[F], first: usize, length: usize) -> bool {
    let (end_a, end_b) = (
        if a.len() - first < length { a.len() } else { first + length },
        if b.len() - first < length { b.len() } else { first + length },
    );
    let mut differ = end_a != end_b;
    for k in first..end_a {
        if !differ && a[k] != b[k] {
            differ = true;
        }
    }
    differ
}

/// The entries of an echo in field number `i` at the given places, one row per sender. Each row holds the
/// values of the vector of this number.
pub fn rows_at<F: Scalar>(
    received: &Received,
    quorum: &Quorum,
    i: usize,
    vector: usize,
    places: Range<usize>,
) -> Secret<Vec<F>> {
    let mut out = Secret::new(Vec::new());
    for place in places.start..places.end {
        append_entry(&mut out, received, quorum, i, vector, place);
    }
    out
}

/// Appends the values of the vector of this number in the entry at this place.
fn append_entry<F: Scalar>(
    out: &mut Secret<Vec<F>>,
    received: &Received,
    quorum: &Quorum,
    i: usize,
    vector: usize,
    place: usize,
) {
    append(out, vector_of(received, quorum, i, vector, place));
}

/// The bytes of the vector of this number in the entry at this place, in field number `i`.
fn vector_of<'a>(received: &'a Received, quorum: &Quorum, i: usize, vector: usize, place: usize) -> &'a [u8] {
    let form = received.field(i).entry_of(quorum, place);
    &received.entry(i, place)[len(&form[..vector])..][..form[vector].len()]
}

/// Appends the values read from a vector's bytes, which may be secret; the copy that it reads is wiped.
fn append<F: Scalar>(out: &mut Secret<Vec<F>>, bytes: &[u8]) {
    let values = Secret::new(read_values::<F>(bytes));
    out.extend_from_slice(&values);
}

/// `Test::OpenedDegree` on rows of shares from all parties of S: they must lie on polynomials of degree f,
/// whose values at 0 it returns. On a failure the coordinator first records the inconsistent list.
pub fn fitted<F: Opens, O: Opener>(role: &mut O, rows: &[F]) -> Result<Secret<Vec<F>>, End> {
    let fit = Fit::at_zero(&role.quorum().points(Side::Old), role.quorum().f);
    let (values, misfit) = fit.read(rows);
    // The values stay secret at a party until it lists them.
    let values = Secret::new(values);
    if let Some(first) = misfit {
        role.misfits(rows, first);
    }
    check(Test::OpenedDegree, misfit.is_none())?;
    // A party reads the rows again, so that one skipped test cannot let f corrupt parties set a value, such
    // as the accept bit b, at a single party.
    if role.link().is_some() {
        let (again, misfit) = fit.read(black_box(rows));
        hold(alike!(*Secret::new(again), *values) && misfit.is_none());
    }
    Ok(values)
}

/// The same test on one vector of the entries of an echo from S.
pub fn listed<F: Opens, O: Opener>(
    role: &mut O,
    received: &Received,
    i: usize,
    vector: usize,
) -> Result<Vec<F>, End> {
    let rows = rows_at(received, role.quorum(), i, vector, role.quorum().places(Side::Old));
    let values = fitted(role, &rows)?;
    Ok(values.to_vec())
}

/// OpenShort: each party of S gives its shares as its entry of an echo and gets the opened values. The
/// coordinator has no shares to give.
pub async fn list<F: Opens, O: Opener>(
    role: &mut O,
    name: Name,
    points: Secret<Vec<F>>,
    count: usize,
) -> Result<Vec<F>, End> {
    list_named(role, name, Vec::new(), points, count).await
}

/// OpenShort whose tags also cover these bytes after the name.
pub async fn list_named<F: Opens, O: Opener>(
    role: &mut O,
    name: Name,
    more: Vec<u8>,
    points: Secret<Vec<F>>,
    count: usize,
) -> Result<Vec<F>, End> {
    let data = vec![clearing!(write_values(&points))];
    drop(points);
    let field = Field::of(Route::Echo(name), vec![Vector::of::<F>(count)]).named_after(more);
    let received = role.carry(vec![field], data).await?;
    listed(role, &received, 0, 0)
}

/// What the first round of OpenLong has opened: a party's own values G(j), or the whole vector at the
/// coordinator.
pub struct Symbols<F: Scalar> {
    values: Secret<Vec<F>>,
    count: usize,
}

/// The form of one party's values G(j), for a vector of this length.
pub fn symbol_form<F: Scalar>(quorum: &Quorum, count: usize) -> Vector {
    Vector::of::<F>(groups(count, quorum.f))
}

/// The first round of OpenLong: each party gets all shares of its own values G(j), which must fit.
pub async fn spread<F: Opens, O: Opener>(
    role: &mut O,
    name: Name,
    points: Secret<Vec<F>>,
    count: usize,
) -> Result<Symbols<F>, End> {
    let data = vec![clearing!(write_values(&points))];
    let received =
        role.carry(vec![Field::of(Route::Spread(name), vec![Vector::of::<F>(count)])], data).await?;
    let values = clearing!({
        let rows = role.spread_rows(&received, 0, &points);
        fitted(role, &rows)
    })?;
    Ok(Symbols { values, count })
}

impl<F: Opens> Symbols<F> {
    /// A party's entry in the second round of OpenLong: its values G(j).
    pub fn entry(&self) -> Vec<u8> {
        write_values(&self.values)
    }

    /// `Test::OpenedDegree` on the listed values G(j), a vector of the entries of an echo from S. It gives
    /// the values of the long vector.
    pub fn open_at<O: Opener>(
        self,
        role: &mut O,
        received: &Received,
        i: usize,
        vector: usize,
    ) -> Result<Vec<F>, End> {
        let listed = rows_at(received, role.quorum(), i, vector, role.quorum().places(Side::Old));
        self.opened(role, listed)
    }

    /// Identifies cheaters at the coordinator, then runs `Test::OpenedDegree` on the listed values G(j), one
    /// row per party of S. It reads the coefficients of each group and drops the zero padding.
    fn opened<O: Opener>(self, role: &mut O, listed: Secret<Vec<F>>) -> Result<Vec<F>, End> {
        let quorum = role.quorum().clone();
        role.meet(&listed, &self.values)?;
        let (mut values, misfit) = Fit::coefficients(&quorum.old, quorum.f).read(&listed);
        check(Test::OpenedDegree, misfit.is_none())?;
        values.truncate(self.count);
        Ok(values)
    }
}

/// Both rounds of OpenLong, for a vector whose values G(j) form the whole entry of the second round.
pub async fn spread_and_list<F: Opens, O: Opener>(
    role: &mut O,
    [spreading, listing]: [Name; 2],
    points: Secret<Vec<F>>,
    count: usize,
) -> Result<Vec<F>, End> {
    let symbols = spread(role, spreading, points, count).await?;
    let field = Field::of(Route::Echo(listing), vec![symbol_form::<F>(role.quorum(), count)]);
    let received = role.carry(vec![field], vec![symbols.entry()]).await?;
    symbols.open_at(role, &received, 0, 0)
}
