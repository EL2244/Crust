//! Opening shared values at degree f. Tags make each honest entry its party's own, and f + 1 honest points fix the
//! polynomial. So a party that finds all points on one polynomial holds the true value.
//!
//! A short vector opens as a list of points. A long one opens in two rounds: f + 1 values are the coefficients of a code
//! word, each party opens its own symbol of it, and all list their symbols.
use moulin_core::field::{Element, Scalar, weigh};
use moulin_core::pack::{Vector, read_into};
use moulin_core::secret::Secret;
use moulin_core::shamir::{Fit, groups, symbols};

use crate::Abort;
use crate::channel::{Channel, Message, entry, single};
use crate::group::Group;
use crate::wire::{Field, Landed, Route, TAG};

/// The values at 0 of vector v of the entries of these places in field n, if they fit this degree.
pub fn at_zero<F: Scalar>(
    group: &Group,
    landed: &Landed,
    n: usize,
    v: usize,
    places: &[usize],
    degree: usize,
) -> Result<Vec<F>, Abort> {
    match Fit::at_zero(&group.points(places), degree).open(&landed.rows(n, v, places)) {
        Some(values) => Ok(values),
        None => Err(Abort::Inconsistent),
    }
}

/// The same for a list from all of S in the first field.
pub fn listed<F: Scalar>(ch: &Channel, landed: &Landed, v: usize) -> Result<Vec<F>, Abort> {
    at_zero(&ch.group, landed, 0, v, &ch.group.olds(), ch.group.f)
}

/// A list of count values under a name.
pub fn list<F: Scalar>(ch: &Channel, name: &[u8], points: &[F], count: usize) -> Message {
    single(Field::echo(&ch.group, name, &[Vector::of::<F>(count)]), entry(points))
}

/// A random linear combination of values plus the blind that ends them. Its points fit a degree if all values do.
pub fn fit_sum<F: Scalar, W: Element<F>>(r: W, first: &[F], last: &[F]) -> Secret<Vec<F>> {
    let (last, blind) = last.split_at(last.len() - W::DEGREE);
    Secret::new((W::read(blind, 0) + weigh(r, first, last)).values().to_vec())
}

/// The first round of a long vector. It gives the message and the party's point of its own symbols.
pub fn spread<F: Scalar>(ch: &Channel, name: &[u8], points: &[F], count: usize) -> (Message, Secret<Vec<F>>) {
    let olds = ch.group.olds();
    let field = Field::new(&ch.group, Route::Spread, name, &olds, &olds, &[Vector::of::<F>(count)]);
    let own = if ch.is_party() {
        symbols(points, &[ch.group.point(ch.me)], ch.group.f)
    } else {
        Secret::new(Vec::new())
    };
    (single(field, entry(points)), own)
}

/// The party's symbols, from all points of them. The coordinator's channel has none.
pub fn own_symbols<F: Scalar>(ch: &Channel, landed: &Landed, own: &[F]) -> Result<Secret<Vec<F>>, Abort> {
    symbols_in(ch, landed, 0, own)
}

/// The same for a spread in field n.
pub fn symbols_in<F: Scalar>(
    ch: &Channel,
    landed: &Landed,
    n: usize,
    own: &[F],
) -> Result<Secret<Vec<F>>, Abort> {
    if !ch.is_party() {
        return Ok(Secret::new(Vec::new()));
    }
    // A vector that grows in read_into frees its old buffer unwiped, so the rows have their room from the start.
    let bytes = Vector::of::<F>(own.len()).len();
    let mut rows = Secret::new(Vec::with_capacity(own.len() * ch.group.old.len()));
    for i in 0..ch.group.old.len() {
        if i == ch.me {
            rows.extend_from_slice(own);
        } else {
            read_into(&landed.piece(n, if i < ch.me { i } else { i - 1 }, bytes + TAG)[..bytes], &mut rows);
        }
    }
    opened(&Fit::at_zero(&ch.group.old, ch.group.f), &rows)
}

/// What secret columns open, if all fit. The values are wiped after a misfit too.
fn opened<F: Scalar>(fit: &Fit<F>, rows: &[F]) -> Result<Secret<Vec<F>>, Abort> {
    let (values, misfit) = fit.read(rows);
    let values = Secret::new(values);
    if misfit.is_none() { Ok(values) } else { Err(Abort::Inconsistent) }
}

/// The form of one party's symbols for a vector of count values.
pub fn symbol_form<F: Scalar>(group: &Group, count: usize) -> Vector {
    Vector::of::<F>(groups(count, group.f))
}

/// The count values of the long vector, from the listed symbols.
pub fn gathered<F: Scalar>(ch: &Channel, landed: &Landed, count: usize) -> Result<Vec<F>, Abort> {
    gathered_in(ch, landed, 0, count)
}

/// The same for symbols in vector v of the entries.
pub fn gathered_in<F: Scalar>(
    ch: &Channel,
    landed: &Landed,
    v: usize,
    count: usize,
) -> Result<Vec<F>, Abort> {
    match Fit::coefficients(&ch.group.old, ch.group.f).open(&landed.rows(0, v, &ch.group.olds())) {
        Some(values) => Ok(values[..count].to_vec()),
        None => Err(Abort::Inconsistent),
    }
}
