//! The lines of vectors/parts.txt that only keys on small groups have.
use super::{class, copies, rests, sets, shamir};
use crate::params::Row;
use crate::vectors::{digest, hex, longs};

/// The class, and a rest with its weight on seeds from a formula.
pub(crate) fn of_row(r: &Row, put: &mut impl FnMut(&str, String)) {
    let class = class::Class::of(r).unwrap();
    put("class", hex(&class.digest()));
    let (source, mut seeds) = (copies::Source::new(&class, &[1; 64], &[2; 64]), copies::Seeds::blank(&class));
    *seeds.own.0 = [255; 32];
    seeds.shared.0.iter_mut().enumerate().for_each(|(x, seed)| *seed = [(x % 251) as u8; 32]);
    let set = sets::all(r.n) ^ sets::all(r.n + 2 - r.t) | 3;
    let mut x = source.sums(1, &seeds, &[set]).unwrap();
    source.round(&mut x.0, rests::FINE);
    let (fits, weight) = (crate::test::in_range(r, &x.0), shamir::weight(&sets::members(set), 1, 0));
    put(&format!("rest {set}"), format!("{} {} {weight}", digest(&longs(&x.0)), u8::from(fits)));
}
