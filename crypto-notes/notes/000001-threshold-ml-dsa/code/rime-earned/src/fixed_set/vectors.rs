//! The lines of vectors/parts.txt that only a fixed set has.
use super::{check, piece};
use crate::params::Row;
use crate::spectrum::Tables;
use crate::vectors::{digest, text, words};

/// A piece, line 1 of the check and the hits of 300 samples.
pub(crate) fn of_row(r: &Row, put: &mut impl FnMut(&str, String)) {
    let (key, sid, set) = ([r.number; 32], [r.number; 64], piece::others(r.t, 2));
    let x = piece::draw(r, &piece::shape(r), &key, &sid, &set, 1).unwrap();
    put("piece", format!("{} {}", digest(&words(&x.0)), u8::from(check::norms(r, &x.0))));
    let sampled = check::Sampled::new(r, &x.0, &key, &piece::check_label(r, &sid, &set, 1));
    put("hits", text(sampled.part(&Tables::new(), (1 << 20) - 150, (1 << 20) + 150).hits.0.iter()));
}
