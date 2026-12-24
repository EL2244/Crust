//! Checks an object of a form whose verifier holds the keys: whole, with or without a digest, or half.
//! Under feature gf128 this is the category 1 check of moraine-flat.md, section 7.
//! Otherwise it is the category 3 check of moraine-flat.md, sections 5, 6 and 9.
use crate::Res;
use crate::link;
use crate::link::Link;
use crate::link::Shape;
use crate::primes;
use crate::primes::Rounds;
use crate::primes::Sides;
use crate::run::Runner;
use crate::statement::Statement;
use crate::transcript::Reader;

/// The category 1 check of the whole forms, as in section 7.
#[cfg(feature = "gf128")]
mod level1;
/// Checks an object of a whole form at category 1 against the held keys.
#[cfg(feature = "gf128")]
pub use level1::verify;
/// The category 3 check of the whole and half forms, as in sections 5 and 6.
#[cfg(not(feature = "gf128"))]
mod level3;
/// Checks an object of a whole or half form at category 3 against the held keys.
#[cfg(not(feature = "gf128"))]
pub use level3::verify;

/// The link's rounds, and beside them the sums over keys, which cost the most and read no transcript.
fn linked(tr: &mut Reader, st: Statement, points: &Rounds, run: &impl Runner) -> Res<(Link, Sides)> {
    let shape = Shape::new(st.pin, st.slots());
    both!(
        run,
        link::rounds(tr, shape, st.pin.grind_roots, &points.ring, &points.digest, run),
        primes::sides(st, points, run)
    )
}
/// The two tests of section 5, step 6, on the rows, then the test on the leaves at the end of step 9.
/// They read no transcript.
fn leaves(st: Statement, points: &Rounds, link: &Link, sides: &Sides, run: &impl Runner) -> Res<()> {
    sides.require(link.ring_rows, link.digest_rows)?;
    let (shape, ring, digest) = (Shape::new(st.pin, st.slots()), &sides.ring_weights, &sides.digit_weights);
    link::check_leaves(run, st.pin.form, shape, &link.leaves, &points.ring, ring, &points.digest, digest)
}
