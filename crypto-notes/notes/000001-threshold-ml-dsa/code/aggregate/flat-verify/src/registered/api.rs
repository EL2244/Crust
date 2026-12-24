//! Verify for the registered form: the header's checks, then a check's steps in transcript order.
//! It follows moraine-flat.md, section 8, and moraine-flat-registered.md, section 3, steps 4 to 13.
use super::Header;
use super::Statement;
use super::link;
use super::link::Link;
use super::opening;
use super::rounds;
use super::rounds::Folds;
use super::rounds::Places;
use super::rounds::Sides;
use super::statement::public_words;
use crate::Check;
use crate::Refused;
use crate::Res;
use crate::boolean;
use crate::claims::Sample;
use crate::need;
use crate::object::Object;
use crate::pins::Pin;
use crate::primes;
use crate::primes::Rounds;
use crate::run::Checked;
use crate::run::Runner;
use crate::statement::SALT;
use crate::transcript::Digest;
use crate::transcript::Reader;
use alloc::vec::Vec;

/// A commitment's root with its sample.
type Committed = (Digest, Sample);

/// Step 1: the salt and the slot oracle's root end message 0, and the sample v1 follows its draws.
fn first(tr: &mut Reader, base: &Pin) -> Res<Committed> {
    tr.words(SALT)?;
    let root = tr.read_root()?;
    let slot = tr.draw_es(base.n);
    let word = tr.draw_es(base.form.log_words());
    let value = tr.read_e()?;
    Ok((root, Sample { slot, word, value }))
}
/// Step 13: the Boolean half, then the opening of tree 1 and C2, then no word left.
fn rest(
    mut tr: Reader,
    st: Statement,
    c1: &Committed,
    c2: &Committed,
    link: &Link,
    run: &impl Runner,
) -> Res<()> {
    let (n, s) = (st.pin.base.n, st.indices.len());
    let claim = boolean::verify_registered(&mut tr, n, s, &st.public, &link.bits, &c1.1)?;
    let second = opening::claims(&c2.1, &link.entries, &link.records);
    opening::verify(&mut tr, st.pin, st.slots(), [&c1.0, &c2.0], &claim, &second, run)?;
    tr.finish()
}
/// The tests of steps 7 and 9 that need no further transcript word.
fn equations(places: &Places, sides: &Sides, folds: &Folds, link: &Link, run: &impl Runner) -> Res<()> {
    folds.opened.check()?;
    rounds::require(places, sides, folds, link.fold_rows, run)
}
/// The leaves of steps 10 and 12, on the four sides and the tree of powers.
fn leaves(
    st: Statement,
    points: &Rounds,
    sides: &Sides,
    folds: &Folds,
    link: &Link,
    run: &impl Runner,
) -> Res<()> {
    let block = link::Block {
        ring: &points.ring,
        ring_weights: &sides.ring_weights,
        digest: &points.digest,
        digit_weights: &sides.digit_weights,
        digit_bits: st.pin.base.digits().bits,
    };
    let tree = link::Tree::new(st.pin, st.slots());
    link::check_leaves(
        run,
        tree,
        &link.leaves,
        block,
        &link.powers,
        &folds.ring,
        &folds.digest,
        &sides.weights,
    )
}
/// The tests that read no transcript word.
fn ends(
    st: Statement,
    points: &Rounds,
    places: &Places,
    sides: &Sides,
    folds: &Folds,
    link: &Link,
    run: &impl Runner,
) -> Res<((), ())> {
    both!(run, equations(places, sides, folds, link, run), leaves(st, points, sides, folds, link, run))
}
/// Checks a proof of the statement.
fn check(st: Statement, proof: &[u64], run: &impl Runner) -> Res<()> {
    let base = &st.pin.base;
    let mut tr = Reader::keyed(base.byte, &st.words(), proof);
    let c1 = first(&mut tr, base)?;
    // Steps 2 and 3: the ring rounds over F and F'.
    let points = primes::rounds(&mut tr, base)?;
    // Steps 4 and 5: the sums over keys and the rounds on the index of Om'.
    let places = rounds::places(&mut tr)?;
    // Step 6: the root of C2 and its sample v2.
    let c2 = opening::sample(&mut tr, st.pin)?;
    // Steps 7 and 8: the queries to tree 0 and the rounds on the entries of C2.
    let folds = rounds::folds(&mut tr, st)?;
    let tree = link::Tree::new(st.pin, st.slots());
    // The sides read no later word, so they run beside the link's transcript.
    let (link, sides) = both!(
        run,
        link::rounds(&mut tr, tree, base.grind_roots, &folds.ring, &folds.digest, run),
        rounds::sides(st, &points, &places, &folds, run)
    )?;
    both!(run, rest(tr, st, &c1, &c2, &link, run), ends(st, &points, &places, &sides, &folds, &link, run))?;
    Ok(())
}
/// Checks an object against the identifier, the header and the message M', and returns the set indices, rising.
pub fn verify(
    id: &[u8],
    header: &[u8],
    message: &[u8],
    object: &[u8],
    run: &impl Runner,
) -> Result<Vec<usize>, Refused> {
    let header = Header::parse(id, header)?;
    let Some(public) = public_words(message) else {
        return Err(Refused::Unsupported);
    };
    let (pin, o) = Object::parse_registered(object, header.keys)?;
    // Address applies only to two set indices with one label.
    header.require_apart(&o.indices)?;
    let st = Statement::new(&pin, &header, o.bitmap, &o.indices, public, o.ct)?;
    need(!o.long, Check::ProofLong)?;
    check(st, &o.proof, &Checked(run))?;
    Ok(o.indices)
}
