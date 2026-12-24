//! The check of a firm batch once more, for the search after it has failed.
use super::slots::Sides;
use super::slots::Spread;
use super::slots::tested;
use super::slots::weights;
use super::*;
use crate::firm::tally::coins;
use crate::hash::Digest;
use crate::program::firm::Test;

/// The coins of the weights (step 0) or of the level before this step.
pub(crate) fn stream(test: &Test, step: usize, views: &[Digest], without: u64) -> Stream {
    let before = rule::off(without, if step == 0 { rule::WEIGHTS } else { rule::LEVEL_COINS }) as usize;
    coins(&views[test.weighed + step - before], 0, test.ring)
}

/// The weights of a test, and the first weight of each line.
pub(crate) fn public<T: Big>(
    plan: &Plan,
    test: &Test,
    views: &[Digest],
    without: u64,
) -> (Vec<T>, Vec<usize>) {
    weights(plan, test, &mut stream(test, 0, views, without), without)
}

/// A party's points in a test, slot by slot where nothing else is said.
pub(crate) struct Replay {
    /// Z before the first level, and the first entries of X and Y after all levels, or zero if X is empty.
    pub first: Data,
    pub x: Data,
    pub y: Data,
    /// What it has handed in at each level.
    pub levels: Vec<Data>,
    /// The part of the sum of the rows.
    pub rows: Data,
    /// Its term on each tested wire.
    pub terms: Data,
}

fn end<T: Big>(side: &Side<T>, which: usize) -> T {
    match which {
        0 => side.z,
        _ if side.x.is_empty() => T::default(),
        1 => side.x[0],
        _ => side.y[0],
    }
}

fn ends<T: Big>(sides: &[Side<T>], which: usize) -> Data {
    let mut out = Vec::with_capacity(sides.len());
    for s in 0..sides.len() {
        out.push(end(&sides[s], which));
    }
    T::wrap(out)
}

fn read(spread: &Spread, which: usize) -> Data {
    match &spread.0 {
        Sides::K(s) => ends(s, which),
        Sides::F(s) => ends(s, which),
        Sides::P(s) => ends(s, which),
        Sides::L(s) => ends(s, which),
    }
}

/// Folds count levels, and gives what party me hands in at each.
fn levels(
    spread: &mut Spread,
    (plan, test, store): (&Plan, &Test, &Store),
    count: usize,
    views: &[Digest],
    (me, without): (usize, u64),
) -> Vec<Data> {
    let mut out = Vec::new();
    for level in 0..count {
        out.push(spread.values(plan, test, store, level, me));
        spread.fold(plan, test, store, level, &mut stream(test, level + 1, views, without));
    }
    out
}

/// Runs a test again on the points that were kept.
pub(crate) fn replay(
    plan: &Plan,
    test: &Test,
    (store, gap): (&Store, &Data),
    views: &[Digest],
    (me, without): (usize, u64),
) -> Replay {
    let mut spread = Spread::new(plan, test, store, &mut stream(test, 0, views, without), without);
    let first = read(&spread, 0);
    let levels = levels(&mut spread, (plan, test, store), test.levels.len(), views, (me, without));
    let rows = match &spread.0 {
        Sides::K(s) => K::wrap(tested(s, plan, test, store).1),
        Sides::F(s) => F::wrap(tested(s, plan, test, store).1),
        Sides::P(s) => P::wrap(tested(s, plan, test, store).1),
        Sides::L(s) => Data::L(tested(s, plan, test, store).1),
    };
    let terms = spread.terms(plan, test, store, me, gap);
    Replay { first, x: read(&spread, 1), y: read(&spread, 2), levels, rows, terms }
}
