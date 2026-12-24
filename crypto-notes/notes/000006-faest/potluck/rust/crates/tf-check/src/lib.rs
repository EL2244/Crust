//! The joint check that every recorded gate is right. See `docs/protocols/three-party.md`.
//!
//! In an honest-majority backend, a cheater can add errors to products. So the backend records each gate
//! in a [`Transcript`], implements [`Committee`] for the messages, and calls [`verify`] before it opens
//! anything.
//!
//! Random weights turn all relations into 64 equations, one for each gate of a lane. `grid` extends
//! those to a polynomial identity, `fold` evaluates the operands at a random point, and
//! `inner_product` verifies the one equation over GF(2^128) that remains.

mod fold;
pub mod gates;
mod grid;
mod inner_product;
pub mod tower;
mod transcript;
mod vector;
mod weights;

pub use inner_product::dot;
pub use transcript::{Gate, Layer, Relation, Transcript, Wire};
pub use vector::Vector;

use fold::Folder;
use grid::{INSIDE, POINTS};
use inner_product::{Claim, Multiplier};
use tf_core::{Gf128, tally};
use tf_net::{Error, Result};
use tower::embed;
use transcript::Tiles;
use vector::Prefetcher;
use weights::{KindWeights, Weights};

/// One party's shares of some elements, plane by plane.
///
/// The sharing must be linear in each plane, and such that a product of two secrets is the sum, over
/// all parties and planes, of the products of their shares.
pub type Shares = Vec<Vec<Gf128>>;

/// The steps of the check that depend on how secrets are shared. There are at least two tosses
/// before the one opening.
pub trait Committee {
    /// Shares of uniform elements that nobody knows.
    fn random(&mut self, count: usize) -> Result<Shares>;

    /// Uniform elements that no cheater learns while it can still choose an error in an earlier step.
    fn toss(&mut self, count: usize) -> Result<Vec<Gf128>>;

    /// From additive shares to proper ones. A cheater may add errors that it knows.
    fn reshare(&mut self, additive: Vec<Gf128>) -> Result<Shares>;

    /// Reveals the right values or fails.
    fn open(&mut self, shares: Shares) -> Result<Vec<Gf128>>;
}

/// The most folds in one check. The error bounds of both backends assume this.
pub const MAX_FOLDS: usize = 5;

/// Refuses a transcript whose check would take more than [`MAX_FOLDS`] folds. The size is public, so all
/// honest parties refuse alike.
pub fn admit(transcript: &Transcript) -> Result<()> {
    if Claim::folds(blocks(transcript)) > MAX_FOLDS {
        return Err(Error::Refused("too many gates for one check of products"));
    }
    Ok(())
}

/// The number of blocks in the claim that the check of `transcript` starts from.
fn blocks(transcript: &Transcript) -> usize {
    let small: usize = transcript.kinds.iter().map(|kind| kind.tiles.len() * term_count(kind.gate)).sum();
    small + transcript.large_products.len().div_ceil(Vector::LANES)
}

/// Succeeds only if every relation holds, up to the error of the check. There is one transcript for
/// each plane of this party's shares. This runs [`admit`] before it calls the committee.
pub fn verify(committee: &mut dyn Committee, planes: Vec<Transcript>) -> Result<()> {
    admit(&planes[0])?;
    tally::note("check bytes", planes.iter().map(Transcript::bytes).sum::<usize>() as u64);
    let weights = Weights::toss(committee, &planes[0])?;

    // At the gates the polynomial is a sum of results. Elsewhere it is a sum of products.
    let values: Shares = planes.iter().map(|transcript| grid::evaluate(transcript, &weights)).collect();
    let outside = (0..POINTS * POINTS).filter(|point| point / POINTS >= INSIDE || point % POINTS >= INSIDE);
    let shares = committee
        .reshare(outside.clone().map(|point| add_planes(&values, |plane| plane[point])).collect())?;

    // This toss must never be skipped. If published values differ among three parties, only one
    // honest party notices in the first toss, and the other stops here.
    let point = committee.toss(2)?;
    let interpolation = grid::interpolation_weights(POINTS, &point);
    let lanes: Vec<_> =
        (0..Vector::LANES).map(|place| Multiplier::new(weights.lane(fold::lane_at(place)))).collect();
    let mut folder = Folder::new(&grid::interpolation_weights(INSIDE, &point));
    let mut claims = Vec::new();
    for ((transcript, mut values), shares) in planes.into_iter().zip(values).zip(shares) {
        outside.clone().zip(shares).for_each(|(point, share)| values[point] = share);
        let blocks = blocks(&transcript);
        tally::note("check blocks", blocks as u64);
        let mut claim = Claim::new(blocks);
        let large_products = transcript.large_products.chunks(Vector::LANES);
        claim.sum = dot(&interpolation, &values);
        for (kind, weights) in transcript.kinds.into_iter().zip(&weights.kinds) {
            add_tiles(&mut claim, &mut folder, kind, weights, &lanes);
        }
        for (products, &scale) in large_products.zip(&weights.large_products) {
            let weighted = products.iter().zip(&lanes);
            claim.sum ^=
                scale * weighted.clone().fold(Gf128::ZERO, |sum, ([.., z], lane)| sum ^ lane.times(*z));
            claim.add_block(scale, weighted.map(|(&[x, y, _], lane)| [lane.times(x), y]).collect());
        }
        claims.push(claim);
    }
    inner_product::verify(committee, claims)
}

fn add_planes<T>(planes: &[T], term: impl Fn(&T) -> Gf128) -> Gf128 {
    planes.iter().fold(Gf128::ZERO, |sum, plane| sum ^ term(plane))
}

/// One or two products with a common factor: `scale * x * (y + ratio * z)`.
struct Term {
    scale: Gf128,
    x: usize,
    y: usize,
    second: Option<(Multiplier, usize)>,
}

/// The weighted sum of a gate's relations, in as few terms as their order allows.
fn terms(gate: &Gate, relation_weights: &[Gf128]) -> Vec<Term> {
    let mut terms = Vec::new();
    for (relation, &weight) in gate.relations.iter().zip(relation_weights) {
        for &(coefficient, x, y) in relation.products {
            let scale = weight * embed(coefficient);
            match terms.last_mut() {
                Some(last @ Term { second: None, .. }) if last.x == x.index => {
                    last.second = Some((Multiplier::new(scale * last.scale.inverse()), y.index));
                }
                _ => terms.push(Term { scale, x: x.index, y: y.index, second: None }),
            }
        }
    }
    terms
}

fn term_count(gate: &Gate) -> usize {
    terms(gate, &vec![Gf128::ONE; gate.relations.len()]).len()
}

/// Adds the products of the folded operands to `claim`, freeing each tile while it is in the cache.
fn add_tiles(
    claim: &mut Claim,
    folder: &mut Folder,
    kind: Tiles,
    weights: &KindWeights,
    lanes: &[Multiplier],
) {
    let terms = terms(kind.gate, &weights.relations);
    let mut folded = vec![[Vector::ZERO; 128]; kind.gate.operands.len()];
    let mut tiles = kind.tiles.into_iter();
    for &weight in &weights.tiles {
        let tile = tiles.next().expect("one weight per tile");
        let mut upcoming = Prefetcher::new(tiles.as_slice().first().unwrap_or(&tile));
        for (wire, folded) in kind.gate.operands.iter().zip(&mut folded) {
            folder.fold(wire.of(&tile), folded, &mut upcoming);
        }
        drop(tile);
        let operand = |index: usize| Vector::elements(&folded[index]).iter();
        for term in &terms {
            let pairs = lanes.iter().zip(operand(term.x)).zip(operand(term.y));
            let pairs = pairs.map(|((lane, &x), &y)| [lane.times(x), y]);
            let block = match term.second {
                None => pairs.collect(),
                Some((ratio, z)) => {
                    pairs.zip(operand(z)).map(|([x, y], &z)| [x, y ^ ratio.times(z)]).collect()
                }
            };
            claim.add_block(weight * term.scale, block);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exactly_the_checks_of_more_than_five_folds_are_refused() {
        use gates::{chi, inverse, product};
        for (gate, terms) in [(&inverse::GATE, 4), (&chi::GATE, 3), (&product::GATE, 1)] {
            let most = (1 << 20) / terms;
            assert!(admit(&Transcript::hollow(gate, most)).is_ok());
            assert!(matches!(admit(&Transcript::hollow(gate, most + 1)), Err(Error::Refused(_))));
        }
        // All kinds of gate count, and so do products in GF(2^128).
        let mut full = Transcript::hollow(&product::GATE, (1 << 20) - 4);
        assert_eq!(full.bytes(), ((1 << 20) - 4) * 64 * 12 * 64);
        full.add(&chi::GATE, 1);
        full.large_products.resize(Vector::LANES, Default::default());
        assert!(admit(&full).is_ok());
        full.large_products.push(Default::default());
        assert!(admit(&full).is_err());
    }

    /// A check is refused only beyond this size.
    #[test]
    fn a_sixth_fold_needs_more_than_20_gigabytes() {
        let bytes_per_block = |gate: &'static Gate| {
            let mut transcript = Transcript::default();
            transcript.add(gate, transcript::GATES * Vector::LANES);
            transcript.bytes() / term_count(gate)
        };
        let small = [&gates::inverse::GATE, &gates::chi::GATE, &gates::product::GATE].map(bytes_per_block);
        let least = small.into_iter().fold(Vector::LANES * size_of::<[Gf128; 3]>(), usize::min);
        let most_blocks =
            (1..).map(|power| 1 << power).take_while(|&blocks| Claim::folds(blocks) <= MAX_FOLDS).last();
        let bytes = least * most_blocks.unwrap();
        assert_eq!(Claim::folds(most_blocks.unwrap() + 1), 6);
        println!("five folds cover {bytes} bytes of gates or more");
        assert!(bytes > 20_000_000_000);
    }
}
