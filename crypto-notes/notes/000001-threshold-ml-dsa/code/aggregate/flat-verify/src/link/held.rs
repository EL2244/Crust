//! The link of the forms on held keys: the rows, the product trees and the claim on their leaves.
//! It follows moraine-flat.md, section 5, steps 6 to 9, and section 7, steps 5 to 9, at category 1.
use super::*;
use crate::Check;
use crate::pins::Form;

impl<T: Copy> Point<T> {
    /// Tells whether the point has no coordinate, as over F' in a class with no digest.
    pub fn is_absent(&self) -> bool {
        self.coefficient.is_empty()
    }
    /// The row point: the coefficient's coordinates from 4 on, then the slot's low coordinates.
    fn row(&self, shape: Shape) -> Vec<T> {
        joined(&self.coefficient[4..], &self.slot[..shape.low()])
    }
}
/// What the link's rounds leave.
#[derive(Clone, Debug)]
pub struct Link {
    /// The sum of the rows over F, each weighted by eq at the row point over F.
    pub ring_rows: F,
    /// The sum of the rows over F', each weighted by eq at the row point over F'; zero with no digest.
    pub digest_rows: Fp,
    /// Bottom's bit claim on the plane blocks, which becomes link 0.
    pub bits: BitClaim,
    /// Bottom's table claim on the leaves, after step 9's rounds.
    pub leaves: LeafClaim,
}
/// Reads the rows of a class with no digest, one word for each coordinate of F.
/// Their words over F' are zero.
pub fn read_ring_rows(tr: &mut Reader, shape: Shape) -> Res<Vec<[u64; ROW_WORDS]>> {
    read_short_rows(tr, shape.r, fq::DEGREE)
}
/// The sums of the rows over F and over F', each weighted by eq at its field's row point. With no digest the second is 0.
pub fn row_sums(rows: &[[u64; ROW_WORDS]], shape: Shape, ring: &Point<F>, digest: &Point<Fp>) -> (F, Fp) {
    let over_f = ring_rows(rows, &ring.row(shape));
    if digest.is_absent() { (over_f, Fp::ZERO) } else { (over_f, digest_rows(rows, &digest.row(shape))) }
}
/// Runs the link's rounds: reads the rows, draws eta and tau, then runs Dense, Bottom and the table claim.
/// It needs no key. With no digest the rows have no words over F'.
pub fn rounds(
    tr: &mut Reader,
    shape: Shape,
    grind: u32,
    ring: &Point<F>,
    digest: &Point<Fp>,
    run: &impl Runner,
) -> Res<Link> {
    let digested = !digest.is_absent();
    let rows = if digested { read_rows(tr, shape.r)? } else { read_ring_rows(tr, shape)? };
    let (generators, row) = draw_roots(tr, shape.r, grind, digested, run)?;
    // The roots' claim is sum_y eq(tau, y) prod_t eta_t^V_y[t], computed from the rows just read.
    let value = mle(&generators.roots(&rows, &[], run), &row);
    let roots = tree::Level { value, row, position: Vec::new() };
    // Dense runs over w + 4 coordinates: four nibble coordinates, then w word coordinates.
    let (bits, leaves) = trees(tr, shape.log_words() + 4, roots)?;
    let (point, value, map) = table(tr, leaves, digested)?;
    let (ring_rows, digest_rows) = row_sums(&rows, shape, ring, digest);
    Ok(Link {
        ring_rows,
        digest_rows,
        bits: BitClaim::new(shape, &bits.row, &bits.word, bits.bit, bits.value),
        leaves: LeafClaim { generators, point, value, map },
    })
}
impl Share<Fp> {
    /// The share over F' of the plane block's planes. With no digest it has no part, so each leaf H2 is 1.
    pub fn of_digest(form: Form, shape: Shape, point: &Point<Fp>, weights: &[Fp]) -> Self {
        if point.is_absent() {
            return Self { parts: Vec::new(), weights: Vec::new(), entry: Vec::new() };
        }
        Self::of_planes(planes::over_fp(form), shape, point, weights)
    }
}
/// Computes H1~ and H2~ at the table claim's point from the bases and checks the claim's value.
/// It reads no proof word.
#[expect(clippy::too_many_arguments, reason = "each field brings a point and its weights")]
pub fn check_leaves(
    run: &impl Runner,
    form: Form,
    shape: Shape,
    claim: &LeafClaim,
    ring: &Point<F>,
    ring_weights: &[F],
    digest: &Point<Fp>,
    digit_weights: &[Fp],
) -> Res<()> {
    let ring = Share::of_planes(planes::over_f(form), shape, ring, ring_weights);
    let digest = Share::of_digest(form, shape, digest, digit_weights);
    let side = Side::of_block(shape, &claim.point, ring, digest);
    let [a, b] = side.sums(run, &claim.generators)?;
    let product = a.plus_one() * b.plus_one();
    let mapped = match claim.map {
        Some(map) => map.of(product),
        None => product,
    };
    need(mapped == claim.value, Check::Leaves)
}
