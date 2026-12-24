//! The prover's link for the whole and half forms on held keys.
//! It sends the rows `V_y`, draws `eta` and `tau`, and proves the product tree of the plane block's leaves.
//! It follows moraine-flat.md, section 5, steps 6 to 9, and section 7, steps 5 to 9, at category 1.
use super::*;
use engine::boolean::tables::mle;
use engine::lattice::bottom;
use engine::lattice::claims::Bits;
use engine::lattice::claims::LevelClaim;
use engine::lattice::claims::NO_SECOND;
use engine::lattice::dense::ProductTrees;
use flat_verify::link::BitClaim;
use flat_verify::link::Point;
use flat_verify::pins::Form;
use flat_verify::planes;

/// Multiplies the leaves over `F` by those over `F'`, so that each leaf is `H1 H2`.
/// It writes the products twice: by block, four planes side by side, and in the order of the tree's leaves.
fn join(shape: Shape, ring: &[E8], digest: &[E8], by_block: &mut [E8], leaves: &mut [E]) {
    let vectors = 2 * shape.groups();
    let blocks = by_block.par_chunks_mut(4 * vectors).zip(leaves.par_chunks_mut(64 << shape.high()));
    blocks.enumerate().for_each(|(b, (by_block, leaves))| {
        let (used, rest) = leaves.split_at_mut(32 * vectors);
        // Leaves that no plane names are 1.
        rest.fill(E::ONE);
        let pairs = by_block.as_chunks_mut::<4>().0.iter_mut().zip(used.as_chunks_mut::<32>().0);
        for (v, (h, out)) in pairs.enumerate() {
            for plane in 0..4 {
                let at = (4 * b + plane) * vectors + v;
                h[plane] = mul(ring[at], digest[at])
            }
            for half in [0, 2] {
                spread(h[half], h[half + 1], &mut out[half..], 4)
            }
        }
    });
}
impl Planes {
    /// Tells whether the form has a digest.
    /// With no digest, `F'` has no part, the rows send no words over `F'` and `eta` has no coordinates for it.
    fn digested(&self) -> bool {
        !self.digest.parts.is_empty()
    }
    /// Returns the words of the rows `V_y` as the proof sends them, with the coordinates over `F` alone if no digest.
    fn row_words(&self) -> Vec<u64> {
        let rows = self.rows();
        let sent = if self.digested() { ROW_WORDS } else { fq::DEGREE };
        rows.iter().flat_map(|r| r[..sent].iter().copied()).collect()
    }
}
/// Proves the link of the whole and half forms and returns the bit claim of link 0 on the plane block.
/// `block` holds the plane blocks of the slots as `Planes::new` takes them, and `grind` is the count of bits before `eta`.
#[expect(clippy::too_many_arguments, reason = "each field brings a point and its weights")]
pub fn prove(
    tr: &mut Writer,
    form: Form,
    shape: Shape,
    grind: u32,
    block: &[u64],
    ring: &Point<F>,
    ring_weights: &[F],
    digest: &Point<Fp>,
    digit_weights: &[Fp],
) -> BitClaim {
    let ring = Share::of_planes(planes::over_f(form), shape, ring, ring_weights);
    let digest = Share::of_digest(form, shape, digest, digit_weights);
    let planes = Planes::new(shape, 0, block, (ring, digest));
    // The rows go into the transcript before the nonce and the draws of `eta` and `tau`.
    tr.write_words(&planes.row_words());
    let (generators, row) = draw_roots(tr, shape.r, grind, planes.digested());
    let mut factors =
        [planes.ring.leaves(shape, &generators.ring), planes.digest.leaves(shape, &generators.digest)];
    let mut by_block = Scratch::new(factors[0].len());
    let mut leaves = Buf::pooled(64 << shape.log_words());
    join(shape, &factors[0], &factors[1], &mut by_block, &mut leaves);
    let maps = planes.maps();
    let bits = |map| Bits {
        data: &planes.data,
        stride: 1 << shape.r,
        log_rows: shape.r,
        log_words: shape.log_words(),
        map,
        second: NO_SECOND,
    };
    // Dense reduces the claim on the roots at `tau` to the leaves, and Bottom then splits it into the bit and table claims.
    let tree = ProductTrees::build(bits(&maps[0]), &leaves, 0);
    let roots = LevelClaim { value: mle(&tree.roots(), &row), row, pos: vec![] };
    let nibbles = tree.prove(tr, &roots);
    let (c, on_leaves) = bottom::prove_table(tr, &bits(&maps[1]), &leaves, &nibbles);
    table::prove(tr, shape, &on_leaves, by_block, &mut factors, planes.digested());
    let (row, word) = (back(&c.row), back(&c.word));
    BitClaim::new(shape, &row, &word, back(&c.bit), from_engine(c.value))
}
