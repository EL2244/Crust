//! The bytes of the items that a signer keeps in memory, with each vector packed to the bits of its values.
use frazil::items::LABEL;
use frazil::profile::{Form, GAMMA, Profile};
use frazil::view::COMMITMENT;

/// The lengths of the four vectors of an attempt, of the verdict bits of a kit and of the steps of a batch.
pub fn lengths(p: &Profile) -> [usize; 6] {
    let two = (p.form == Form::Two) as usize;
    [p.bundles(), 256, two * GAMMA, two * LABEL * (p.late() + 1), p.cells(), two * LABEL * p.n]
}

/// For these attempts, kits and coins in so many batches, once the commitments are taken.
pub fn bytes(p: &Profile, [attempts, kits, coins]: [usize; 3], batches: usize) -> usize {
    let (x, two) = (lengths(p), (p.form == Form::Two) as usize);
    let (bits, packed) =
        (p.modulus().ilog2() as usize + 1, |count: usize, bits: usize| (count * bits).div_ceil(8));
    // An attempt holds values modulo q on 23 bits, its commitment and a digest of 64 bytes. In two rounds it also holds
    // two keys of 64 bytes and the mask of its kit, whose verdict bits are erased at Commit.
    let attempt = packed(x[0], 23) + packed(x[1] + x[2] + x[3] + two, bits) + COMMITMENT + 64 + 128 * two;
    let kit = packed(1, bits) + packed(x[4], p.small().m);
    let marks = packed(attempts + kits, 2) + packed(coins, 1);
    // A batch holds two digests, its turn and its steps.
    attempts * attempt + kits * kit + marks + batches * (129 + packed(x[5], bits))
}
