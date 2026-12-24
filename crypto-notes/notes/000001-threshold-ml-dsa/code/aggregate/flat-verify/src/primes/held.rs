//! The verifier's steps 4 and 5 on held keys: the sums over keys, `Pub`, the side `S` and the claim `cl'`.
//! It follows moraine-flat.md, section 5, steps 4 and 5, and gives the two tests of step 6.
use super::COEFFICIENT_BITS;
use super::DIGIT_BITS;
use super::Rounds;
use super::W1_STEP;
use super::digest_claim;
use super::ring_index;
use super::ring_weights;
use super::side_value;
use super::total;
use crate::Check;
#[cfg(not(feature = "gf128"))]
use crate::Refusal;
use crate::Res;
use crate::fp;
use crate::fp::Fp;
use crate::fq::F;
use crate::mldsa::K;
use crate::mldsa::L;
use crate::need;
use crate::pins::Form;
use crate::planes::U_OFFSET;
use crate::planes::Z_OFFSET;
use crate::run::Runner;
use crate::sides;
use crate::statement::Statement;
use alloc::vec::Vec;

/// The values that steps 4 and 5 compute from the held keys and the points of step 3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sides {
    /// The weight `ws_m` in `F` of each segment of the ring parts, in the order of section 4.
    pub ring_weights: Vec<F>,
    /// The weights `eq(yg, g)` of the digits over `F'`.
    pub digit_weights: Vec<Fp>,
    /// The value that the rows' sum over `F` must have in step 6.
    pub ring_want: F,
    /// The side `S` of step 5, or 1 with no digest.
    pub side: Fp,
    /// The claim `cl'` that must equal `S` times the rows' sum over `F'`, or 0 with no digest.
    pub digest_claim: Fp,
}
impl Sides {
    /// Makes the two tests of step 6 on the rows' sums over `F` and over `F'`.
    pub fn require(&self, ring_rows: F, digest_rows: Fp) -> Res<()> {
        need(ring_rows == self.ring_want, Check::RowsOverF)?;
        need(self.side * digest_rows == self.digest_claim, Check::RowsOverFp)
    }
}
/// What step 4 computes over F from the signers.
struct OverRing {
    /// A_0 to A_4, and the sum over the transforms of 2^13 t1.
    keys: [F; L + 1],
    /// Om*.
    sum: F,
    /// The half form's cx and wx.
    clear: [F; 2],
    /// sel~(xs), the sum of eq(xs, j) over the first s slots.
    set: F,
}
/// The whole forms at category 1 have no half form, so cx and wx are never read.
#[cfg(feature = "gf128")]
fn clear_sums(_: Statement, _: &[F], _: &[F], _: &impl Runner) -> Res<[F; 2]> {
    Ok([F::ZERO; 2])
}
/// The half form's cx and wx, which are zero in the whole form.
#[cfg(not(feature = "gf128"))]
fn clear_sums(st: Statement, slots: &[F], xu: &[F], run: &impl Runner) -> Res<[F; 2]> {
    match sides::public_side(st.challenges, st.w1, slots, xu, run) {
        Some(sums) => Ok(sums),
        None => Err(Refusal(Check::Ball)),
    }
}
/// Step 4 over F.
fn over_ring(st: Statement, r: &Rounds, run: &impl Runner) -> Res<OverRing> {
    let (slots, xu) = (sides::ring_slots(&r.ring.slot, st.slots()), &r.ring.coefficient);
    let ((keys, sum), clear) =
        both!(run, Ok(sides::key_side(st, &slots, &r.transform, xu, run)), clear_sums(st, &slots, xu, run))?;
    Ok(OverRing { keys, sum, clear, set: total(&slots[..st.count()]) })
}
/// The side S from the keys' matrices and the error digits, which lie in the slots from s on.
fn matrix_side(st: Statement, r: &Rounds, run: &impl Runner) -> Fp {
    let slots = sides::digest_slots(&r.digest.slot, st.slots());
    let point = ring_index(&r.digit, &r.digest.coefficient);
    let matrices = sides::matrix_side(st, &slots, &point, r.ring_point, run);
    side_value(st.pin, r, matrices, &slots[st.count()..])
}
/// Step 5 over F': the side S, and step 2's claim cl' from ct.
/// With no digest no row has a part over F', so S = 1 and the claim 0 hold the rows' sum over F' to zero.
fn over_digest(st: Statement, r: &Rounds, run: &impl Runner) -> Res<(Fp, Fp)> {
    if st.pin.digested() {
        both!(run, Ok(matrix_side(st, r, run)), Ok(digest_claim(st.pin, r, st.ct)))
    } else {
        Ok((Fp::ONE, Fp::ZERO))
    }
}
/// The weights of the segments, and the value that the rows over F must sum to.
fn ring_want(form: Form, claim: F, x: &OverRing) -> (Vec<F>, F) {
    let [a0, a1, a2, a3, a4, t1] = x.keys;
    // A_5 carries the minus sign of -NTT(2^13 t1), and minus_sum is -Om*.
    let (a5, minus_sum) = (F::ZERO - t1, F::ZERO - x.sum);
    let weights = ring_weights(form, [a0, a1, a2, a3, a4, a5, minus_sum]);
    // The last K weights are those of the segments y_k or r_k; their sum times sel~(xs) gives the J term of Pub.
    let last = total(&weights[weights.len() - K..]);
    let public = match form {
        Form::Whole => last * x.set,
        Form::Half => a5 * x.clear[0] + minus_sum * x.clear[1].scale(W1_STEP) - last * x.set.scale(U_OFFSET),
    };
    // Step 6 requires cl = sum_y eq(., y) Vq_y - 524,091 sel~(xs) sum_(m<5) A_m + Pub, so the rows must sum to this.
    let want = claim + x.set.scale(Z_OFFSET) * total(&weights[..L]) - public;
    (weights, want)
}
/// Whether the points have the lengths that the sums read.
fn fits(st: Statement, r: &Rounds) -> bool {
    let ring = r.transform.len() == COEFFICIENT_BITS && r.ring.coefficient.len() == COEFFICIENT_BITS;
    let digest = r.digit.len() >= DIGIT_BITS && r.digest.coefficient.len() == COEFFICIENT_BITS;
    ring && (digest || !st.pin.digested())
}
/// Computes the sums over keys of step 4 and the side `S` of step 5. It reads no transcript.
pub fn sides(st: Statement, r: &Rounds, run: &impl Runner) -> Res<Sides> {
    need(fits(st, r), Check::PointLength)?;
    let (ring, (side, digest_claim)) = both!(run, over_ring(st, r, run), over_digest(st, r, run))?;
    let (ring_weights, ring_want) = ring_want(st.pin.form, r.ring_claim, &ring);
    Ok(Sides { ring_weights, digit_weights: fp::eq_table(&r.digit), ring_want, side, digest_claim })
}
