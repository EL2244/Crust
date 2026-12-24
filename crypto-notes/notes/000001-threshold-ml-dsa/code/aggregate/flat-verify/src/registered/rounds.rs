//! Steps 4, 5, 7 and 8 of the registered form, and the weights and equations of step 9
//! (moraine-flat-registered.md, section 3). The values of step 4 stand for the sums over keys.
//!
//! Each round of these steps is affine in the claim before it, with the challenge as its factor. So a claim is carried as
//! a factor and a rest, and the sums over the opened leaves of tree 0 join only in the equations of step 9.
use super::DIGEST_COLUMNS;
use super::LOG_PLACES;
use super::Leaf;
use super::Opened;
use super::RING_COLUMNS;
use super::Statement;
use super::indices;
use super::records;
use crate::Check;
use crate::Res;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::joined;
use crate::keys::ROWS;
use crate::keys::value_of_row;
use crate::link::Point;
use crate::mldsa::K;
use crate::mldsa::L;
use crate::need;
use crate::pins::Form;
use crate::planes::Z_OFFSET;
use crate::primes;
use crate::primes::COEFFICIENT_BITS;
use crate::primes::DIGEST_BITS;
use crate::primes::Rounds;
use crate::primes::after_round;
use crate::primes::total;
use crate::run::Runner;
use crate::transcript::Reader;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Sub;

#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(feature = "vector")]
mod quick;
#[cfg(not(feature = "vector"))]
use plain::*;
#[cfg(feature = "vector")]
use quick::*;

/// The count of values A_0 to A_6 that step 4 reads: one for each column of A-hat, one for t1 and one for tr.
pub const KEY_VALUES: usize = L + 2;
/// The bits of a coefficient's number above a place, which name one of a key row's four columns.
pub const RING_COLUMN_BITS: usize = COEFFICIENT_BITS - LOG_PLACES;
/// The bits of a digest coefficient's number above a place, which name one of the 64 columns of `a` or of `b`.
pub const DIGEST_COLUMN_BITS: usize = DIGEST_BITS - LOG_PLACES;
const _: () = assert!(ROWS << RING_COLUMN_BITS == RING_COLUMNS && 2 << DIGEST_COLUMN_BITS == DIGEST_COLUMNS);

/// The weight ws_m of each segment: the whole form's, from A_0 to A_5 and minus Om*, then minus Om* X^6 for tr's nibbles.
pub fn ring_weights(keys: &[F; KEY_VALUES], minus_sum: F) -> Vec<F> {
    let of_keys = [keys[0], keys[1], keys[2], keys[3], keys[4], keys[5], minus_sum];
    let mut weights = primes::ring_weights(Form::Whole, of_keys);
    weights.push(minus_sum.times_power_of_x(K));
    weights
}
/// The weights fw of step 5: column 4 c + h takes phi_m X^k eq(ph, h), where row c is value m at the power X^k.
pub fn column_weights(batch: &[F; KEY_VALUES], point: &[F]) -> Vec<F> {
    let (high, mut weights) = (fq::eq_table(point), Vec::new());
    for c in 0..RING_COLUMNS {
        let (m, k) = value_of_row(c >> RING_COLUMN_BITS);
        weights.push((batch[m] * high[c % (1 << RING_COLUMN_BITS)]).times_power_of_x(k))
    }
    weights
}

/// What steps 4 and 5 read and draw.
pub struct Places {
    /// A_0 to A_6, as the proof claims them.
    keys: [F; KEY_VALUES],
    /// SK, the claimed sum over the keys' matrices.
    matrices: Fp,
    /// phi_0 to phi_6.
    batch: [F; KEY_VALUES],
    /// The point ph, lowest bit first.
    ring: Vec<F>,
    /// The point ph', lowest bit first.
    digest: Vec<Fp>,
    /// cr after the rounds of step 5.
    ring_claim: F,
    /// cr' after the rounds of step 5.
    digest_claim: Fp,
}
/// A claim after some rounds: the factor times the claim before them, plus the rest.
#[derive(Clone, Copy)]
struct Carried<T> {
    factor: T,
    rest: T,
}
impl<T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>> Carried<T> {
    /// The claim after one more round, with the pair m and the challenge x.
    fn after(self, m: [T; 2], x: T) -> Self {
        Self { factor: self.factor * x, rest: after_round(self.rest, m, x) }
    }
    /// The claim after the rounds, given the claim `start` before them.
    fn from(self, start: T) -> T {
        self.factor * start + self.rest
    }
}
/// The points and the carried claims of rounds over both fields.
struct Bound {
    ring: Vec<F>,
    digest: Vec<Fp>,
    ring_claim: Carried<F>,
    digest_claim: Carried<Fp>,
}
impl Bound {
    /// The state before any round, for points of the given lengths.
    fn new(ring: usize, digest: usize) -> Self {
        Self {
            ring: vec![F::ZERO; ring],
            digest: vec![Fp::ZERO; digest],
            ring_claim: Carried { factor: F::ONE, rest: F::ZERO },
            digest_claim: Carried { factor: Fp::ONE, rest: Fp::ZERO },
        }
    }
}
/// Runs rounds over F' alone on the coordinates from `high - 1` down to `low`.
fn digest_rounds(tr: &mut Reader, low: usize, high: usize, b: &mut Bound) -> Res<()> {
    for j in low..high {
        let k = high - 1 - (j - low);
        let m = [tr.read_fp()?, tr.read_fp()?];
        let y = tr.draw_fp();
        b.digest_claim = b.digest_claim.after(m, y);
        b.digest[k] = y
    }
    Ok(())
}
/// Runs rounds over both fields on the coordinates from `count - 1` down to 0.
///
/// A round reads F's pair before F''s pair, and draws over F before F'.
fn both_rounds(tr: &mut Reader, count: usize, b: &mut Bound) -> Res<()> {
    for j in 0..count {
        let k = count - 1 - j;
        let over_f = [tr.read_f()?, tr.read_f()?];
        let over_fp = [tr.read_fp()?, tr.read_fp()?];
        let x = tr.draw_f();
        let y = tr.draw_fp();
        b.ring_claim = b.ring_claim.after(over_f, x);
        b.digest_claim = b.digest_claim.after(over_fp, y);
        b.ring[k] = x;
        b.digest[k] = y
    }
    Ok(())
}
/// Reads A_0 to A_6.
fn read_keys(tr: &mut Reader) -> Res<[F; KEY_VALUES]> {
    let mut keys = [F::ZERO; KEY_VALUES];
    for m in 0..KEY_VALUES {
        keys[m] = tr.read_f()?
    }
    Ok(keys)
}
/// Draws phi_0 to phi_6.
fn draw_batch(tr: &mut Reader) -> [F; KEY_VALUES] {
    let mut batch = [F::ZERO; KEY_VALUES];
    for m in 0..KEY_VALUES {
        batch[m] = tr.draw_f()
    }
    batch
}
/// The sum over m of phi_m A_m.
fn batched(batch: &[F; KEY_VALUES], keys: &[F; KEY_VALUES]) -> F {
    let mut sum = F::ZERO;
    for m in 0..KEY_VALUES {
        sum = sum + batch[m] * keys[m]
    }
    sum
}
/// Reads and draws steps 4 and 5, and forms cr and cr' after the six rounds.
pub fn places(tr: &mut Reader) -> Res<Places> {
    let keys = read_keys(tr)?;
    let matrices = tr.read_fp()?;
    let batch = draw_batch(tr);
    let mut b = Bound::new(RING_COLUMN_BITS, DIGEST_COLUMN_BITS);
    digest_rounds(tr, RING_COLUMN_BITS, DIGEST_COLUMN_BITS, &mut b)?;
    both_rounds(tr, RING_COLUMN_BITS, &mut b)?;
    Ok(Places {
        keys,
        matrices,
        batch,
        ring_claim: b.ring_claim.from(batched(&batch, &keys)),
        digest_claim: b.digest_claim.from(matrices),
        ring: b.ring,
        digest: b.digest,
    })
}
/// What steps 7 and 8 read and draw.
pub struct Folds {
    /// The leaves of tree 0 that step 7 opens; the caller checks them against the root rg.
    pub opened: Opened,
    /// The queries' positions 8,192 k + y in tree 0.
    positions: Vec<u32>,
    /// The point xz on an entry's number, lowest bit first.
    pub ring: Vec<F>,
    /// The point yz on an entry's number, lowest bit first.
    pub digest: Vec<Fp>,
    /// ga, which weighs the queries over F.
    ring_step: F,
    /// ga', which weighs the queries over F'.
    digest_step: Fp,
    /// cr through the rounds of step 8.
    ring_claim: Carried<F>,
    /// cr' through the rounds of step 8.
    digest_claim: Carried<Fp>,
}
/// Draws the positions of the queries.
fn draw_positions(tr: &mut Reader, queries: usize) -> Vec<u32> {
    let mut positions = Vec::new();
    for _ in 0..queries {
        positions.push(super::position(tr.draw()))
    }
    positions
}
/// Reads and draws step 7 from its grinding on, and the rounds of step 8.
pub fn folds(tr: &mut Reader, st: Statement) -> Res<Folds> {
    tr.grind(st.pin.grind_queries)?;
    let positions = draw_positions(tr, st.pin.queries);
    let ring_step = tr.draw_f();
    let digest_step = tr.draw_fp();
    let opened = super::open(tr, (&st.name, &st.root), &positions)?;
    let bits = st.pin.log_entries();
    let mut b = Bound::new(bits, bits);
    both_rounds(tr, bits, &mut b)?;
    Ok(Folds {
        opened,
        positions,
        ring: b.ring,
        digest: b.digest,
        ring_step,
        digest_step,
        ring_claim: b.ring_claim,
        digest_claim: b.digest_claim,
    })
}

/// The low bits of a C2 entry's number, which name the word of a record that the entry's word 7 holds.
pub const LOG_RECORD_WORDS: usize = 4;
const _: () = assert!(1 << LOG_RECORD_WORDS == records::WORDS);
/// The point pq or pp of step 4, on the plane block's rows.
///
/// A row takes the four high bits of a coefficient's number and all but the two high bits of a slot's number.
pub fn row_point<T: Copy>(point: &Point<T>) -> Vec<T> {
    joined(&point.coefficient[4..], &point.slot[..point.slot.len() - 2])
}
/// The weights of step 9, each over F and over F'.
///
/// The claim that step 8 leaves is the first weight times C2's fold at the point, plus the second times the records'.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Weights {
    /// be0 and be0'.
    pub entries: (F, Fp),
    /// be1 and be1'.
    pub records: (F, Fp),
}
/// What step 9 takes from the earlier steps, with no proof word after step 8.
pub struct Sides {
    /// The weight ws_m of each segment.
    pub ring_weights: Vec<F>,
    /// The weight eq(yg, g) of each digit g.
    pub digit_weights: Vec<Fp>,
    /// be0, be0', be1 and be1'.
    pub weights: Weights,
    /// What step 7 adds for the records: cv and cv', times ga^(tq+1) and ga'^(tq+1).
    records: (F, Fp),
}
/// The extension at z of the table with eq(row, y0) at entry 16 y0 and zero at every other entry.
/// The point z has four coordinates more than the row point.
fn at_records<T>(one: T, row: &[T], z: &[T]) -> T
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    let mut product = (one - z[0]) * (one - z[1]) * (one - z[2]) * (one - z[3]);
    for k in 0..row.len() {
        let (a, b) = (row[k], z[LOG_RECORD_WORDS + k]);
        product = product * ((one - a) * (one - b) + a * b)
    }
    product
}
/// The point as an array, if it has eight coordinates.
fn eight(point: &[F]) -> Res<[F; COEFFICIENT_BITS]> {
    need(point.len() == COEFFICIENT_BITS, Check::PointLength)?;
    Ok([point[0], point[1], point[2], point[3], point[4], point[5], point[6], point[7]])
}
/// eq(point, 0).
fn at_zero(point: &[F]) -> F {
    let mut product = F::ONE;
    for k in 0..point.len() {
        product = product * (F::ONE - point[k])
    }
    product
}
/// Step 4 over F: the weight of each segment, the table of Om, and cv.
fn key_side(st: Statement, points: &Rounds, places: &Places) -> Res<(Vec<F>, Transform, F)> {
    let (ring, keys) = (&points.ring, &places.keys);
    let rho = eight(&points.transform)?;
    let xu = eight(&ring.coefficient)?;
    let set = indices::below(&ring.slot, st.indices.len());
    let transform = Transform::new(&rho, &xu);
    let weights = ring_weights(keys, F::ZERO - transform.total());
    // Pub' is the whole form's Pub, from the weights of the six segments y_k, plus X^6 eq(xu, 0) A_6.
    let public = set * total(&weights[L + 1..L + 1 + K]) + (at_zero(&xu) * keys[L + 1]).times_power_of_x(K);
    let offsets = set.scale(Z_OFFSET) * total(&keys[..L]);
    Ok((weights, transform, points.ring_claim + offsets - public))
}
/// eq(point, j) for the slots j from `first` to `end - 1`.
fn slot_weights(point: &[Fp], first: usize, end: usize) -> Vec<Fp> {
    let mut weights = Vec::new();
    for j in first..end {
        weights.push(indices::eq_at(point, j))
    }
    weights
}
/// Step 4 over F': S and cv'.
fn digest_side(st: Statement, points: &Rounds, places: &Places) -> (Fp, Fp) {
    let errors = slot_weights(&points.digest.slot, st.indices.len(), st.slots());
    let base = &st.pin.base;
    (primes::side_value(base, points, places.matrices, &errors), primes::digest_claim(base, points, st.ct))
}
/// The points of the positions, modulo q and modulo p.
fn points_of(positions: &[u32]) -> (Vec<u32>, Vec<u64>) {
    let (mut x, mut y) = (Vec::new(), Vec::new());
    for i in 0..positions.len() {
        let (a, b) = super::points(positions[i]);
        x.push(a);
        y.push(b)
    }
    (x, y)
}
/// The part of `sides` over F: the segments' weights, be0, be1 and the records' term. `x` holds the queries' points.
fn ring_sides(
    st: Statement,
    points: &Rounds,
    places: &Places,
    folds: &Folds,
    x: &[u32],
) -> Res<(Vec<F>, [F; 3])> {
    let (weights, transform, cv) = key_side(st, points, places)?;
    let (z, step) = (&folds.ring, folds.ring_step);
    // Om's index takes six bits from xz and its two high bits from ph.
    let entries = transform.at(&joined(&z[..LOG_PLACES], &places.ring))
        * indices::ring(&points.ring.slot, &z[LOG_PLACES..], st.indices)
        + by_powers(F::ZERO, step, &ring_powers(x, z));
    let last = after_queries(step, x.len());
    let records = last * at_records(F::ONE, &row_point(&points.ring), z);
    Ok((weights, [entries, records, last * cv]))
}
/// The part of `sides` over F': be0', be1' and the records' term. `y` holds the queries' points.
fn digest_sides(st: Statement, points: &Rounds, places: &Places, folds: &Folds, y: &[u64]) -> Res<[Fp; 3]> {
    let (matrix, cv) = digest_side(st, points, places);
    let (z, step) = (&folds.digest, folds.digest_step);
    // Om''s index takes six bits from yz and its six high bits from ph'.
    let in_ring = primes::ring_index(&points.digit, &points.digest.coefficient);
    let entries = shifts_at(&in_ring, points.ring_point, &joined(&z[..LOG_PLACES], &places.digest))
        * indices::digest(&points.digest.slot, &z[LOG_PLACES..], st.indices)
        + by_powers(Fp::ZERO, step, &digest_powers(y, z));
    let last = after_queries(step, y.len());
    let records = last * matrix * at_records(Fp::ONE, &row_point(&points.digest), z);
    Ok([entries, records, last * cv])
}
/// Forms what step 9 needs from steps 4 to 8: the segments' and digits' weights, be0, be1 and the records' terms.
///
/// `run` takes the part over F and the part over F'.
pub fn sides(
    st: Statement,
    points: &Rounds,
    places: &Places,
    folds: &Folds,
    run: &impl Runner,
) -> Res<Sides> {
    let (x, y) = points_of(&folds.positions);
    let ((ring_weights, f), g) =
        both!(run, ring_sides(st, points, places, folds, &x), digest_sides(st, points, places, folds, &y))?;
    Ok(Sides {
        ring_weights,
        digit_weights: fp::eq_table(&points.digit),
        weights: Weights { entries: (f[0], g[0]), records: (f[1], g[1]) },
        records: (f[2], g[2]),
    })
}

/// The power ga^(tq+1) or ga'^(tq+1) of the records' claim, since the queries take the powers 1 to tq.
pub fn after_queries<T: Copy + Mul<Output = T>>(step: T, queries: usize) -> T {
    let mut power = step;
    for _ in 0..queries {
        power = power * step
    }
    power
}
/// The sum over i of step^(i + 1) x_i.
fn by_powers<T>(zero: T, step: T, x: &[T]) -> T
where
    T: Copy + Add<Output = T> + Mul<Output = T>,
{
    let mut sum = zero;
    for j in 0..x.len() {
        sum = (sum + x[x.len() - 1 - j]) * step
    }
    sum
}
/// The extension of Om' at z. Om'(t) sums eq(y, v) Z^(v + t) over v in the digest's ring, evaluated at rho'.
///
/// The sum v + t is formed bit by bit, with one running sum for each value of the carry. A carry out of the top bit
/// gives Z^4096 = -1. Both points have twelve coordinates.
pub fn shifts_at(y: &[Fp], rho: Fp, z: &[Fp]) -> Fp {
    let (mut clear, mut carry, mut square) = (Fp::ONE, Fp::ZERO, rho);
    for k in 0..y.len() {
        let both = y[k] * z[k];
        let one = y[k] + z[k] - both - both;
        let none = Fp::ONE - one - both;
        (clear, carry) = (
            clear * (none + square * one) + carry * square * none,
            clear * both + carry * (one + square * both),
        );
        square = square * square
    }
    clear - carry
}
/// Tells whether the equation of step 9 holds over F.
fn ring_holds(places: &Places, sides: &Sides, folds: &Folds, opened: &[Leaf], rows: F) -> Res<bool> {
    let weights = column_weights(&places.batch, &places.ring);
    let leaves = by_powers(F::ZERO, folds.ring_step, &ring_leaves(opened, &weights));
    // cr after step 7, before the rounds of step 8.
    let claim = places.ring_claim + leaves + sides.records.0;
    Ok(folds.ring_claim.from(claim) == rows)
}
/// Tells whether the equation of step 9 holds over F'.
fn digest_holds(places: &Places, sides: &Sides, folds: &Folds, opened: &[Leaf], rows: Fp) -> Res<bool> {
    let weights = fp::eq_table(&places.digest);
    let leaves = by_powers(Fp::ZERO, folds.digest_step, &digest_leaves(opened, &weights));
    // cr' after step 7, before the rounds of step 8.
    let claim = places.digest_claim + leaves + sides.records.1;
    Ok(folds.digest_claim.from(claim) == rows)
}
/// Makes the two equations of step 9 on cr and cr' after step 8.
///
/// `fold_rows` holds the sums of step 9's rows, Vq_y and Vp_y weighed at xz and yz, which the link gives.
pub fn require(
    places: &Places,
    sides: &Sides,
    folds: &Folds,
    fold_rows: (F, Fp),
    run: &impl Runner,
) -> Res<()> {
    let opened = folds.opened.leaves();
    let (keys, matrices) = both!(
        run,
        ring_holds(places, sides, folds, &opened, fold_rows.0),
        digest_holds(places, sides, folds, &opened, fold_rows.1)
    )?;
    need(keys, Check::FoldsOverF)?;
    need(matrices, Check::FoldsOverFp)
}

#[cfg(test)]
mod tests;
