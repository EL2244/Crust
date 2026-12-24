//! The product trees of the flat forms: Dense and Bottom of aggregate-inner-proof.md, section 1. With gf128
//! alone, each layer and Bottom's split first map the claim by a fresh coin (moraine-flat.md, section 7).
use crate::Check;
use crate::Res;
use crate::e::E;
use crate::e::mle;
use crate::joined;
use crate::need;
use crate::rounds::eq_diff;
use crate::rounds::eq_round;
use crate::rounds::plains;
use crate::transcript::Reader;
use alloc::vec::Vec;

/// A claim on one level of the product trees, with one tree for each row index.
pub struct Level {
    /// The point on the row index.
    pub row: Vec<E>,
    /// The point on the position within a tree, lowest coordinate first.
    pub position: Vec<E>,
    /// The claimed value of the level's extension at the point.
    pub value: E,
}

/// The product of the values.
pub(super) fn product(values: &[E]) -> E {
    let mut x = E::ONE;
    for i in 0..values.len() {
        x *= values[i]
    }
    x
}
/// Runs EqR of degree `A` over the coordinates of the point, from 0 up.
pub(super) fn eq_rounds<const A: usize>(tr: &mut Reader, point: &mut [E], claim: &mut E) -> Res<()> {
    for k in 0..point.len() {
        point[k] = eq_round::<A>(tr, point[k], claim)?
    }
    Ok(())
}
/// Runs EqR of degree `A` over the coordinates below `high`, from the top down to `low`.
fn falling<const A: usize>(
    tr: &mut Reader,
    point: &mut [E],
    low: usize,
    high: usize,
    claim: &mut E,
) -> Res<()> {
    for j in 0..high - low {
        let k = high - 1 - j;
        point[k] = eq_round::<A>(tr, point[k], claim)?
    }
    Ok(())
}

/// Runs one layer of arity `A`, 2 or 4: maps the claim, runs its rounds, reads the children as whole elements, checks
/// their product and joins them at fresh challenges, which go to the front of the position.
fn layer<const A: usize>(tr: &mut Reader, c: Level) -> Res<Level> {
    let Level { mut row, mut position, value } = c;
    let map = tr.draw_map();
    let mut claim = map.of(value);
    // Dense fixes this order: the row from its top coordinate down to 3, the position from 0 up, then row 2, 1, 0.
    let rows = row.len();
    falling::<A>(tr, &mut row, 3, rows, &mut claim)?;
    eq_rounds::<A>(tr, &mut position, &mut claim)?;
    falling::<A>(tr, &mut row, 0, 3, &mut claim)?;
    let children: [E; A] = tr.read_whole()?;
    let join = tr.draw_es(A / 2);
    need(map.of(product(&children)) == claim, Check::Layer)?;
    Ok(Level { row, position: joined(&join, &position), value: mle(&children, &join) })
}
/// Runs `count` layers of arity 4.
fn fours(tr: &mut Reader, count: usize, mut c: Level) -> Res<Level> {
    for _ in 0..count {
        c = layer::<4>(tr, c)?
    }
    Ok(c)
}

/// Dense: takes a claim on the roots down `height` levels, with layers of arity 2 first if `height` is odd, then 4.
///
/// The row point must have at least three coordinates.
pub fn dense(tr: &mut Reader, height: usize, c: Level) -> Res<Level> {
    let c = if height % 2 == 1 { layer::<2>(tr, c)? } else { c };
    fours(tr, height / 2, c)
}

/// Bottom's bit claim: the sum of `eq(row, i) eq(word, j) eq(bit, l)` times bit `l` of word `j` in row `i`.
#[derive(Clone, Debug)]
pub struct Bits {
    /// The point on the row index.
    pub row: Vec<E>,
    /// The point on the word index.
    pub word: Vec<E>,
    /// The point on the bit within a word, six coordinates.
    pub bit: Vec<E>,
    /// The claimed value.
    pub value: E,
}

/// Bottom's table claim on the leaves `H`.
///
/// The value is the sum over nibbles `x` of `eq(first, x) eq(second, x)` times the product over `b < 4`
/// of `1 + weight_b H(4 x + b)`.
pub struct Leaves {
    /// The weights `rb` of the four bits of a nibble.
    pub weight: [E; 4],
    /// The point `tp`, which is the position of the claim that Bottom took.
    pub first: Vec<E>,
    /// The point `rt`, the nibble coordinates followed by the word coordinates.
    pub second: Vec<E>,
    /// The claimed value `dv`.
    pub value: E,
}

/// Runs EqDiff over the coordinates of the point, from 0 up.
fn diff_rounds(tr: &mut Reader, point: &mut [E], claim: &mut E) -> Res<()> {
    for k in 0..point.len() {
        point[k] = eq_diff(tr, point[k], claim)?
    }
    Ok(())
}
/// The point of step 3 in its order: row from 3 up, word from 2 up, the nibble, word 0 and 1, then row 0 to 2.
fn in_order(row: &[E], nibble: &[E], word: &[E]) -> Vec<E> {
    let mut p = joined(&row[3..], &word[2..]);
    p.extend_from_slice(nibble);
    p.extend_from_slice(&word[..2]);
    p.extend_from_slice(&row[..3]);
    p
}
/// Steps 3 to 6 of Bottom: the two layers on the bits, from the claim at the point `p` over `rows` row coordinates.
fn on_bits(tr: &mut Reader, rows: usize, mut p: Vec<E>, mut claim: E, weight: [E; 4]) -> Res<Bits> {
    diff_rounds(tr, &mut p, &mut claim)?;
    let [a, b] = tr.read_es()?;
    let y = tr.draw_e();
    need(a * b == claim, Check::UpperLayer)?;
    let mut claim = a + y * (a + b);
    diff_rounds(tr, &mut p, &mut claim)?;
    let x: [E; 4] = tr.read_es()?;
    let low = (weight[0].plus_one() + weight[0] * x[0]) * (weight[1].plus_one() + weight[1] * x[1]);
    let high = (weight[2].plus_one() + weight[2] * x[2]) * (weight[3].plus_one() + weight[3] * x[3]);
    need(y * (low + high) == claim + low, Check::LowerLayer)?;
    let join = tr.draw_es(2);
    // With g = nr - 3 and m = nr + w - 5, the slices of p follow step 6 of Bottom.
    let (g, m) = (rows - 3, p.len() - 9);
    Ok(Bits {
        row: joined(&p[m + 6..], &p[..g]),
        word: joined(&p[m + 4..m + 6], &p[g..m]),
        bit: joined(&join, &p[m..m + 4]),
        value: mle(&x, &join),
    })
}
/// Bottom: reduces a claim on the nibbles to a bit claim on the data and a table claim on the leaves.
///
/// The claim's position has four nibble coordinates, then at least two word coordinates.
pub fn bot(tr: &mut Reader, c: Level) -> Res<(Bits, Leaves)> {
    let w = c.position.len() - 4;
    let map = tr.draw_map();
    let mut claim = map.of(c.value.plus_one());
    let r = plains(tr, w + 8, &mut claim)?;
    let weight = [r[0], r[1], r[2], r[3]];
    let nibble = [r[w + 5], r[w + 6], r[w + 7], r[4]];
    // The table's value is read whole and the data's in the challenge field; the map ties their product to the claim.
    let [table] = tr.read_whole()?;
    let data = tr.read_e()?;
    need(map.of(table * data) == claim, Check::Split)?;
    let ones = r[0].plus_one() * r[1].plus_one() * (r[2].plus_one() * r[3].plus_one());
    let p = in_order(&c.row, &nibble, &r[5..w + 5]);
    let bits = on_bits(tr, c.row.len(), p, data + ones, weight)?;
    let second = joined(&nibble, &r[5..w + 5]);
    Ok((bits, Leaves { weight, first: c.position, second, value: table }))
}
