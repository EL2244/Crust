//! The table rounds of the registered form's product tree, on the table claim of its Bottom.
//! They follow moraine-flat.md, section 5, step 9, as moraine-flat-registered.md, section 3, step 12 runs it.
//! The tree's four sides are those of moraine-flat-registered.md, section 3, step 10.
use super::*;
use engine::boolean::simd::transpose8x8_q;
use flat_verify::registered::link::LOG_NODE_WORDS;
use flat_verify::registered::link::LOG_SIDES;

/// Regroups the leaves of eight nibbles in a row, so that vector `b` holds leaf `b` of each nibble.
#[cfg(feature = "gf192")]
#[inline(always)]
fn by_nibble(leaves: &[E; 32]) -> [E8; 4] {
    let [[a, b, c, d, e, f, ..], [i, j, k, l, m, n, ..]] = [0, 2].map(|half| {
        // SAFETY: the slice holds two elements of three words, and the mask limits the load to those six words.
        let pair =
            |x: usize| unsafe { _mm512_maskz_loadu_epi64(0x3f, leaves[4 * x + half..][..2].as_ptr().cast()) };
        transpose8x8_q(from_fn(pair))
    });
    [[a, b, c], [d, e, f], [i, j, k], [l, m, n]].map(E8)
}
/// Regroups the leaves of eight nibbles in a row, so that vector `b` holds leaf `b` of each nibble.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
fn by_nibble(leaves: &[E; 32]) -> [E8; 4] {
    use engine::boolean::simd::load;
    let [[a, b, c, d, e, f, g, h], [i, j, k, l, m, n, o, p]] = [0, 2].map(|half| {
        // SAFETY: the slice holds two elements of four words, which are the eight words that the load reads.
        let pair = |x: usize| unsafe { load(leaves[4 * x + half..][..2].as_ptr().cast()) };
        transpose8x8_q(from_fn(pair))
    });
    [[a, b, c, d], [e, f, g, h], [i, j, k, l], [m, n, o, p]].map(E8)
}
/// The leaves of the registered form's product tree, each list in the order of a node's words.
/// A node is the run of words at one value of `xh`. Side 0's lists hold a whole node. The others stop after
/// the last word with a leaf that is not 1. All nodes of side 0 share their leaves, as do those of side 2.
pub struct Sides<'a> {
    /// Side 0: the products `H1 H2` of the leaves.
    pub block: &'a [E],
    /// Side 0: the two factors `H1` and `H2`.
    pub factors: [&'a [E]; 2],
    /// Side 1: one list for each node. Its factor `H2` is 1.
    pub folds: Vec<&'a [E]>,
    /// Side 2: the leaves of the records. Its factor `H2` is 1.
    pub records: &'a [E],
}
/// Lists a value for each node of each side, from one value for side 0, one for each node of side 1, one for side 2
/// and one for side 3.
fn by_node<T: Copy>(first: T, folds: &[T], third: T, last: T) -> Vec<T> {
    let all = |x: T| vec![x; folds.len()];
    [&all(first), folds, &all(third), &all(last)].concat()
}
/// Proves the table claim `c` of the registered form's product tree on the leaves of its sides.
/// A side whose nodes share their leaves counts once, since the weights of its nodes add to 1.
/// Returns the point at which the rounds end.
pub fn prove_sides(tr: &mut Writer, c: &TableClaim, leaves: &Sides) -> Vec<E> {
    let ((mut point, weight), one) = (start(c), E8::splat(E::ONE));
    let nodes = leaves.folds.len();
    let weights_above = |point: &[E]| {
        let (node, side) = point.split_at(point.len() - LOG_SIDES);
        (eq_table(node), eq_table(side))
    };
    // The rounds of degree 4 run on each node of side 1, and on one node each of sides 0 and 2.
    let lists = [&[leaves.block], &leaves.folds[..], &[leaves.records]].concat();
    let mut tables = Scratch::new(lists.iter().map(|l| l.len() / 8).sum());
    let (mut runs, mut room) = (vec![], tables.as_chunks_mut::<4>().0);
    for list in &lists {
        runs.push(room.split_off_mut(..list.len() / 32).expect("room for each list"))
    }
    let fill = |(run, list): (&mut &mut [[E8; 4]], &&[E])| {
        for (h, leaves) in run.iter_mut().zip(list.as_chunks().0) {
            *h = by_nibble(leaves);
            for b in 0..4 {
                h[b] = mul(h[b], weight[b]).add(one)
            }
        }
    };
    runs.par_iter_mut().zip(&lists).for_each(fill);
    let (bits, rest) = (LOG_NODE_WORDS + 4, weight.map(|w| w.add(one)));
    let (node, side) = weights_above(&point[bits..]);
    let outer = node.iter().map(|w| *w * side[1]);
    let outer: Vec<E> = [side[0]].into_iter().chain(outer).chain([side[2]]).collect();
    let left = bind(tr, runs, &outer, rest, &mut point[..bits], 3);
    let mut left = by_node(left[0], &left[1..=nodes], left[nodes + 1], rest);
    let end = bind_all(tr, &mut left, rest, &mut point[bits - 3..]);
    join_leaves(tr, c, end, &mut point);
    // Side 1's terms are linear in its leaves, so the rounds within a node run on the weighted sum of its nodes.
    let (bits, used) = (LOG_NODE_WORDS + 6, leaves.folds[0].len() / 8);
    let (node, side) = weights_above(&point[bits..]);
    let eight = |list: &[E], v: usize| E8::load_aos(&list[8 * v..][..8]);
    let mean = |v: usize| {
        let mut sum = Acc::new();
        for (list, w) in leaves.folds.iter().zip(&node) {
            sum.add(eight(list, v), E8::splat(*w))
        }
        [sum.reduce(), one]
    };
    let [first, second] = leaves.factors;
    let both = |v: usize| [eight(first, v), eight(second, v)];
    let alone = |v: usize| [eight(leaves.records, v), one];
    let mut runs: [Vec<_>; 3] = [
        (0..first.len() / 8).map(both).collect(),
        (0..used).into_par_iter().map(mean).collect(),
        (0..leaves.records.len() / 8).map(alone).collect(),
    ];
    let runs = runs.iter_mut().map(|run| &mut run[..]).collect();
    let left = bind(tr, runs, &side[..3], [one; 2], &mut point[..bits], 0);
    let w = weights(&point[..bits], used);
    let value = |list: &&[E]| {
        let mut sum = Acc::new();
        for (v, w) in w.iter().enumerate() {
            sum.add(eight(list, v).add(one), *w)
        }
        sum.reduce().hsum() + E::ONE
    };
    let folds: Vec<E> = leaves.folds.par_iter().map(value).collect();
    let at = |side: usize, factor: usize| left[side][factor].to_array()[0];
    let first = by_node(at(0, 0), &folds, at(2, 0), E::ONE);
    let second = by_node(at(0, 1), &vec![E::ONE; nodes], E::ONE, E::ONE);
    let both = |v: usize| [eight(&first, v), eight(&second, v)];
    let mut last: Vec<_> = (0..nodes / 2).map(both).collect();
    last.resize(last.len().max(2), [one; 2]);
    bind_all(tr, &mut last, [one; 2], &mut point[bits..]);
    point
}

/// Runs the first table rounds for one table whose second factor is 1, as in the tree of powers.
/// They end with the four leaves of a nibble and the draw that joins them, since the verifier computes the rest itself.
/// `leaves` holds the table in the order of its nibbles, four leaves a nibble. Returns the point at that draw.
pub fn prove_one(tr: &mut Writer, c: &TableClaim, leaves: &[E]) -> Vec<E> {
    let ((mut point, weight), one) = (start(c), E8::splat(E::ONE));
    let weigh = |leaves: &[E; 32]| {
        let mut h = by_nibble(leaves);
        for b in 0..4 {
            h[b] = mul(h[b], weight[b]).add(one)
        }
        h
    };
    let mut run: Vec<[E8; 4]> = leaves.as_chunks().0.iter().map(weigh).collect();
    let end = bind_all(tr, &mut run, weight.map(|w| w.add(one)), &mut point);
    join_leaves(tr, c, end, &mut point);
    point
}
