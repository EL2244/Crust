//! The table rounds of the whole and half forms, whose verifier holds the keys.
//! This is the prover's side of moraine-flat.md, section 5, step 9, and section 7, step 9.
use super::*;
use crate::link::BLOCKS;
use flat_verify::link::Shape;

/// Runs the rounds over entries and blocks, and returns the tables' values at the bound point.
fn entries_and_blocks<const A: usize>(
    tr: &mut Writer,
    shape: Shape,
    tables: &mut [[E8; A]],
    rest: [E8; A],
    point: &mut [E],
) -> [E; A] {
    let bits = 4 + shape.high();
    let runs = tables.chunks_mut(2 * shape.groups()).collect();
    let outer = eq_table(&point[bits..]);
    let mut left = bind(tr, runs, &outer, rest, &mut point[..bits], 3);
    bind_all(tr, &mut left, rest, &mut point[bits - 3..])
}

/// Proves the table claim that Bottom leaves in step 9 of the flat forms.
///
/// `leaves` holds the products of the factors, four planes side by side.
/// Each of `factors` holds one run of vectors a plane.
/// With a digest, further rounds reduce the product to the two factors at one point.
pub fn prove(
    tr: &mut Writer,
    shape: Shape,
    c: &TableClaim,
    mut leaves: Scratch,
    factors: &mut [Scratch; 2],
    digested: bool,
) {
    tr.draw_map();
    let ((mut point, weight), one) = (start(c), E8::splat(E::ONE));
    let tables = leaves.as_chunks_mut::<4>().0;
    let weigh = |h: &mut [E8; 4]| {
        for b in 0..4 {
            h[b] = mul(h[b], weight[b]).add(one)
        }
    };
    tables.par_iter_mut().with_min_len(64).for_each(weigh);
    let end = entries_and_blocks(tr, shape, tables, weight.map(|w| w.add(one)), &mut point);
    join_leaves(tr, c, end, &mut point);
    if !digested {
        return;
    }
    tr.draw_map();
    // The first two rounds bind the plane within a block.
    let (vectors, bits) = (2 * shape.groups(), 6 + shape.high());
    let (w, outer) = (weights(&point[2..bits], vectors), eq_table(&point[bits..]));
    let upper = E8::splat(point[1]);
    let [ring, digest] = factors;
    let first = |((a, b), scale): ((&[E8], &[E8]), &E)| {
        let mut sums = [Acc::new(); 5];
        for (v, w) in w.iter().enumerate() {
            let at = |plane: usize| [a[plane * vectors + v], b[plane * vectors + v]];
            let high = mul(*w, upper);
            add(&mut sums, &at(0), &at(1), w.add(high));
            add(&mut sums, &at(2), &at(3), high)
        }
        total(sums, *scale)
    };
    let blocks = ring.par_chunks(4 * vectors).zip(digest.par_chunks(4 * vectors));
    let sums: Vec<_> = blocks.zip(&outer).map(first).collect();
    point[0] = send::<2>(tr, &sums);
    let r = E8::splat(point[0]);
    // The second round folds planes 0 and 2 with their neighbours and moves the halves to the front.
    let next = |((a, b), scale): ((&mut [E8], &mut [E8]), &E)| {
        let mut sums = [Acc::new(); 5];
        for (v, w) in w.iter().enumerate() {
            let at = |t: &[E8], plane: usize| fold(t[plane * vectors + v], t[(plane + 1) * vectors + v], r);
            let (low, high) = ([at(a, 0), at(b, 0)], [at(a, 2), at(b, 2)]);
            add(&mut sums, &low, &high, *w);
            (a[v], b[v], a[vectors + v], b[vectors + v]) = (low[0], low[1], high[0], high[1])
        }
        total(sums, *scale)
    };
    let blocks = ring.par_chunks_mut(4 * vectors).zip(digest.par_chunks_mut(4 * vectors));
    let sums: Vec<_> = blocks.zip(&outer).map(next).collect();
    let r = E8::splat(send::<2>(tr, &sums));
    // The leaves' storage is reused for the two factors, one pair of values an entry.
    let tables = &mut leaves.as_chunks_mut::<2>().0[..BLOCKS * vectors];
    let blocks = ring.par_chunks(4 * vectors).zip(digest.par_chunks(4 * vectors));
    tables.par_chunks_mut(vectors).zip(blocks).for_each(|(out, (a, b))| {
        for (v, o) in out.iter_mut().enumerate() {
            *o = [fold(a[v], a[vectors + v], r), fold(b[v], b[vectors + v], r)]
        }
    });
    entries_and_blocks(tr, shape, tables, [one; 2], &mut point[2..]);
}
