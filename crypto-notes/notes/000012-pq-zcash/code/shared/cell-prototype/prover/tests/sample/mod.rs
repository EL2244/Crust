//! A small region for tests.
use prover::{circuit::*, field::*, hash::*, product::*, region::*};
use std::sync::Arc;

/// Bit rows with masks, rotations and adders; with lane, also rows g^a g^b = g^c on 3-bit digits, where c = a + b.
pub fn sample(s: &Shape, lane: bool) -> Arc<Region> {
    let mut r = Region::new(); let w0 = r.io.len() as u32;
    for i in 0..16 * 13 { r.word(i % 32 < 16); }
    let mut last = w0;
    for round in 0..3 { for c in 0..13 { let a = w0 + 16 * c;
        last = r.seg(round, |r| { let m = prg(&[round as u64, 0, 0, 0], 0, 64);
            let t: Vec<N> = (0..16).map(|i| r.sum((0..4).map(|j| (a + (i + j) as u32 % 16, m[4 * i + j], (i * j) as u8)).collect())).collect();
            let o = r.add(&t[..8], &t[8..]); let p = r.leaf(last, !0, 5); r.and(p, t[3], t[9]); o }); } }
    if lane { let mut x = Xl::new(); let g = prover::product_rows::prim(3);
        let t = x.table(&[F::ONE, g]); let (t2, t4) = (x.table(&[F::ONE, g * g]), x.table(&[F::ONE, g * g * g * g]));
        let one = x.one(); let k: Vec<u32> = [t, t2, t4].iter().map(|t| x.class(1, (0..64).map(|l| (0, l, *t)).collect())).collect();
        for q in 0..5u32 { let (a, b) = (w0 + 32 * q, w0 + 32 * q + 2);
            let (u, v): (Vec<N>, Vec<N>) = ([r.id(a), r.id(a + 1), 0].to_vec(), [r.id(b), r.id(b + 1), 0].to_vec()); let o = r.add(&u, &v);
            let d = |w: u32, i: usize| Leaf::D(k[i], [[w + i as u32, 0]; 4]); let mut row = [[Leaf::Z; 9]; 10];
            for j in 0..10 { row[j][8] = one; }
            row[0] = [d(a, 0), d(a, 1), d(b, 0), d(b, 1), one, one, one, one, Leaf::Z]; row[1] = [d(o, 0), d(o, 1), d(o, 2), one, one, one, one, one, Leaf::Z];
            x.rows.push(row); }
        r.x = Some(x); }
    r.place(s); Arc::new(r)
}
pub fn words(r: &Region, x: u64) -> Vec<u64> { let mut w = prg(&[x; 4], 0, r.io.len()); w[0] = !0; w }
