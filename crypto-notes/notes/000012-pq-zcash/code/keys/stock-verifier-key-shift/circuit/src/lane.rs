//! Rel on the product lane, on the helpers of blake3-proof/prover/src/product_rows.rs.
#![allow(dead_code)]
include!(concat!(env!("OUT_DIR"), "/product_rows.rs"));
use crate::planes::{self, B, LOW};

impl Gen {
    /// A NTT(r) + NTT(t) - NTT(2^13 t1 + e) is a multiple of q in each slot. `a` is in slot order.
    /// Returns the generator and the words of t1.
    pub fn shift(mut r: Region, a: &[Vec<P>]) -> (Gen, Vec<u32>) {
        let (k, l) = (a.len(), a[0].len());
        assert!((k, l) == (8, 7));
        let rs: Vec<[u32; 4]> = (0..l).map(|_| std::array::from_fn(|_| planes::shift(&mut r))).collect();
        let us: Vec<[u32; 4]> = (0..k).map(|_| std::array::from_fn(|_| planes::shifted_key(&mut r))).collect();
        let powers = |g: F, n: usize| -> Vec<F> {
            (0..n)
                .flat_map(|i| std::iter::successors(Some(F::ONE), move |s| Some(*s * g.frob(8 * i))).take(256))
                .collect()
        };
        let g = prim(3);
        let mut pf = powers(g, 16);
        pf.push(fpow(g, &[0, 0, !0]));
        let pt = [pf, powers(prim(1), 8)];
        let (e, tid, vars, st) = (vec![], HashMap::new(), vec![], vec![]);
        let mut s =
            Gen { r, x: Xl::new(), e, tid, pt, vars, st, nb: 0, z: vec![], ev: vec![], key: vec![], hashed: vec![] };
        let mut rh = vec![];
        for p in &rs {
            let v = s.wrap(*p, 13, 5, B);
            s.z.push(v.clone());
            rh.push(s.ntt(vec![(v, 1)], false).0.unwrap());
        }
        // The rows of A NTT(r), four at a time in one exponent, as in Gen::new. A constant makes up for the negated
        // terms.
        let mut ar: Vec<V> = vec![];
        for i0 in [0, 4] {
            let mut rows = vec![];
            for u in 0..4 {
                let mut row = Row::default();
                for j in 0..l {
                    let co = |p| std::array::from_fn(|i| a[i0 + i][j][64 * u + p] + Q);
                    s.put(
                        &mut row,
                        j / 4,
                        &rh[j],
                        0..10,
                        &|p| 64 * u + p,
                        &co,
                        true,
                        if j == 0 { 30 * Q } else { 0 },
                        false,
                    );
                }
                rows.push(row);
            }
            let n = wd(rows.iter().map(|r| s.tight(r)).max().unwrap());
            let y: Vec<V> = (0..4).map(|_| s.var(n, 10, false, 0)).collect();
            for (u, mut row) in rows.into_iter().enumerate() {
                let link = s.words(192);
                row.l[1].push(Leaf::Fw(link));
                s.end(row, vec![], false, Out::Link(link, false), false);
                let mut row = Row::default();
                row.l[0].push(Leaf::Fw(link));
                for i in 0..4 {
                    s.put(
                        &mut row,
                        1,
                        &y[i],
                        0..10,
                        &|p| 64 * u + p,
                        &|_| std::array::from_fn(|x| (x == i) as i64),
                        false,
                        0,
                        false,
                    );
                }
                s.end(
                    row,
                    vec![],
                    true,
                    Out::Var(y.iter().map(|y| (y.id, (64 * u..64 * u + 64).collect())).collect()),
                    false,
                );
            }
            ar.extend(y);
        }
        for i in 0..k {
            let v = s.wrap(us[i], 23, 8, LOW);
            s.ev.push(v.clone());
            let uh = s.ntt(vec![(v, 1)], false).0.unwrap();
            let key = s.var(23, 8, true, 0);
            s.hashed.push(key.d[0].2[0][0]);
            // The 28 table values are each below q, so the quotient has five bits.
            let quo = s.var(5, 2, false, 0);
            for u in 0..4 {
                let (at, mut row) = (|p| 64 * u + p, Row::default());
                s.put(&mut row, 0, &ar[i], 0..10, &at, &|_| [1, 0, 0, 0], true, 0, true);
                s.put(&mut row, 0, &key, 0..8, &at, &|_| [1, 0, 0, 0], true, 0, true);
                s.put(&mut row, 0, &uh, 0..10, &at, &|_| [-1, 0, 0, 0], true, 0, true);
                s.put(&mut row, 1, &quo, 0..2, &at, &|_| [Q, 0, 0, 0], false, 0, true);
                s.end(row, vec![], false, Out::Quo(quo.id, u), true);
            }
            s.key.push(vec![(key, 0)]);
        }
        let c = s.x.cls.clone();
        s.r.x = Some(std::mem::take(&mut s.x));
        s.x.cls = c;
        (s, us.iter().flatten().flat_map(|w| w + 13..w + 23).collect())
    }
}
