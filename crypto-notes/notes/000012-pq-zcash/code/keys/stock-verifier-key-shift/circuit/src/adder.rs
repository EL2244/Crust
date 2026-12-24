//! Rel with adders and fused NTT butterflies, on the helpers of signature-rows/mldsa/src/butterfly.rs.
#![allow(dead_code)]
include!(concat!(env!("OUT_DIR"), "/butterfly.rs"));
use crate::planes::{self, B, LOW};

impl Ring {
    /// NTT(2^13 t1 + e) = A NTT(r) + NTT(t), slot by slot. `a` is the transformed matrix and `nd` the digit size of its
    /// tables.
    pub fn shift(r: &mut Region, a: &[Vec<P>], nd: usize) -> Ring {
        let (k, l) = (a.len(), a[0].len());
        let mut s = Ring { zb: B, ..Default::default() };
        let four = |s: &mut Ring, r: &mut Region, n: u8, f: fn(&mut Region) -> u32| {
            let g = s.grp.len() as u32;
            for _ in 0..4 {
                let w = f(r);
                s.grp.push((w, n));
            }
            g
        };
        let mut rh = vec![];
        for _ in 0..l {
            let g = four(&mut s, r, 13, planes::shift);
            s.z.push(g);
            let e = s.poly(g, 13, 1, B, 0, 2 * B - 1);
            rh.push(s.layers(r, e, 0, 0, false));
        }
        // Empty groups stand in for the challenge and the commitment, which `fill` expects.
        s.c = four(&mut s, r, 0, |_| 0);
        s.w1 = vec![s.c; k];
        let id: Vec<Vec<usize>> = (0..4).map(|u| (0..64).map(|p| ix(3, 64 * u + p)).collect()).collect();
        let at = |e: &E64, u: usize| -> E64 { id[u].iter().map(|i| e[*i]).collect() };
        let groups: Vec<Vec<u32>> = (0..4).map(|u| rh.iter().map(|z| z[id[u][0]].g).collect()).collect();
        let digits: Vec<Vec<Dig>> = (0..4)
            .map(|u| r.seg(51, |r| s.digs(r, (0..23 * l).map(|j| (at(&rh[j % l], u), j / l)).collect(), nd)))
            .collect();
        for i in 0..k {
            let g = four(&mut s, r, 23, planes::shifted_key);
            s.x.push(g);
            let e = s.poly(g, 23, 1, LOW, 4095, 4094 + Q);
            let e = s.layers(r, e, 0, 0, true);
            let kg = s.grp.len() as u32;
            for _ in 0..4 {
                s.group(r, 23, true);
            }
            s.key.push(kg);
            for u in 0..4 {
                r.begin(53);
                // The last layer is left open as (x, t); each value carries a sign x.s, which the other terms take on.
                let (x, mut t) = (at(&e, u & 2), at(&e, u | 1));
                if u & 1 == 1 {
                    t = t.iter().map(|e| e.not()).collect();
                }
                let mut h = Heap::new();
                s.lin(r, &mut h, &x, 0);
                s.lin(r, &mut h, &t, 0);
                let col = |e: &El| groups[u].iter().position(|g| *g == e.g).unwrap();
                s.cmul(r, &mut h, &digits[u], |e, p| (Q - x[p].s) * a[i][col(e)][id[u][p]] % Q, 0);
                let key = &s.poly(kg, 23, 1, 0, 0, M)[64 * u..64 * u + 64];
                let key: E64 = (0..64).map(|p| if x[p].s == 1 { key[p].not() } else { key[p] }).collect();
                assert!((0..64).all(|p| key[p].s + x[p].s == Q));
                s.lin(r, &mut h, &key, 0);
                s.fin(r, h, Out::Zero(vec![]), &[0; 64]);
                r.end();
            }
        }
        s
    }

    /// The words of NTT(t) and of t1, in the order in which they are hashed.
    pub fn hashed(&self) -> (Vec<u32>, Vec<u32>) {
        let w = |g: &[u32], lo, hi| {
            g.iter().flat_map(|g| (0..4).flat_map(move |u| self.first(g + u) + lo..self.first(g + u) + hi)).collect()
        };
        (w(&self.key, 0, 23), w(&self.x, 13, 23))
    }

    /// `u` holds 2^13 t1 + e, and `key` holds NTT(t) in slot order.
    pub fn fill_shift(&self, w: &mut [u64], r: &[P], u: &[P], key: &[P]) {
        let n: Vec<P> = u.iter().map(|p| p.iter().map(|x| x + LOW - 4095 - H).collect()).collect();
        self.fill(w, r, &vec![0; 256], &n, key)
    }
}
