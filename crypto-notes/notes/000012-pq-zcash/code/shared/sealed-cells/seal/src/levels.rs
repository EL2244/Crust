//! The checker of the commitment: decoding pins, the switch, the levels and the tail (Lemmas B1 to B4, Z and N).
use crate::batch::Switch;
use crate::field::*;
use crate::format::*;
use crate::layers::{byte, NU};
use crate::layout::*;
use crate::oracle::*;
use base::need;
use std::sync::OnceLock;

/// The basis e_0..e_31 of GF(2^32) in which symbols are written.
fn basis() -> &'static [K; 32] {
    static B: OnceLock<[K; 32]> = OnceLock::new();
    B.get_or_init(|| {
        let c = cantor();
        std::array::from_fn(|i| {
            c[i & 7] * if i & 8 > 0 { c[8] } else { K::ONE } * if i & 16 > 0 { c[16] } else { K::ONE }
        })
    })
}
/// The element with coordinate byte b at place j: e_(8 (j mod 4) + bit) x^(j / 4).
fn place(j: usize, b: u8) -> K {
    static T: OnceLock<Vec<K>> = OnceLock::new();
    T.get_or_init(|| {
        (0..16 * 256)
            .map(|i| {
                (0..8).filter(|k| i >> k & 1 == 1).map(|k| basis()[8 * (i / 256 % 4) + k]).sum::<K>()
                    * K(1 << (i / 1024))
            })
            .collect()
    })[256 * j + b as usize]
}
/// The entries of a column. Level 0 has 128 symbols, in groups of eight by byte planes; columns of 16 elements are in byte planes too.
fn entries(l: usize, c: &[u8]) -> Vec<K> {
    if l == 0 {
        (0..128).map(|k| (0..4).map(|p| place(p, c[32 * (k / 8) + 8 * p + k % 8])).sum()).collect()
    } else if c.len() == 256 {
        (0..16).map(|k| (0..16).map(|i| place(i % 4 * 4 + i / 4, c[64 * (i / 4) + 4 * k + i % 4])).sum()).collect()
    } else {
        c.chunks(16).map(|b| K(u128::from_le_bytes(b.try_into().unwrap()))).collect()
    }
}

/// A level's roots, pins, their running values and slopes.
#[derive(Default)]
pub struct Commitment {
    roots: Vec<Hash>,
    pins: Vec<Vec<K>>,
    values: Vec<K>,
    slopes: Vec<K>,
}
/// first: the number of variables that earlier levels fold.
pub fn commitment(t: &mut Reader, p: &Levels, l: usize, first: usize) -> Commitment {
    let v = &p.lv[l];
    let mut roots = vec![[0; 32]; v.roots()];
    for r in &mut roots {
        t.message(r);
    }
    if v.pins == 0 {
        return Commitment { roots, ..Default::default() };
    }
    let n = p.vars - first;
    let pins = t
        .draw(Some(v.grind_f), v.pins * n)
        .chunks(n)
        .enumerate()
        .map(|(i, c)| {
            let mut e = [&vec![K::ZERO; first], c].concat();
            if l == 0 {
                (e[15], e[16]) = (point(i as u64), point(i as u64 >> 1));
            } // coded pins: (w, w^2 + w)
            e
        })
        .collect();
    Commitment { roots, pins, values: t.read(v.pins), slopes: t.read(v.pins) }
}

/// Reads each queried column and each missing node once; returns the columns' entries by position.
fn open(t: &mut Reader, v: &Level, l: usize, roots: &[Hash], at: &[u64]) -> Option<Vec<(u64, Vec<K>)>> {
    let mut pos = at.to_vec();
    pos.sort();
    pos.dedup();
    let cols: Vec<&[u8]> = pos.iter().map(|_| t.raw(v.column_bytes(l))).collect();
    let mut nodes: Vec<(u64, Hash)> = pos.iter().zip(&cols).map(|(x, c)| (*x, t.g.column(l, *x, c))).collect();
    for h in 1..=v.height() {
        let (mut up, mut i) = (vec![], 0);
        while i < nodes.len() {
            let (x, a) = nodes[i];
            let b = if nodes.get(i + 1).is_some_and(|n| n.0 == x ^ 1) {
                i += 1;
                nodes[i].1
            } else {
                t.raw(32).try_into().unwrap()
            };
            up.push((x >> 1, if x & 1 == 0 { t.g.node(l, h, x >> 1, &a, &b) } else { t.g.node(l, h, x >> 1, &b, &a) }));
            i += 1;
        }
        nodes = up;
    }
    need("seal.paths", nodes.iter().all(|n| roots[n.0 as usize] == n.1))
        .then(|| pos.into_iter().zip(cols.iter().map(|c| entries(l, c))).collect())
}

/// The extension of Phi(w) at the point r (Lemma Z).
fn weight_term(sw: &Switch, lay: &Layout, sigma: &[K], r: &[K]) -> K {
    let (g, rs) = (lay.g, &r[6..]);
    let inst: Vec<K> = [1, 2, 3, 0, 4, 5, 6, 7, 8].iter().map(|i| rs[*i]).collect();
    let (e4, e128, quarter) = (eq_low(&inst[..2]), eq_low(&inst[2..]), &rs[9 + g..11 + g]);
    let (eq, tiles) = (eq_low(quarter), eq_prefix(&rs[11 + g..], lay.units().div_ceil(4)));
    let conj = |v: &[K], e: &[K]| -> Vec<K> {
        let mut v = v.to_vec();
        (0..32)
            .map(|_| {
                let s = dot(&v, e);
                for x in &mut v {
                    *x = x.sq();
                }
                s
            })
            .collect()
    };
    let conj_eq = |a: &mut [K], v: &[K], e: &[K]| {
        for (x, y) in v.iter().zip(e) {
            let mut x = *x;
            for a in a.iter_mut() {
                *a *= x + *y + K::ONE;
                x = x.sq();
            }
        }
    };
    let mut sum = vec![K::ZERO; 32];
    for (nu, w) in &sw.weights {
        let mut a = conj(&[*nu], &[K::ONE]);
        let mut times = |b: Vec<K>| {
            for (a, b) in a.iter_mut().zip(b) {
                *a *= b;
            }
        };
        match &w.top {
            Top::Tiles(u, _) => times(conj(u, &tiles)),
            Top::List(u) => times(conj(
                &u.iter().map(|x| x.1).collect::<Vec<_>>(),
                &u.iter().map(|x| tiles[x.0 / 4] * eq[x.0 % 4]).collect::<Vec<_>>(),
            )),
        }
        if let Inner::Packed(om) = &w.inner {
            times(conj(om, &e128));
            times(conj(&NU.map(byte), &e4));
        }
        if let Inner::Eq(p) = &w.inner {
            conj_eq(&mut a, p, &inst);
        }
        if let Top::Tiles(_, q) = &w.top {
            conj_eq(&mut a, &[q[1], q[0]], quarter);
        }
        conj_eq(&mut a, &w.low.iter().rev().copied().collect::<Vec<_>>(), &rs[9..9 + g]);
        for (s, a) in sum.iter_mut().zip(a) {
            *s += a;
        }
    }
    conj_eq(&mut sum, &sw.xi, r);
    dot(&sum, sigma)
}

pub fn check(t: &mut Reader, p: &Levels, lay: &Layout, first: Commitment, sw: &Switch) -> bool {
    let sigma = t.draw(Some(0), 32);
    let mut s = sw.sums.clone();
    let mut v = K::ZERO;
    for x in &sigma {
        v += *x * dot(&s, basis());
        for y in &mut s {
            *y = y.sq();
        }
    }
    let (mut com, mut r, mut tail) = (first, vec![], vec![]);
    let mut points: Vec<(usize, Vec<(u64, K)>, Vec<(Vec<K>, K)>)> = vec![];
    for (l, lv) in p.lv.iter().enumerate() {
        for i in 0..lv.rounds {
            let m = t.read(2);
            if i > 0 {
                com.slopes = t.read(lv.pins);
            }
            let z = t.coin(lv.grind_f);
            for j in 0..lv.pins {
                com.values[j] += (z + com.pins[j][r.len()]) * com.slopes[j];
            }
            v = quadratic(v, &m, z);
            r.push(z);
        }
        let next = if l + 1 < p.lv.len() {
            commitment(t, p, l + 1, r.len())
        } else {
            tail = t.read(p.tail);
            Commitment::default()
        };
        let (n, words) = (lv.queries, lv.queries.div_ceil(2));
        let o = t.draw_exact(lv.grind_q, n + words + lv.pins);
        let at: Vec<u64> = (0..n).map(|i| (o[n + i / 2].0 >> (64 * (i % 2))) as u64 % lv.len()).collect();
        let Some(cols) = open(t, lv, l, &com.roots, &at) else { return false };
        let e = eq_low(&r[r.len() - lv.rounds..]);
        let folded: Vec<K> = cols.iter().map(|c| dot(&c.1, &e)).collect();
        for (x, b) in at.iter().zip(&o) {
            v += *b * folded[cols.binary_search_by_key(x, |c| c.0).unwrap()];
        }
        v += dot(&o[n + words..], &com.values);
        points.push((
            r.len(),
            at.into_iter().zip(o.clone()).collect(),
            com.pins.into_iter().zip(o[n + words..].to_vec()).collect(),
        ));
        com = next;
    }
    let start = r.len();
    t.tail = true;
    v = rounds(t, p.vars - start, v, &mut r);
    let mut w = weight_term(sw, lay, &sigma, &r);
    for (from, queries, pins) in &points {
        for (x, b) in queries {
            let mut om = point(*x);
            w += r[*from..].iter().fold(*b, |a, z| {
                let f = *z * (om + K::ONE) + K::ONE;
                om = om.sq() + om;
                a * f
            });
        }
        for (e, c) in pins {
            w += (*from..p.vars).fold(*c, |a, j| a * (r[j] + e[j] + K::ONE));
        }
    }
    need("seal.tail", w * dot(&tail, &eq_prefix(&r[start..], tail.len())) == v)
}
