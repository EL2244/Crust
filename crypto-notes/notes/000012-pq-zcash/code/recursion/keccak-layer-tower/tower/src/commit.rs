//! The two tests of a committed word: polynomial multipliers (Section C) and the deep pin (Section K).
//! A polynomial of degree below 2k - 1 (z', or the fold's h) is written as its values at the zeta_j and its quotient by M.
use crate::{
    field::{El, Ext, LinMap},
    packing::{apply, Packing},
    pinfield::PinField,
    stream::Stream,
};
use rayon::prelude::*;

/// a part of a row equation: sum co_i * (symbol i of F), or sum Tr(co_i * (element i of K)), from bit 'off' of message 'msg'
pub enum Term {
    F { msg: usize, off: usize, co: Vec<u32> },
    K { msg: usize, off: usize, co: Vec<El> },
}
/// <col, column> + terms = 0
pub struct RowEq {
    pub query: usize,
    pub col: Vec<u32>,
    pub terms: Vec<Term>,
}

fn xor<T: Copy + std::ops::BitXorAssign>(mut a: Vec<T>, b: Vec<T>) -> Vec<T> {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
    a
}
/// entry j is the sum over the runs of length n of a[j] b[j]
fn values(x: &Ext, a: &[El], b: &[El], n: usize) -> Vec<El> {
    a.par_chunks(n)
        .zip(b.par_chunks(n))
        .map(|(a, b)| {
            let mut p = a.to_vec();
            x.k.mul_vec(&mut p, b);
            p
        })
        .reduce(|| vec![0; n], xor)
}

pub struct Poly {
    pub r: usize,
    pub k: usize,
    pub eta: usize,
    pub e: usize,
    pk: Packing,
    /** for the prover */
    table: Vec<Vec<El>>,
    inv_m: Vec<u32>,
}
impl Poly {
    pub fn new(x: &Ext, r: usize, k: usize, eta: usize, e: usize) -> Poly {
        let pk = Packing::new(x, k);
        let (m, table): (Vec<u32>, _) = (0..k.next_power_of_two() as u32).into_par_iter().map(|p| pk.at(x, p)).unzip();
        Poly { r, k, eta, e, pk, table, inv_m: m.iter().map(|y| x.f.inv(*y)).collect() }
    }
    pub fn points(&self) -> usize {
        self.pk.zeta.len()
    }
    pub fn n0(&self) -> usize {
        self.k + self.e - 1
    }
    /// the rows' values at the first positions, and their coefficients
    pub fn rows(&self, x: &Ext, xi: &[El]) -> (Vec<Vec<u32>>, Vec<u32>) {
        let vals: Vec<Vec<u32>> = xi.par_chunks(self.points()).map(|a| apply(x, &self.table, a)).collect();
        let coef = vals
            .par_iter()
            .flat_map_iter(|v| {
                let mut c = v.clone();
                x.f.ifft(&mut c);
                c.truncate(self.k);
                c
            })
            .collect();
        (vals, coef)
    }
    /// c[(i * eta + l) * e..], in the novel basis
    pub fn multipliers(&self, x: &Ext, c: &mut Stream) -> Vec<u32> {
        c.smalls(x.f.l, self.r * self.eta * self.e)
    }
    /// z, in the novel basis
    pub fn combine(&self, x: &Ext, coef: &[u32], c: &[u32]) -> Vec<u32> {
        let n = self.n0().next_power_of_two();
        let ext = |a: &[u32]| {
            let mut a = a.to_vec();
            a.resize(n, 0);
            x.f.fft(&mut a);
            a
        };
        let acc = coef
            .par_chunks(self.k)
            .zip(c.par_chunks(self.eta * self.e))
            .fold(
                || vec![0u64; self.eta * n],
                |mut acc, (f, c)| {
                    let f = ext(f);
                    for (a, c) in acc.chunks_mut(n).zip(c.chunks(self.e)) {
                        x.f.mul_add_vec(a, &f, &ext(c));
                    }
                    acc
                },
            )
            .reduce(|| vec![0; self.eta * n], xor);
        acc.chunks(n)
            .flat_map(|a| {
                let mut z = x.f.red_all(a);
                x.f.ifft(&mut z);
                z.truncate(self.n0());
                z
            })
            .collect()
    }
    /// z'
    pub fn open(&self, x: &Ext, xi: &[El], vals: &[Vec<u32>], psi: &[El]) -> (Vec<El>, Vec<u32>) {
        let (j, n) = (self.points(), self.table.len());
        let val = values(x, xi, psi, j);
        let acc = psi
            .par_chunks(j)
            .zip(vals)
            .fold(
                || vec![0u64; n],
                |mut acc, (p, v)| {
                    x.f.mul_add_vec(&mut acc, &apply(x, &self.table, p), v);
                    acc
                },
            )
            .reduce(|| vec![0; n], xor);
        let num = xor(x.f.red_all(&acc), apply(x, &self.table, &val));
        let mut q: Vec<u32> = num.iter().zip(&self.inv_m).map(|(a, b)| x.f.mul(*a, *b)).collect();
        x.f.ifft(&mut q);
        q.truncate(self.k - 1);
        (val, q)
    }
    /// the equations on z, which is message 'msg', by projection and then position
    pub fn equations_z(&self, x: &Ext, c: &[u32], pos: &[u64], msg: usize) -> Vec<RowEq> {
        let at: Vec<Vec<u32>> = pos.iter().map(|p| x.f.novel_at(*p as u32, self.n0())).collect();
        (0..self.eta)
            .flat_map(|l| {
                at.iter().enumerate().map(move |(s, b)| RowEq {
                    query: s,
                    col: (0..self.r).map(|i| x.f.dot(&c[(i * self.eta + l) * self.e..][..self.e], b)).collect(),
                    terms: vec![Term::F { msg, off: l * self.n0() * x.f.l as usize, co: b.clone() }],
                })
            })
            .collect()
    }
    pub fn equations_open(&self, x: &Ext, psi: &[El], pos: &[u64], msg: usize) -> Vec<RowEq> {
        pos.iter()
            .enumerate()
            .map(|(s, p)| {
                let (m, l) = self.pk.at(x, *p as u32);
                let mut co = vec![0; self.k - 1];
                x.f.mul_add(&mut co, &x.f.novel_at(*p as u32, self.k - 1), m);
                let col = psi.chunks(self.points()).map(|a| x.trace(x.k.dot(a, &l))).collect();
                RowEq { query: s, col, terms: vec![Term::F { msg, off: l.len() * x.k.s as usize, co }, Term::K { msg, off: 0, co: l }] }
            })
            .collect()
    }
}

pub struct Pin {
    pub r: usize,
    pub k1: usize,
    pub k2: usize,
    pub eta: usize,
    pub k0: PinField,
    pk: Packing,
    m: Vec<u32>,
    table: Vec<Vec<El>>,
}
/// the pin challenge: xi, then phi_i for each row
pub struct Sample {
    xi: Vec<u32>,
    phi: Vec<u32>,
}
/// what zeta fixes: the maps from values at the zeta_j to the value at zeta, the weights of the quotient's coefficients in h(zeta)
pub struct Fold {
    pub zeta: El,
    pub maps: Vec<LinMap>,
    pub quotient: Vec<El>,
}
/// gamma: for each projection a vector on K_0, and elements g_c for the form y -> sum Tr(g_c y_c)
pub struct Projection(Vec<(Vec<u32>, Vec<El>)>);
impl Pin {
    pub fn new(x: &Ext, r: usize, k1: usize, k2: usize, eta: usize, t: usize, middle: Option<Vec<usize>>) -> Pin {
        let pk = Packing::new(x, k1);
        let (m, table) = pk.monomial(x);
        Pin { r, k1, k2, eta, k0: PinField::new(&x.f, t, middle), pk, m, table }
    }
    pub fn points(&self) -> usize {
        self.pk.zeta.len()
    }
    pub fn k(&self) -> usize {
        self.k1 * self.k2
    }
    /// the pieces' coefficients, the rows' coefficients in the monomial basis, and in the novel basis
    pub fn rows(&self, x: &Ext, omega: &[El]) -> (Vec<u32>, Vec<u32>, Vec<u32>) {
        let pieces: Vec<u32> = omega.par_chunks(self.points()).flat_map_iter(|a| apply(x, &self.table, a)).collect();
        let mono: Vec<u32> =
            pieces.par_chunks(self.k()).flat_map_iter(|p| (0..self.k()).map(|j| p[j % self.k2 * self.k1 + j / self.k2])).collect();
        let mut novel = mono.clone();
        novel.par_chunks_mut(self.k()).for_each(|f| x.f.monomial_to_novel(f));
        (pieces, mono, novel)
    }
    /// None if xi lies in F
    pub fn sample(&self, x: &Ext, c: &mut Stream) -> Option<Sample> {
        let xi = c.smalls(x.f.l, self.k0.t);
        xi[1..].iter().any(|y| *y != 0).then(|| Sample { xi, phi: c.smalls(x.f.l, self.r * self.k0.t) })
    }
    /// y_0, and the coefficients of the first quotient
    pub fn pin(&self, x: &Ext, mono: &[u32], s: &Sample) -> (Vec<u32>, Vec<Vec<u32>>) {
        let (k, t) = (self.k(), self.k0.t);
        let mut g: Vec<Vec<u32>> = (0..k)
            .into_par_iter()
            .map(|j| {
                let mut a = vec![0u64; t];
                for (i, p) in s.phi.chunks(t).enumerate() {
                    x.f.mul_add_wide(&mut a, p, mono[i * k + j]);
                }
                x.f.red_all(&a)
            })
            .collect();
        for j in (1..k).rev() {
            let p = self.k0.mul(&x.f, &g[j], &s.xi);
            for (a, b) in g[j - 1].iter_mut().zip(p) {
                *a ^= b;
            }
        }
        (g.remove(0), g)
    }
    /// h
    pub fn fold(&self, x: &Ext, omega: &[El], pieces: &[u32], b: &[El]) -> (Vec<El>, Vec<u32>) {
        let (j, k1) = (self.points(), self.k1);
        let acc = b
            .par_chunks(j)
            .zip(pieces.par_chunks(k1))
            .fold(
                || vec![0u64; 2 * k1],
                |mut acc, (b, p)| {
                    for (t, c) in apply(x, &self.table, b).into_iter().enumerate() {
                        x.f.mul_add_wide(&mut acc[t..], p, c);
                    }
                    acc
                },
            )
            .reduce(|| vec![0; 2 * k1], xor);
        let mut h = x.f.red_all(&acc);
        for i in (k1..2 * k1 - 1).rev() {
            let c = h[i];
            x.f.mul_add(&mut h[i - k1..i], &self.m, c);
        }
        (values(x, omega, b, j), h[k1..2 * k1 - 1].to_vec())
    }
    /// None if zeta has lower degree
    pub fn at_zeta(&self, x: &Ext, zeta: El) -> Option<Fold> {
        if !x.full_degree(zeta) {
            return None;
        }
        let mut p = vec![1; self.k1];
        for i in 1..self.k1 {
            p[i] = x.k.mul(p[i - 1], zeta);
        }
        let maps = (0..self.points())
            .map(|j| {
                let col: Vec<El> = self.table.iter().map(|d| d[j]).collect();
                LinMap::new(
                    &(0..x.k.s)
                        .map(|b| {
                            let mut c = col.clone();
                            x.k.scale(&mut c, 1 << b);
                            x.trace_slice(&mut c);
                            x.k.dot(&c.iter().map(|y| x.embed(*y as u32)).collect::<Vec<_>>(), &p)
                        })
                        .collect::<Vec<_>>(),
                )
            })
            .collect();
        p.pop();
        x.k.scale(&mut p, self.pk.modulus_at(x, zeta));
        Some(Fold { zeta, maps, quotient: p })
    }
    /// the values at zeta of the pieces of B: entry i * k2 + c
    pub fn weights(&self, f: &Fold, b: &[El]) -> Vec<El> {
        let j = self.points();
        f.maps
            .par_iter()
            .enumerate()
            .map(|(i, m)| {
                let mut c: Vec<El> = b[i..].iter().step_by(j).copied().collect();
                m.ap_slice(&mut c);
                c
            })
            .reduce(|| vec![0; b.len() / j], xor)
    }
    /// y', and the coefficients of the second quotient
    pub fn residue(&self, x: &Ext, mono: &[u32], f: &Fold, w: &[El]) -> (Vec<El>, Vec<Vec<El>>) {
        let (k, k2) = (self.k(), self.k2);
        let psi: Vec<Vec<El>> = (0..k2).map(|c| w[k2 - 1 - c..].iter().step_by(k2).copied().collect()).collect();
        let emb = LinMap::new(&(0..x.f.l).map(|b| x.embed(1 << b)).collect::<Vec<_>>());
        let mut g: Vec<Vec<El>> = (0..k)
            .into_par_iter()
            .map(|j| {
                let mut c: Vec<El> = mono[j..].iter().step_by(k).map(|y| *y as El).collect();
                emb.ap_slice(&mut c);
                psi.iter().map(|p| x.k.dot(p, &c)).collect()
            })
            .collect();
        for j in (1..k).rev() {
            let (lo, hi) = g.split_at_mut(j);
            for c in 1..k2 {
                lo[j - 1][c] ^= hi[0][c - 1];
            }
            lo[j - 1][0] ^= x.k.mul(hi[0][k2 - 1], f.zeta);
        }
        (g.remove(0), g)
    }
    pub fn projection(&self, x: &Ext, c: &mut Stream) -> Projection {
        Projection((0..self.eta).map(|_| (c.smalls(x.f.l, self.k0.t), c.els(&x.k, self.k2))).collect())
    }
    /// z, in the monomial basis
    pub fn respond(&self, x: &Ext, g: &Projection, q0: &[Vec<u32>], q1: &[Vec<El>]) -> Vec<u32> {
        g.0.iter()
            .flat_map(|(a, b)| q0.par_iter().zip(q1).map(|(p, q)| x.f.dot(a, p) ^ x.trace(x.k.dot(b, q))).collect::<Vec<_>>())
            .collect()
    }
    /// by projection and then position; msgs are the places of y_0, y' and z
    pub fn equations(&self, x: &Ext, s: &Sample, f: &Fold, w: &[El], g: &Projection, pos: &[u64], msgs: [usize; 3]) -> Vec<RowEq> {
        let (k2, t, d) = (self.k2, self.k0.t, self.k() - 1);
        let xs: Vec<u32> = pos.iter().map(|p| *p as u32).collect();
        let inv = self.k0.inverses(&x.f, &s.xi, &xs);
        g.0.iter()
            .enumerate()
            .flat_map(|(l, (g0, g1))| {
                let mut ext = g1.clone();
                ext.extend(g1[..k2 - 1].iter().map(|y| x.k.mul(*y, f.zeta)));
                xs.par_iter()
                    .zip(&inv)
                    .enumerate()
                    .map(|(q, (p, inv))| {
                        let a = self.k0.compose(&x.f, g0, inv);
                        // 1 / (x + theta) = sum_c x^(k2-1-c) theta^c / (x^k2 + zeta)
                        let pw = x.f.powers(*p, k2 + 1);
                        let mut rho: Vec<El> = pw[..k2].iter().rev().map(|y| x.embed(*y)).collect();
                        x.k.scale(&mut rho, x.k.inv(x.embed(pw[k2]) ^ f.zeta));
                        let on_y: Vec<El> = (0..k2).map(|c| x.k.dot(&ext[c..], &rho)).collect();
                        let on_b: Vec<El> = on_y.iter().rev().copied().collect();
                        let col = s.phi.chunks(t).zip(w.chunks(k2)).map(|(phi, b)| x.f.dot(&a, phi) ^ x.trace(x.k.dot(b, &on_b))).collect();
                        let z = Term::F { msg: msgs[2], off: l * d * x.f.l as usize, co: x.f.powers(*p, d) };
                        RowEq {
                            query: q,
                            col,
                            terms: vec![z, Term::F { msg: msgs[0], off: 0, co: a }, Term::K { msg: msgs[1], off: 0, co: on_y }],
                        }
                    })
                    .collect::<Vec<_>>()
            })
            .collect()
    }
}
