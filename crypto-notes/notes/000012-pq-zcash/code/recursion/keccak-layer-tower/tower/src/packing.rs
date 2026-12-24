//! The packing of Section C: a polynomial over F of degree below k stands for its values at k / D points of K.
use crate::field::{El, Ext};
use rayon::prelude::*;

pub struct Packing {
    pub zeta: Vec<El>,
    /// all k roots of M, the product of the minimal polynomials
    roots: Vec<El>,
    /// 1 / M'(zeta_j)
    weight: Vec<El>,
    /// an element of trace 1
    one: El,
}
impl Packing {
    /// zeta_j = x + j', for the first j' in F that give new minimal polynomials
    pub fn new(x: &Ext, k: usize) -> Packing {
        assert!(k % x.d == 0);
        let (mut zeta, mut roots, mut seen) = (vec![], vec![], std::collections::HashSet::new());
        for a in 0.. {
            if roots.len() == k {
                break;
            }
            let z = 2 ^ x.embed(a);
            if seen.contains(&z) {
                continue;
            }
            seen.extend(x.conjugates(z));
            roots.extend(x.conjugates(z));
            zeta.push(z);
        }
        let mut weight: Vec<El> =
            zeta.par_iter().map(|z| roots.iter().fold(1, |p, r| if r == z { p } else { x.k.mul(p, r ^ z) })).collect();
        x.k.inv_all(&mut weight);
        let b = (0..x.k.s).map(|b| 1u128 << b).find(|b| x.trace(*b) != 0).unwrap();
        Packing { zeta, roots, weight, one: x.k.mul(b, x.embed(x.f.inv(x.trace(b)))) }
    }
    fn down(&self, x: &Ext, y: El) -> u32 {
        x.trace(x.k.mul(y, self.one))
    }
    /// M(y)
    pub fn modulus_at(&self, x: &Ext, y: El) -> El {
        self.roots.iter().fold(1, |p, r| x.k.mul(p, r ^ y))
    }
    /// M(p), and the lambda_j with f(p) = sum_j Tr(f(zeta_j) lambda_j), for p in F
    pub fn at(&self, x: &Ext, p: u32) -> (u32, Vec<El>) {
        let y = x.embed(p);
        let m = self.modulus_at(x, y);
        let mut l: Vec<El> = self.zeta.iter().map(|z| z ^ y).collect();
        x.k.inv_all(&mut l);
        x.k.mul_vec(&mut l, &self.weight);
        x.k.scale(&mut l, m);
        (self.down(x, m), l)
    }
    /// the coefficients of M over F, and the tables d[t] with (coefficient t of f) = sum_j Tr(f(zeta_j) d[t][j])
    pub fn monomial(&self, x: &Ext) -> (Vec<u32>, Vec<Vec<El>>) {
        let mut m = vec![1];
        for r in &self.roots {
            m.insert(0, 0);
            for i in 0..m.len() - 1 {
                let t = x.k.mul(m[i + 1], *r);
                m[i] ^= t;
            }
        }
        let k = self.roots.len();
        let mut d = vec![vec![0; self.zeta.len()]; k];
        for (j, z) in self.zeta.iter().enumerate() {
            let mut q = 0;
            for t in (0..k).rev() {
                q = m[t + 1] ^ x.k.mul(q, *z);
                d[t][j] = x.k.mul(q, self.weight[j]);
            }
        }
        (m.iter().map(|c| self.down(x, *c)).collect(), d)
    }
}
/// sum_j Tr(a[j] table[t][j]) for every t
pub fn apply(x: &Ext, table: &[Vec<El>], a: &[El]) -> Vec<u32> {
    let mut o: Vec<El> = table.iter().map(|l| x.k.dot(a, l)).collect();
    x.trace_slice(&mut o);
    o.into_iter().map(|y| y as u32).collect()
}
