//! The prover for wide shapes (Big, Mid): the zero check W0 to W5 and the linear rounds L1 to L4 of section 3 of the format.
//!
//! The bits of a block number are u_0, delta_0, n (two), delta_1..7, and then the tile.
mod glue;
mod linear;
mod rounds;
pub mod table;
pub mod triple;
mod weights;

#[cfg(all(target_feature = "gfni", target_feature = "avx512vbmi", target_feature = "avx512vl", target_feature = "vpclmulqdq"))]
pub mod gfni;
#[cfg(all(
    target_feature = "gfni",
    target_feature = "avx512vbmi",
    target_feature = "avx512vl",
    target_feature = "vpclmulqdq"
))]
use gfni as kernels;
#[allow(dead_code)]
mod plain;
#[cfg(not(all(
    target_feature = "gfni",
    target_feature = "avx512vbmi",
    target_feature = "avx512vl",
    target_feature = "vpclmulqdq"
)))]
use plain as kernels;

use crate::field::*;
use crate::hash::{Dg, LF};
use crate::matrix::{Circuit, Table, J_IO};
use crate::pcs::Commit;
use crate::prove::{fold1, openings, slot_coefs, sum_msg, Ch, Stop};
use crate::shape::Shape;
use crate::verify::fixed_r;
pub use triple::{file, image, left, right, v1};
use {glue::Glue, linear::*, rounds::*, table::*, weights::*};

/// The values of a polynomial on the points off.. from its coefficients, or back.
fn transform(a: &mut [F], off: u64, back: bool) {
    let n = lg(a.len());
    for j in (0..n).map(|j| if back { j } else { n - 1 - j }) {
        for (i, c) in a.chunks_mut(2 << j).enumerate() {
            let w = omega((off >> j) + 2 * i as u64);
            let (lo, hi) = c.split_at_mut(1 << j);
            for (l, h) in lo.iter_mut().zip(hi) {
                if back {
                    *h += *l;
                    *l += h.mulk(w);
                } else {
                    *l += h.mulk(w);
                    *h += *l;
                }
            }
        }
    }
}
/// From values on the first points, a power of two of them, to values on the first 768.
fn extend(mut v: Vec<F>) -> Vec<F> {
    let mut c = v.clone();
    transform(&mut c, 0, true);
    for off in (v.len()..768).step_by(256) {
        let mut p = c[..256].to_vec();
        p.iter_mut().zip(&c[256..]).for_each(|(l, h)| *l += h.mulk(omega(off as u64 >> 8)));
        transform(&mut p, off as u64, false);
        v.extend(p);
    }
    v
}
/// The coefficients of a polynomial of degree below 768. On the three runs of 256 points, (sigma_8, sigma_9) is (0, 0), (1, 0)
/// and (omega(2), 1).
fn interpolate(mut h: Vec<F>) -> Vec<F> {
    h.chunks_mut(256).enumerate().for_each(|(i, c)| transform(c, 256 * i as u64, true));
    for i in 0..256 {
        h[256 + i] = h[256 + i] + h[i];
        h[512 + i] = h[512 + i] + h[i] + h[256 + i].mulk(omega(2));
    }
    h
}

/// A circuit, arranged for proving.
pub struct Prover {
    sh: Shape,
    glue: Glue,
    /// the blocks from here on are not read by the glue
    pub blocks: usize,
}
/// The memory that a proof needs. It can pass from one circuit to another of the same shape.
pub struct Memory {
    sh: Shape,
    tiles: Tiles,
    code: kernels::Code,
    bits: Bits,
    halves: Buf<[F8; 2]>,
    columns: Vec<[F8; 2]>,
}
impl Memory {
    pub fn new(sh: &Shape) -> Memory {
        assert!(sh.wide() && !sh.zk && sh.nb >= 12);
        let cap = sh.cap().div_ceil(TILE);
        let (tiles, code) = (Tiles::new(sh.rows, cap), kernels::Code::new(sh.rows, sh.lv[0].d, sh.lv[0].t));
        Memory { sh: sh.clone(), tiles, code, bits: Bits::new(sh.rows, cap), halves: Buf::new(512 * cap), columns: vec![] }
    }
}

impl Prover {
    pub fn new(c: &Circuit) -> Prover {
        Prover { sh: c.sh.clone(), glue: Glue::new(c), blocks: Glue::blocks(c) }
    }

    /// Makes a block that the glue does not read hash four fresh words, so that another attempt meets other challenges.
    /// The words can be read from the proof. Returns false if there is no such block.
    pub fn salt(&self, table: &mut Table, s: &Dg) -> bool {
        let spare = self.blocks < self.sh.cap();
        if spare {
            let col = |j: usize| (256 * self.blocks + j) as u32;
            table.set(col(167), LF | 1 << 56);
            (0..4).for_each(|i| table.set(col(168 + i), s[i]));
        }
        spare
    }

    /// Proves that the table, given from word 166 on, satisfies the circuit.
    pub fn prove(&self, mem: &mut Memory, key: &Dg, table: &Table, attempt: u64) -> Result<Vec<u64>, Stop> {
        self.prove_spoiled(mem, key, table, attempt, None)
    }

    /// For tests: spoil changes the table after it is filled, and the prover does not check what it proves.
    pub fn prove_spoiled(
        &self,
        mem: &mut Memory,
        key: &Dg,
        table: &Table,
        attempt: u64,
        spoil: Option<&dyn Fn(&Tiles)>,
    ) -> Result<Vec<u64>, Stop> {
        let valid = |b: bool| if b || spoil.is_some() { Ok(()) } else { Err(Stop::Invalid) };
        let lucky = |b: bool| if b || crate::feed::goes_on() { Ok(()) } else { Err(Stop::Unlucky) };
        let Memory { sh, tiles, code, bits, halves, columns } = mem;
        let lt = sh.nb - 11;
        let x = table.statement(sh);
        let mut ch = Ch::new(sh, key, &x, attempt);
        let last = table.w.iter().rposition(|&x| x != 0).map_or(0, |i| i / table.stride + 1);
        tiles.used = last.max(self.blocks).div_ceil(TILE);
        assert!(self.sh == *sh && table.off == J_IO && tiles.used <= tiles.cap);
        (0..tiles.used).for_each(|t| kernels::fill(tiles, t, table));
        spoil.inspect(|f| f(tiles));
        ch.lap("fill");
        let commit = Commit::new(code.encode(tiles, &ch.tr.trees), &ch.tr.trees, 0, sh.lv[0].d);
        ch.lap("commit");
        ch.words(&commit.root);

        // W0, W1
        let (theta, rho) = (ch.tr.challenge(), F::at(&ch.tr.more(1)));
        let w = Weights::new(theta, &[ch.tr.more(2), ch.tr.more(3)].concat(), lt);
        let r: Vec<F> = (3..6).map(|b| F::k(fixed_r(b))).chain((0..sh.ng()).map(|i| rho.frob(i))).collect();
        let eta = rho.frob(sh.ng());
        lucky(!rho.is_zero())?;
        let (y, c1, [p, d]) = glue::zero_check(&self.glue, tiles, &r, eta, &mut |m| ch.send(m));
        valid(c1 == eta * (p[0] * p[1] + p[2]) + eta * eta * (d[0] * d[1] + d[2]))?;
        ch.lap("glue");

        // W2, W3
        let terms: Vec<[Vec<F>; 2]> = kernels::skip(tiles, &w).into_iter().enumerate().map(|(j, m)| [w.domain(j), m]).collect();
        ch.lap("skip");
        let v: Vec<F> = terms.iter().map(|[o, m]| dot(o, &m[..256])).collect();
        valid(v[..7].iter().fold(F::ZERO, |s, x| (s + *x).sq()) == v[7])?;
        let gamma = ch.send(&v[..7]);
        let mut h = vec![F::ZERO; 768];
        for [o, m] in terms.into_iter().rev() {
            h.iter_mut().zip(extend(o).iter().zip(extend(m))).for_each(|(h, (o, m))| *h = *h * gamma + *o * m);
        }
        let h = interpolate(h);
        let z = ch.send(&[&h[..255], &h[256..766]].concat());
        lucky(!sigma(z, 8).is_zero())?;
        let (mut c, lag) = (dot(&h, &basis_at(z, 10)[..768]), lagrange(z, 8));
        let within: Vec<F> = (0..1024).map(|p| lag[p >> 2 & 254 | p & 1].mulk(triple::PHI[p >> 1 & 3])).collect();

        // W4: the sums at 0, infinity and y give the cubic
        let inv = (F::Y + F::Y2).inv();
        let mut cubic = |ch: &mut Ch, s: [F; 3]| {
            let m = inv * (s[2] + s[0] + F::Y * (c + s[1]) + F::Y * F::Y2 * s[1]);
            let x = ch.send(&[s[0], m, s[1]]);
            c = s[0] + x * (c + m + s[1] + x * (m + x * s[1]));
            x
        };
        let mut folder = kernels::Folder::new(&within);
        let mut rounds = Rounds::new(bits, Bound::new(w, gamma, &lag), lt, tiles.used);
        let (mut block, mut u) = (vec![], F::ZERO);
        for k in 0..=lt {
            let s = rounds.round(k, u, &mut |[t, r, nt, nr], o| folder.fold(tiles.vectors(t, r), tiles.row(nt, nr), o));
            u = cubic(&mut ch, s);
            block.push(u);
            ch.lap(if k == 0 { "fold" } else { "tile" });
        }
        let (mut t, mut zz) = rounds.finish(u);
        let mut gate = vec![F::ZERO; 14];
        for b in (0..14).rev() {
            let x = cubic(&mut ch, gate_round(&t, 1 << b));
            gate[b] = x;
            for t in &mut t {
                let (lo, hi) = t.split_at_mut(1 << b);
                lo.iter_mut().zip(hi).for_each(|(l, h)| *l += x * (*l + *h));
            }
        }

        // W5, L1, L3
        valid(c == t[3][0] * (t[0][0] * t[1][0] + t[2][0]))?;
        let ap = powers(ch.send(&[t[0][0], t[1][0], t[2][0], p[0], p[1], d[0], d[1]]), 9);
        let coef = slot_coefs(&ap, eta * ap[9], eta * eta * ap[9], &y[..3]);
        let mut n = triple::left_gates([ap[1], ap[2], F::ONE], &eq_table(&gate[..6], F::ONE), &eq_table(&gate[6..], F::ONE));
        let (mut by_row, mut ell) = (vec![], vec![]);
        for b in 0..8 {
            let x = ch.send(&sum_msg(&n, &zz));
            (n, zz) = (fold1(&n, x), fold1(&zz, x));
            ell.push(x);
            if b == 0 {
                by_row = zz.clone();
            }
        }
        let sigma = [ch.send(&zz), F::at(&ch.tr.more(1))];
        ch.lap("gates");

        // L4
        let public = eq_table(&y[..3], ap[8]);
        let value =
            dot(&public, &x.map(F::k)) + dot(&ap[3..8], &[p[0], p[1], F::ZERO, d[0], d[1]]) + ap[9] * eta * (p[2] + eta * d[2]);
        let claim = Claim {
            bits: &by_row,
            ell: &ell,
            sigma,
            rows: &y[3..],
            tile: &eq_table(&block[..lt], F::ONE),
            within: &within,
            unit: block[lt],
            coef: &coef,
            public: &public,
            value: spoil.is_none().then_some(value),
        };
        let (f, a) =
            rows(&self.glue, tiles, &claim, halves.slice_mut(), columns, sh.dim(0), sh.m(0), &mut |m| ch.send_fold(m, sh.gf))?;
        ch.lap("rows");
        openings(&mut ch, sh, f, a, commit, &mut |xs| xs.iter().map(|&x| code.column(x as usize)).collect())?;
        Ok(ch.p)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::prg;
    /// The kernels in use and the plain ones give the same values.
    #[test]
    fn kernels_agree() {
        let table = Table { w: prg(&[1; 4], 0, 48 * 5000), stride: 48, off: J_IO };
        let mut table =
            Table { w: table.w.iter().enumerate().map(|(i, x)| if i % 48 == 1 { x << 8 >> 7 } else { *x }).collect(), ..table };
        table.w[48 * 77 + 1] &= !(1 << 56);
        let (mut a, mut b) = (Tiles::new(106, 3), Tiles::new(106, 3));
        (a.used, b.used) = (3, 3);
        for t in 0..3 {
            kernels::fill(&mut a, t, &table);
            plain::fill(&mut b, t, &table);
            assert!((0..106).all(|r| a.vectors(t, r).iter().zip(b.vectors(t, r)).all(|(x, y)| x.words() == y.words())));
        }
        let (mut c, mut d) = (kernels::Code::new(106, 9, 40), plain::Code::new(106, 9, 40));
        assert_eq!(c.encode(&a, &crate::hash::Trees::Keyed([2; 4])), d.encode(&a, &crate::hash::Trees::Keyed([2; 4])));
        assert_eq!(c.column(12345), d.column(12345));
        let w = Weights::new(F([3, 4, 5]), &prg(&[3; 4], 0, 8), 2);
        assert_eq!(kernels::skip(&a, &w), plain::skip(&a, &w));
        let (co, mut o, mut p) = (elems(&prg(&[4; 4], 0, 3072)), [F8::zero(); 32], [F8::zero(); 32]);
        kernels::Folder::new(&co).fold(a.vectors(1, 7), a.row(1, 8), &mut o);
        plain::Folder::new(&co).fold(a.vectors(1, 7), a.row(1, 8), &mut p);
        assert_eq!(F8::unpack(&o, 256), F8::unpack(&p, 256));
    }
}
