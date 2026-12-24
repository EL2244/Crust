//! Keccak by layers (tools 7.1), over E2 or, near category 3, over the field of degree 3, and with the tree's lu.
use crate::system::Layout;
use crate::{Checked, LINEAR};
use shared::binary::{E, bit_sum, eq_table, inner, powers};
use shared::boolean::{RHO, round_constants};
use shared::transcript::Transcript;

/// Pow(degree), or what stands in its place.
pub type Pow = fn(&mut Transcript, usize) -> Checked<()>;

/// The degree n of each round of the top layer.
pub fn top_degrees(l: &Layout) -> Vec<usize> {
    [vec![2; 6], vec![3; 3], vec![2; l.lu - 3], vec![3; 1 + l.lf()], vec![2; 3]].concat()
}

/// pi(l).
fn pi(l: usize) -> usize {
    l / 5 + 5 * ((2 * (l % 5) + 3 * (l / 5)) % 5)
}

/// sum_z a[z + d] b[z].
fn turned<const D: usize>(a: &[E<D>], b: &[E<D>], d: usize) -> E<D> {
    (0..64).map(|z| a[(z + d) % 64] * b[z]).sum()
}

/// g_(x + 5 y) for y < 5.
fn lane_weights<const D: usize>(eta: E<D>, pl: &[E<D>]) -> Vec<E<D>> {
    let eta = powers(eta, 6);
    (0..25).map(|l| eta[l % 5 + 1] * pl[l / 5]).collect()
}

/// The rounds, with the claim in hand.
struct Layers<'a, 'b, const D: usize> {
    t: &'a mut Transcript<'b>,
    pow: Pow,
    claim: E<D>,
}

impl<const D: usize> Layers<'_, '_, D> {
    /// n reads, Pow(degree) and a challenge.
    fn round(&mut self, n: usize, degree: usize) -> Checked<(Vec<E<D>>, E<D>)> {
        let read = self.t.reads(n)?;
        (self.pow)(self.t, degree)?;
        Ok((read, self.t.chal()))
    }
    /// Eq_n(o).
    fn eq_n(&mut self, n: usize, o: E<D>) -> Checked<E<D>> {
        let (h, r) = self.round(n, n)?;
        self.claim += o * h.iter().copied().sum() + inner(&powers(r, n + 1)[1..], &h);
        Ok(r)
    }
    /// Cubic.
    fn cubic(&mut self) -> Checked<E<D>> {
        let (c, r) = self.round(3, 3)?;
        self.claim = c[0] + r * (self.claim + (r + E::ONE) * (c[1] + (r + E::ONE) * c[2]));
        Ok(r)
    }
    /// Close(w).
    fn close(&mut self, w: &[E<D>]) -> Checked<E<D>> {
        let (b, eta) = self.round(5, 5)?;
        let chi = |x: usize| b[x] + b[(x + 2) % 5] + b[(x + 1) % 5] * b[(x + 2) % 5];
        self.claim += (0..5).map(|x| w[x] * chi(x)).sum::<E<D>>() + inner(&powers(eta, 6)[1..], &b);
        Ok(eta)
    }
    /// A round of the linear check.
    fn plain(&mut self) -> Checked<E<D>> {
        let (c, r) = self.round(2, 2)?;
        self.claim = c[0] + r * (self.claim + c[1] + r * c[1]);
        Ok(r)
    }
}

/// Keccak. It returns rp and s.
pub fn keccak<const D: usize>(t: &mut Transcript, l: &Layout, pow: Pow) -> Checked<[Vec<E<D>>; 2]> {
    let (lu, lf, constants) = (l.lu, l.lf(), round_constants());
    let fv = lu + 1 + lf;
    // The top layer.
    pow(t, 13 + fv)?;
    let (zeta, r0) = (powers(t.chal(), 5), t.chals::<D>(9 + fv));
    let mut run = Layers { t, pow, claim: E::ZERO };
    let top = top_degrees(l).into_iter().zip(r0).map(|(n, o)| run.eq_n(n, o));
    let r = top.collect::<Checked<Vec<_>>>()?;
    let (mut lz, mut pl, mut rt) = (eq_table(&r[..6]), eq_table(&r[6..9]), r[9..].to_vec());
    let (rj, ca) = (rt[lu - 3], eq_table(&rt[lu - 2..lu - 2 + lf])[..l.nb].iter().copied().sum::<E<D>>());
    let low = pl[2] + pl[3] + pl[4] + ca * pl[4];
    let high = pl[1] + pl[2] + pl[3] + pl[4] + ca * (pl[3] + pl[4]);
    let w: Vec<E<D>> = (0..5).map(|x| zeta[x] * (E::ONE + rj * if x < 2 { low } else { high })).collect();
    let mut eta = run.close(&w)?;
    // The carried coefficients of columns, for calls at j = 0 and 1 and for ANDs, and those of RC(j, i) by i.
    let mut columns = [[E::ZERO; 64]; 3];
    for lane in 0..25 {
        let cw = w[lane % 5] * pl[lane / 5];
        columns[0][24 + lane] = cw;
        match lane {
            0..7 => columns[1][49 + lane] = cw,
            17.. => columns[1][39 + lane] = cw,
            _ => (),
        }
    }
    for y in 0..8 {
        columns[2][y] = (w[1] + w[4] + eta * eta) * pl[y];
        columns[2][8 + y] = (w[0] + w[2] + eta * eta * eta) * pl[y];
        columns[2][16 + y] = w[0] * pl[y];
    }
    let mut of_round = [E::ZERO; 6];
    of_round[5] = w[0] * pl[0];
    // The five lower layers.
    for i in (0..5).rev() {
        let g = lane_weights(eta, &pl);
        let r = (0..9).map(|_| run.cubic()).collect::<Checked<Vec<_>>>()?;
        rt = rt.into_iter().map(|o| run.eq_n(2, o)).collect::<Checked<_>>()?;
        let below = eq_table(&r[..6]);
        pl = eq_table(&r[6..]);
        let (ps, at) =
            (pl[..5].iter().copied().sum::<E<D>>(), |l: usize, d| g[pi(l)] * turned(&lz, &below, d));
        let lane = |x: usize, y: usize| {
            let [l0, l1, l4] = [x, x + 1, x + 4].map(|x| x % 5 + 5 * y);
            pl[y] * at(l0, RHO[l0]) + ps * (at(l1, RHO[l1]) + at(l4, RHO[l4] + 1))
        };
        let w: Vec<E<D>> = (0..5).map(|x| (0..5).map(|y| lane(x, y)).sum()).collect();
        eta = run.close(&w)?;
        let kf = pl[0] * turned(&lz, &below, 0);
        columns.as_flattened_mut().iter_mut().chain(&mut of_round[i + 1..]).for_each(|c| *c *= kf);
        of_round[i] = w[0] * pl[0];
        lz = below;
    }
    // The linear check.
    let g = lane_weights(eta, &pl);
    let (ru, rj) = ([&rt[fv - 3..], &rt[..lu - 3]].concat(), eq_table(&rt[lu - 3..lu - 2]));
    let rb = eq_table(&rt[lu - 2..lu - 2 + lf]);
    let constant = |at: usize| rj[at / 6] * of_round[at % 6] * bit_sum(&lz, constants[12 + at]);
    run.claim += rb[..l.nb].iter().copied().sum::<E<D>>() * (0..12).map(constant).sum();
    let r = (0..6 + lf).map(|_| run.plain()).collect::<Checked<Vec<_>>>()?;
    let s = run.t.read_list(64)?;
    let (rc, sb) = (eq_table(&r[..6]), eq_table(&r[6..]));
    let (calls, ands) = (inner(&rb[..l.nb], &sb), inner(&rb[l.nb..l.nb + l.na], &sb[l.nb..]));
    let qb = [rj[0] * calls, rj[1] * calls, rj[0] * ands];
    let ga: Vec<E<D>> = (0..25).map(|l| g[pi(l)] * turned(&lz, &s, RHO[l])).collect();
    let gb: Vec<E<D>> = (0..25).map(|l| g[pi(l)] * turned(&lz, &s, RHO[l] + 1)).collect();
    let wt = |l: usize| ga[l] + (0..5).map(|y| ga[(l + 1) % 5 + 5 * y] + gb[(l + 4) % 5 + 5 * y]).sum();
    let input = |l: usize| if l == 16 { E::ZERO } else { rc[if l < 16 { l } else { l - 1 }] };
    let state: E<D> = (0..25).map(|l| (qb[0] * input(l) + qb[1] * rc[24 + l]) * wt(l)).sum();
    let carried: E<D> = (0..3).map(|kind| qb[kind] * inner(&columns[kind], &rc)).sum();
    run.t.require(state + turned(&lz, &s, 0) * carried == run.claim, LINEAR)?;
    let mut rp = [ru, r].concat();
    rp.resize(l.mu, E::ZERO);
    Ok([rp, s])
}
