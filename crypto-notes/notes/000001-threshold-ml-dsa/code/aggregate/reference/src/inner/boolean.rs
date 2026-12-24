//! The Boolean half, section 8: a zerocheck of the slot circuit, its linear check and the closing rounds.
use super::link::Plane;
use super::rounds::{Checked, Run, power, require};
use crate::field::{E4, Field, K, cantor_basis, eq, eq_at, eq_table, extend};
use crate::inner_hash::{RC, RHO};
use crate::message::mm;

/// What section 8 leaves.
pub struct Boolean {
    /// The slot point zo.
    pub zo: Vec<E4>,
    /// The point p = (pj: 13, ps: 6) on the words of a slot and their bits.
    pub p: Vec<E4>,
    /// The value v of the bits of O1 at (zo, pj, ps).
    pub v: E4,
    /// The point zc = (b': 6, c, idx: 13) on the rows of T and Kc.
    pub zc: Vec<E4>,
    /// The challenge lb that joins T and Kc.
    pub lb: E4,
    /// The value (1 + lb) Tv + lb e0 Kv.
    pub value: E4,
}

/// f8(0), ..., f8(127): bytes as elements of K, on the least root al of x^8 + x^4 + x^3 + x + 1. f8(2) is al.
fn f8_table(cb: &[K; 64]) -> Vec<K> {
    let mut al = K(u64::MAX);
    for v in 0..256 {
        let mut a = K::ZERO;
        for i in 0..8 {
            if (v >> i) & 1 == 1 {
                a += cb[i];
            }
        }
        if power(a, 8) + power(a, 4) + power(a, 3) + a == K::ONE && a.0 < al.0 {
            al = a;
        }
    }
    let mut f8 = vec![K::ZERO];
    for i in 0..7 {
        for v in 0..1 << i {
            f8.push(f8[v] + power(al, i));
        }
    }
    f8
}

/// The Lagrange weights at z of points of the field of 256 elements, where x^254 is the inverse.
fn lagrange(points: &[K], z: E4) -> Vec<E4> {
    let mut w = Vec::with_capacity(points.len());
    for i in 0..points.len() {
        let (mut top, mut bottom) = (E4::ONE, K::ONE);
        for j in 0..points.len() {
            if j != i {
                top *= z + E4::of(points[j]);
                bottom *= points[i] + points[j];
            }
        }
        w.push(top.scale(power(bottom, 254)));
    }
    w
}

/// The 32 weights zk, which pack the rows of a Keccak round and of the generic rows into one equation.
fn zk_table(cb: &[K; 64], al: K) -> Vec<E4> {
    let tw = [K::ONE, cb[8], cb[16], cb[8] * cb[16]];
    let mut zk = vec![E4::ZERO; 32];
    for a in 0..4 {
        zk[a] = E4::of(tw[a]);
        for b in 0..4 {
            zk[16 + 4 * a + b] = E4([K::ZERO, tw[a] * power(al, 2 * b as u64), K::ZERO, K::ZERO]);
        }
    }
    zk[4] = E4::of(power(al, 5) + power(al, 3) * cb[8]);
    zk
}

/// The challenges and tables that RR, Kr and wrow are made of.
struct Weights {
    al: K,
    a: Vec<E4>,
    zk: Vec<E4>,
    lag: Vec<E4>,
    /// The eq tables of rt and zt, and of zy.
    q: [Vec<E4>; 2],
    ezy: Vec<E4>,
}

impl Weights {
    /// Cr(d) = sum_b eq(point, b) lag[(b + d) mod 64], for each rotation d.
    fn cr(&self, point: &[E4]) -> Vec<E4> {
        let (e, mut cr) = (eq_table(point), vec![E4::ZERO; 64]);
        for d in 0..64 {
            for b in 0..64 {
                cr[d] += e[b] * self.lag[(b + d) % 64];
            }
        }
        cr
    }
    /// wo[i] = zk[y] g_k, the weight of output lane i = k + 5 y.
    fn wo(&self, i: usize) -> E4 {
        self.zk[i / 5].scale(power(self.al, i as u64 % 5))
    }
    /// S0 and S1 for lane weights w: the inputs of chi, pulled back through pi, rho and theta.
    fn s(&self, cr: &[E4], w: &[E4]) -> [E4; 2] {
        let (a, rho) = (&self.a, RHO);
        let qa = [a[1] + a[3], a[2] + a[3], a[0] + a[2], a[1], a[0]];
        let mut cs = [E4::ZERO; 5];
        for i in 0..25 {
            cs[i % 5] += w[i];
        }
        let mut s = [E4::ZERO; 2];
        for i in 0..25 {
            let pull = cr[rho[i]] * (w[i] + cs[(i + 4) % 5]) + cr[(rho[i] + 1) % 64] * cs[(i + 1) % 5];
            // pi(i) = k + 5 y. In powers of al, g_k = al^k, d_k = al^(5 - k - (k + 2) mod 5) and d_1^2 = al^2.
            let (k, y) = (i / 5, (2 * (i % 5) + 3 * (i / 5)) % 5);
            let mut g = power(self.al, k as u64) + power(self.al, (k as u64 + 3) % 5);
            if k == 1 {
                g += power(self.al, 2);
            }
            s[0] += pull * self.zk[y].scale(g);
            s[1] += pull * self.ezy[y] * qa[k].scale(power(self.al, (260 - k - (k + 2) % 5) as u64));
        }
        s
    }
    /// RR, the weight of the rounds on committed states at (pj, ps), and Kr, that of the round constants.
    fn rr_kr(&self, pj: &[E4], ps: &[E4]) -> (E4, E4) {
        let (et, el, cr, rc) = (eq_table(&pj[..8]), eq_table(&pj[8..]), self.cr(ps), RC);
        let (mut sh, mut sm, mut kr, mut out) = ([E4::ZERO; 2], E4::ZERO, E4::ZERO, E4::ZERO);
        for t in 0..240 {
            if t % 24 != 0 {
                sh[0] += self.q[0][t] * et[t - 1];
                sh[1] += self.q[1][t] * et[t - 1];
            }
            sm += self.q[0][t] * et[t];
            for b in 0..64 {
                if (rc[t % 24] >> b) & 1 == 1 {
                    kr += self.q[0][t] * self.lag[b];
                }
            }
        }
        for l in 0..25 {
            out += el[l] * self.wo(l);
        }
        let s = self.s(&cr, &el);
        (self.a[4] * (s[0] * sh[0] + out * cr[0] * sm) + s[1] * sh[1], self.a[4] * self.wo(0) * kr)
    }
    /// wrow, the weight of row zc of T: a generic row at c = 0, an input of a unit at c = 1.
    fn wrow(&self, zc: &[E4]) -> E4 {
        let (cr, c, idx, a, ax) = (self.cr(&zc[..6]), zc[6], &zc[7..], &self.a, E4::of(self.al));
        let (se, yb) = (eq_table(&idx[..3]), &idx[3..7]);
        let (mut q, mut b) = ([E4::ZERO; 2], [E4::ZERO; 2]);
        for k in 0..2 {
            q[k] = extend(&self.q[k][..64], &idx[7..]);
            for u in 0..10 {
                b[k] += eq_at(&idx[5..], u as u64) * self.q[k][24 * u];
            }
        }
        let outputs = a[4] * (se[2] + ax * se[5]) * extend(&self.zk[16..], yb) * q[0];
        let inputs = (a[0] * se[0] + a[1] * se[1] + ax * a[2] * se[3] + a[3] * se[4])
            * extend(&self.ezy[16..], yb)
            * q[1];
        let s = self.s(&cr, &eq_table(&idx[..5]));
        (E4::ONE + c) * cr[0] * (outputs + inputs) + c * (a[4] * s[0] * b[0] + s[1] * b[1])
    }
}

/// prod_k (1 + ps_k (1 + X^(2^k))): the extension of the bit weights X^b.
fn packed(ps: &[E4]) -> E4 {
    let mut w = E4::ONE;
    for k in 0..6 {
        w *= E4::ONE + ps[k].scale(K(1 ^ (1 << (1 << k))));
    }
    w
}

/// The weights of link 0 and link 1 at (ps, pj), each under the selector of the plane block at word 7168.
fn link_weights(links: [&Plane; 2], bit0: &[E4], pj: &[E4], ps: &[E4]) -> [E4; 2] {
    let (mut blocks, cw) = (E4::ZERO, &links[1].word);
    for block in [9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24] {
        blocks += eq_at(&cw[4..], block) * eq_at(&pj[4..9], block);
    }
    [
        eq(&links[0].word, &pj[..10]) * eq(bit0, ps) * eq_at(&pj[10..], 7168 >> 10),
        eq(&cw[..4], &pj[..4]) * blocks * packed(ps) * eq_at(&pj[9..], 7168 >> 9),
    ]
}

/// Section 8, on links 0 and 1 (bit0 is link 0's bit point), the claim (p1s, p1w, v1) of the start, s and the
/// message table.
pub fn boolean(
    run: &mut Run,
    links: [&Plane; 2],
    bit0: &[E4],
    start: &Plane,
    s: usize,
    messages: &[[u64; 27]],
) -> Checked<Boolean> {
    let (nu, cb) = (start.slot.len(), cantor_basis());
    let f8 = f8_table(&cb);
    let zk = zk_table(&cb, f8[2]);
    for link in links {
        run.tr.absorb(7168);
        run.tr.absorb(link.word.len() as u64);
        for e in [&[link.value], &link.slot[..]].concat() {
            for limb in e.words() {
                run.tr.absorb(limb);
            }
        }
    }
    let t3 = E4::of(cb[32]);
    let ro = run.tr.chal_es(nu)?;
    let rt = [vec![t3 * (E4::ONE + t3).inverse()], run.tr.chal_es(7)?].concat();
    let (gs, z) = (run.tr.read_list(63)?, run.tr.chal_e()?);
    let wide = lagrange(&f8[..127], z);
    run.claim = E4::ZERO;
    for k in 0..63 {
        run.claim += wide[64 + k] * gs[k];
    }
    // The slots: the zerocheck and the three claims on planes and words share their rounds.
    let (ub, planes) = (run.tr.chal_es(3)?, [links[0], links[1], start]);
    let mut h = ub[0] * planes[0].value + ub[1] * planes[1].value + ub[2] * planes[2].value;
    let mut zo = vec![E4::ZERO; nu];
    for k in (0..nu).rev() {
        let (c, x) = (run.tr.read_es(4)?, run.tr.chal_e()?);
        run.claim += ro[k] * c[0] + x * (c[0] + c[1] + x * c[1]);
        h = c[2] + x * (h + c[3] + x * c[3]);
        zo[k] = x;
    }
    let (constants, mv) = (run.tr.read_e()?, run.tr.read_es(3)?);
    run.claim += constants;
    for c in 0..3 {
        h += ub[c] * eq(&planes[c].slot, &zo) * mv[c];
    }
    require(h == E4::ZERO, "section 8, the slot claims")?;
    let mut zt = rt.clone();
    for k in (0..8).rev() {
        zt[k] = run.eq_diff(rt[k])?;
    }
    let mut zy = run.rising(3, 5)?;
    zy.reverse();
    let pv = run.tr.read_es(4)?;
    require(extend(&zk, &zy) * (pv[0] * pv[1] + pv[2] * pv[3]) == run.claim, "section 8, the zerocheck")?;
    // The linear check.
    let (a, lw) = (run.tr.chal_es(6)?, run.tr.chal_es(2)?);
    run.claim = a[4] * constants + a[5] * mv[2] + lw[0] * mv[0] + lw[1] * mv[1];
    for i in 0..4 {
        run.claim += a[i] * pv[i];
    }
    let (p, v) = (run.rising(2, 19)?, run.tr.read_e()?);
    let (pj, ps) = (&p[..13], &p[13..]);
    let lk = link_weights(links, bit0, pj, ps);
    let known = lw[0] * lk[0] + lw[1] * lk[1] + a[5] * eq(&start.word, pj) * packed(ps);
    // The closing rounds. The test on s binds a circuit; here s is counted from the bitmap, so it always holds.
    require(1 <= s && s <= 1 << nu, "section 8, the count of slots")?;
    let (e0, ez, mut sel) = (eq_at(&p, 0), eq_table(&zo), E4::ZERO);
    for j in 0..s {
        sel += ez[j];
    }
    let (lag, q) = (lagrange(&f8[..64], z), [eq_table(&rt), eq_table(&zt)]);
    let w = Weights { al: f8[2], a, zk, lag, q, ezy: eq_table(&zy) };
    let (rr, kr) = w.rr_kr(pj, ps);
    run.claim += (rr + known) * v + sel * e0 * kr;
    let zc = run.rising(2, 20)?;
    let (tv, kv) = (run.tr.read_e()?, run.tr.read_e()?);
    let message = mm(&zo, &zc[..6], zc[6], &zc[7..], messages);
    require(run.claim == w.wrow(&zc) * (v * tv + e0 * (sel * kv + message)), "section 8, the closing test")?;
    let lb = run.tr.chal_e()?;
    Ok(Boolean { zo, p, v, zc, lb, value: (E4::ONE + lb) * tv + lb * e0 * kv })
}
