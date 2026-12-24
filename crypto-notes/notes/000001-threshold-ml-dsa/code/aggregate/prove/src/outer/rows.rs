//! The prover of the row rounds (aggregate-proof-system.md, section 7, step 5), with the items of the circuits crate's
//! module of the same name.
use super::transcript::Prover;
use crate::outer::field::*;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
use crate::outer::simd::E8;
use crate::outer::simd::E8W;
pub use circuits::outer::rows::*;
use rayon::prelude::*;

/// The weights wl of the 32 low addresses.
fn wl_table(tau: &[E]) -> Vec<E> {
    let er = eq_table(&tau[..4]);
    (0..32)
        .map(|x| {
            let t = x >> 4;
            if t == 1 { tau[4] } else { (E::ONE + tau[4]) * er[x & 15] }
        })
        .collect()
}
/// Eight elements from index 8 g of a slice, zero past its end.
#[inline(always)]
fn load8(r: &[E], g: usize) -> E8 {
    if 8 * g + 8 > r.len() {
        return if 8 * g >= r.len() {
            E8::zero()
        } else {
            E8::from_slice(&crate::outer::arr::from_fn::<E, 8, _>(|i| {
                r.get(8 * g + i).copied().unwrap_or_default()
            }))
        };
    }
    E8::from_slice(&r[8 * g..8 * g + 8])
}
/// Proves the rows from their values by address, at most 2^m each and zero past the end. Variables are bound from the
/// highest down. occ has a byte a row instance: bit g (g < 4) says that block g, eight addresses, of A and B may be
/// non-zero, and bit 4 + g the same of C; other blocks are not read.
///
/// In the rounds on the instances the prover folds wl A and B alone. It keeps for each instance the defect D, the sum
/// over the low addresses of wl (A B + C), which is zero at the start for rows that hold. Binding a variable to r gives
/// D' = (1 + r) D_0 + r D_1 + r (r + 1) Q with Q = sum wl (A_0 + A_1)(B_0 + B_1). C is folded once, at the end.
pub fn prove(m: usize, rows: [&[E]; 3], occ: &[u8], tr: &mut Prover) -> RowClaim<E> {
    assert!(m >= LOW && m <= crate::outer::MAX_LOG, "lw <= m <= MAX_LOG");
    let tau = tr.power_point(m);
    // tau[k] is tau[0]^(2^k), and so is its inverse.
    let inv: Vec<E> = core::iter::successors(Some(tau[0].inv()), |t| Some(t.sq())).take(m).collect();
    let (rx, [va, vb, vc]) = rounds(rows, occ, &tau, &inv, tr);
    tr.send_e(&[va, vb, vc]);
    let rs = tr.chals(2);
    let e = eq_table(&rs);
    RowClaim { target: e[0] * va + e[1] * vb + e[2] * vc, rx, rs }
}
/// The transcript of the row rounds.
pub trait RowRound {
    /// Sends a round's message and draws its challenge. The round's error is deg over the size of the field of draws.
    fn round(&mut self, message: &[E], deg: usize) -> E;
}
impl RowRound for Prover {
    fn round(&mut self, message: &[E], _: usize) -> E {
        self.send_e(message);
        self.chal()
    }
}
/// The m rounds of prove at a point tau of m coordinates, with `inv[k]` the inverse of `tau[k]`. Returns the row point and
/// the three matrices' values there.
pub fn rounds(rows: [&[E]; 3], occ: &[u8], tau: &[E], inv: &[E], tr: &mut impl RowRound) -> (Vec<E>, [E; 3]) {
    let (lw, m) = (LOW, tau.len());
    assert!(
        m >= lw && m <= crate::outer::MAX_LOG && rows.iter().all(|r| r.len() <= 1 << m) && inv.len() == m,
        "rows of at most 2^m values, lw <= m <= MAX_LOG"
    );
    let mut rx = vec![E::ZERO; m];
    let mut claim = E::ZERO;
    let wl32 = wl_table(tau);
    let mut w: Vec<E> = (0..1 << lw).map(|x| wl32[x & 31]).collect();
    let w8 = crate::outer::simd::pack(&w);
    let (nb, ni) = (1usize << (lw - 3), 1usize << (m - lw));
    assert_eq!(occ.len(), ni);
    let mut oc: Vec<u8> = occ.iter().map(|x| x & 15).collect();
    let ab: [Buf<E8>; 2] = core::array::from_fn(|_| Buf::pooled(nb * ni));
    let dq: [Buf<E8>; 2] = core::array::from_fn(|_| Buf::pooled(ni / 2 + 1));
    let (p, pd, pq) = ([Shared(ab[0].ptr()), Shared(ab[1].ptr())], Shared(dq[0].ptr()), Shared(dq[1].ptr()));
    let mut eq = if m > lw { eq_table(&tau[lw..m - 1]) } else { Vec::new() };
    // The last challenge r and r (r + 1), and whether D is still zero.
    let mut prev: Option<(E8, E8, bool)> = None;
    for k in (lw..m).rev() {
        let h = 1usize << (k - lw);
        let oc_ = &oc;
        // Block g of instance i of wl A (s = 0) or B (s = 1) after the last fold, written back; None if it is zero.
        //
        // SAFETY of the reads and writes through p, pd and pq in get, defect and chunk: ab holds nb ni values a matrix
        // and dq ni / 2 + 1. A round on a level of 2 h instances reads below 4 h and writes the places i and i + h of
        // its own range of i alone, so the chunks that run at once write disjoint places.
        let get = |s: usize, i: usize, g: usize| -> Option<E8> {
            unsafe {
                let v = match prev {
                    None => {
                        if oc_[i] >> g & 1 == 0 {
                            return None;
                        }
                        let v = load8(rows[s], nb * i + g);
                        if s == 0 { v * w8[g] } else { v }
                    }
                    Some((r, ..)) => match (oc_[i] >> g & 1, oc_[i + 2 * h] >> g & 1) {
                        (0, 0) => return None,
                        (1, 0) => {
                            let x = *p[s].at(nb * i + g);
                            x + r * x
                        }
                        (0, _) => r * *p[s].at(nb * (i + 2 * h) + g),
                        _ => {
                            let (x, y) = (*p[s].at(nb * i + g), *p[s].at(nb * (i + 2 * h) + g));
                            x + r * (x + y)
                        }
                    },
                };
                *p[s].at(nb * i + g) = v;
                Some(v)
            }
        };
        let defect = |i: usize| unsafe {
            match prev {
                None => E8::zero(),
                Some((_, rr, true)) => rr * *pq.at(i),
                Some((r, rr, false)) => {
                    let (x, y) = (*pd.at(i), *pd.at(i + 2 * h));
                    x + (r.mul_wide(x + y) + rr.mul_wide(*pq.at(i))).reduce()
                }
            }
        };
        let chunk = |lo: usize, hi: usize| unsafe {
            let (mut s0, mut si) = (E8W::zero(), E8W::zero());
            for i in lo..hi {
                let mut q = E8W::zero();
                for g in 0..nb {
                    let sum = |s: usize| match (get(s, i, g), get(s, i + h, g)) {
                        (Some(x), Some(y)) => Some(x + y),
                        (x, y) => x.or(y),
                    };
                    if let (Some(a), Some(b)) = (sum(0), sum(1)) {
                        q += a.mul_wide(b)
                    }
                }
                let (q, e) = (q.reduce(), E8::splat(eq[i]));
                let (d0, d1) = (defect(i), defect(i + h));
                if prev.is_some() {
                    (*pd.at(i), *pd.at(i + h)) = (d0, d1);
                    s0 += d0.mul_wide(e)
                }
                *pq.at(i) = q;
                si += q.mul_wide(e);
            }
            (s0.reduce().hsum(), si.reduce().hsum())
        };
        const CH: usize = 32;
        let (t0, ti) = if h >= 4 * CH {
            (0..h / CH)
                .into_par_iter()
                .map(|j| chunk(CH * j, CH * j + CH))
                .reduce(Default::default, |x, y| (x.0 + y.0, x.1 + y.1))
        } else {
            chunk(0, h)
        };
        if prev.is_some() {
            for i in 0..2 * h {
                oc[i] |= oc[i + 2 * h]
            }
        }
        let u = (claim + t0) * inv[k];
        let r = tr.round(&[u, ti], 3);
        claim += (tau[k] + r) * u + r * (r + E::ONE) * ti;
        rx[k] = r;
        prev = Some((E8::splat(r), E8::splat(r * (r + E::ONE)), prev.is_none()));
        for i in 0..h / 2 {
            let y = eq[i + h / 2];
            eq[i] += y
        }
    }
    let last = |s: usize| -> Vec<E> {
        (0..nb)
            .flat_map(|g| {
                match prev {
                    None => {
                        if oc[0] >> g & 1 == 1 {
                            load8(rows[s], g)
                        } else {
                            E8::zero()
                        }
                    }
                    Some((r, ..)) => {
                        let at = |i: usize| {
                            if oc[i] >> g & 1 == 1 { ab[s][nb * i + g] } else { E8::zero() }
                        };
                        at(0) + r * (at(0) + at(1))
                    }
                }
                .to_array()
            })
            .collect()
    };
    let mut va = last(0);
    if prev.is_some() {
        // Undoes the weight: one inversion for all.
        let mut pre = vec![E::ONE];
        for x in &w {
            let l = pre[pre.len() - 1];
            pre.push(l * *x)
        }
        let mut t = pre[w.len()].inv();
        for i in (0..w.len()).rev() {
            va[i] *= t * pre[i];
            t *= w[i]
        }
    }
    let ec = eq_table(&rx[lw..]);
    let vc = (0..ni)
        .into_par_iter()
        .with_min_len(128)
        .fold(
            || [E8W::zero(); 8],
            |mut s, i| {
                let (o, e) = (occ[i] >> 4, E8::splat(ec[i]));
                for g in 0..nb {
                    if o >> g & 1 == 1 {
                        s[g] += load8(rows[2], nb * i + g).mul_wide(e)
                    }
                }
                s
            },
        )
        .reduce(|| [E8W::zero(); 8], |a, b| crate::outer::arr::from_fn(|g| a[g] + b[g]));
    let mut v: [Vec<E>; 3] = [va, last(1), vc[..nb].iter().flat_map(|x| x.reduce().to_array()).collect()];
    // The rounds on the low addresses, of degree 3 with the weight inside: the prover sends c0, c2 and c3.
    let fold = |v: &mut Vec<E>, r: E| {
        let h = v.len() / 2;
        for i in 0..h {
            v[i] = v[i] + r * (v[i] + v[i + h])
        }
        v.truncate(h)
    };
    for k in (0..lw).rev() {
        let h = 1usize << k;
        let mut cf = [E::ZERO; 4];
        for i in 0..h {
            let (w0, dw) = (w[i], w[i] + w[i + h]);
            let (a0, da, b0, db, c0, dc) = (
                v[0][i],
                v[0][i] + v[0][i + h],
                v[1][i],
                v[1][i] + v[1][i + h],
                v[2][i],
                v[2][i] + v[2][i + h],
            );
            let p = [a0 * b0 + c0, a0 * db + b0 * da + dc, da * db];
            cf[0] += w0 * p[0];
            cf[2] += w0 * p[2] + dw * p[1];
            cf[3] += dw * p[2];
        }
        let r = tr.round(&[cf[0], cf[2], cf[3]], 4);
        rx[k] = r;
        v.iter_mut().for_each(|x| fold(x, r));
        fold(&mut w, r);
    }
    (rx, [v[0][0], v[1][0], v[2][0]])
}
/// prove on a trace, with the trace's own occupancy.
pub fn prove_trace(t: &super::context::Trace, tr: &mut Prover) -> RowClaim<E> {
    prove(t.lay.m(), t.row_values(), &t.occ, tr)
}
/// The weights of the eight words of a block: word i has Y^(i mod ED) times 1, tau_0 or tau_1 by i / ED.
pub fn stmt_low(tau: &[E]) -> [E; 8] {
    core::array::from_fn(|i| E::basis(i % ED) * [E::ONE, tau[0], tau[1]][i / ED])
}
