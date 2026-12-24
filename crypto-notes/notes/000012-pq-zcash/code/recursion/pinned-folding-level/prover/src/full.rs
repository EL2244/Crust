//! Steps 1 to 4 for the full block, as in the baseline's prover.
use crate::block::{left, trace_full};
use crate::channel::*;
use crate::circuit::Witness;
use crate::prove::Front;
use crate::shape::Shape;
use prover::block::{lagrange, RW};
use prover::field::*;
use prover::prove::skip_msg;
use prover::verify::{dot_w, fixed_r, skip_rows, P_SKIP};
use rayon::prelude::*;

/// Fills the blocks, and returns the columns A z and B z, eight blocks interleaved.
pub fn trace(sh: &Shape, wit: &mut Witness) -> Vec<u64> {
    let st = sh.stride();
    let mut ab = vec![0u64; wit.used.div_ceil(8) * 2 * RW * 8];
    wit.w.par_chunks_mut(8 * st).zip(ab.par_chunks_mut(2 * RW * 8)).enumerate().for_each(|(g, (w, o))| {
        let (mut a, mut b) = ([0; RW], [0; RW]);
        for l in (0..8).filter(|l| 8 * g + l >= sh.zb()) {
            trace_full(sh.kind(), &mut w[l * st..(l + 1) * st], &mut a, &mut b);
            for j in 0..RW {
                (o[8 * j + l], o[8 * (RW + j) + l]) = (a[j], b[j]);
            }
        }
    });
    ab
}
/// The dot-product lane, with a and c divided by the weight that the fixed values give its index.
pub fn dot_lane(ab: &[(F, F)]) -> Vec<Gate> {
    let w: Vec<u64> = (0..8).map(dot_w).collect();
    let row = |g: &[(F, F)]| -> Vec<Gate> {
        let s = g.iter().fold(F::ZERO, |s, x| s + x.0 * x.1).mulk(w[0]);
        g.iter().enumerate().map(|(i, x)| [x.0.mulk(w[i]), x.1, if i == 0 { s } else { F::ZERO }]).collect()
    };
    ab.par_chunks(8).flat_map_iter(row).collect()
}

pub fn front(ch: &mut Channel, sh: &Shape, wit: &Witness, ab: Vec<u64>) -> Option<Front> {
    let (nb, ln) = (sh.nb, sh.lanes);
    let mut r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).collect();
    let mut p = ch.challenge();
    for _ in 0..sh.ng() {
        r.push(p);
        p = p.sq();
    }
    let mu = powers_of(p, ln + 1);
    let mut eh = eq_table(&r[6..], F::ONE);
    let common = |b: usize| (b..6).fold(1, |s, i| kmul(s, 1 ^ fixed_r(i)));
    // step 1; the blocks of the zone have no bits
    let (groups, skip) = (ab.len() / (2 * RW * 8), sh.zb() / 8);
    let three: Vec<F> = (8 * skip..8 * groups).flat_map(|b| [eh[4 * b], eh[4 * b + 1], eh[4 * b + 2]]).collect();
    let quotient: Vec<F> = skip_msg(&ab[skip * 2 * RW * 8..], &three).iter().map(|e| e.mulk(common(0))).collect();
    ch.note(P_SKIP..P_SKIP + 63, F::ONE);
    let pad = |k: usize| ch.pads.get(P_SKIP + k).copied().unwrap_or(F::ZERO);
    let z = ch.send(&(0..63).map(|k| quotient[k] + pad(k)).collect::<Vec<_>>());
    let s6 = z + z.frob(2) + z.frob(4) + z.frob(6);
    (!s6.is_zero()).then_some(())?;
    let (mut claim, mut p) = (F::ZERO, s6);
    for k in 0..63 {
        claim += p * quotient[k];
        ch.weigh(&[(P_SKIP + k, F::ZERO)], &[p]);
        p = p * z;
    }
    // step 2; in the first six rounds each fold is fused with the next message
    let map = LinMap::new(&lagrange(z));
    let message = |c: &[Gate], b: usize, e: &F, s: &mut Vec<Wide>| {
        let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
        for (i, p) in c.chunks_exact(2).enumerate() {
            let ((u, w), k) = (pair(p), 1u64 << (i << (b + 1)));
            s0.acc(u.widek(k));
            s2.acc(w.widek(k));
        }
        s[0].acc(s0.red().wide(e));
        s[1].acc(s2.red().wide(e));
    };
    let zero = || vec![Wide::zero(); 2];
    let mut v: Vec<Gate> = zeroed(groups * 8 * RW);
    let fill = |mut s: Vec<Wide>, (g, c): (usize, &mut [Gate])| {
        let o = (g / 24) * 2 * RW * 8 + 512 * (g % 3) + g / 3 % 8;
        for (j, e) in c.iter_mut().enumerate() {
            let (a, b) = (ab[o + 8 * j], ab[o + 8 * (j + RW)]);
            *e = [map.word(0, a), map.word(0, b), map.word(0, a & b)];
        }
        message(c, 0, &eh[g % 3 + 4 * (g / 3)], &mut s);
        s
    };
    let mut next = v.par_chunks_mut(64).with_min_len(24).enumerate().fold(zero, fill).reduce_with(wide_sum).unwrap();
    drop(ab);
    let mut dots = dot_lane(&wit.ab[ln]);
    let (mut x, mut tables): (Vec<F>, Vec<Vec<Gate>>) = (vec![], vec![]);
    for b in 0..nb + 8 {
        let mut h = [F::ZERO; 2];
        if b < 6 {
            let add = |mut s: Vec<Wide>, (c, e): (&[Gate], &F)| {
                message(c, b, e, &mut s);
                s
            };
            let g = if b < 3 { zero() } else { dots.par_chunks(64 >> b).with_min_len(256).zip(&eh).fold(zero, add).reduce(zero, wide_sum) };
            h = [0, 1].map(|i| (next[i].red() + mu[ln + 1] * g[i].red()).mulk(common(b + 1)));
        } else {
            if b == 6 {
                tables.push(v.chunks(3).flat_map(|c| [c[0], c[1], c[2], [F::ZERO; 3]]).collect());
                tables.extend(wit.ab[..ln].iter().map(|l| l.par_iter().map(|&(a, b)| [a, b, a * b]).collect()));
                tables.push(std::mem::take(&mut dots));
                tables.iter_mut().filter(|t| t.is_empty()).for_each(|t| t.push([F::ZERO; 3]));
            }
            eh = eh.chunks(2).map(|p| p[0] + p[1]).collect();
            for (t, m) in tables.iter().zip(&mu) {
                let s = gate_message(t, &eh);
                h = [h[0] + *m * s[0], h[1] + *m * s[1]];
            }
        }
        let c = ch.eq_round(r[b], &mut claim, h)?;
        x.push(c);
        if b < 6 {
            let mut u: Vec<Gate> = zeroed(v.len() / 2);
            let step = |mut s: Vec<Wide>, (g, (o, i)): (usize, (&mut [Gate], &[Gate]))| {
                for (e, p) in o.iter_mut().zip(i.chunks_exact(2)) {
                    *e = std::array::from_fn(|k| p[0][k] + c * (p[0][k] + p[1][k]));
                }
                if b < 5 {
                    message(o, b + 1, &eh[g % 3 + 4 * (g / 3)], &mut s);
                }
                s
            };
            next = u
                .par_chunks_mut(32 >> b)
                .zip(v.par_chunks(64 >> b))
                .with_min_len(64)
                .enumerate()
                .fold(zero, step)
                .reduce_with(wide_sum)
                .unwrap();
            v = u;
            if b >= 3 {
                dots = fold_gates(&dots, c);
            }
        } else {
            tables.iter_mut().for_each(|t| *t = fold_gates(t, c));
        }
    }
    let ev = tables.iter().flat_map(|t| [t[0][0], t[0][1]]).collect();
    let alpha = ch.products(ev, &mu, |a| operand_weights(&powers_of(a, 5 + 3 * ln), ln))?;
    let ap = powers_of(alpha, 5 + 3 * ln);
    let mut bits = vec![F::ZERO; 1 << 14];
    for (c, w) in left(sh.kind(), [ap[1], ap[2], F::ONE], 0, &skip_rows(z, &x[..8])) {
        bits[c as usize] = w;
    }
    Some(Front::new(ch, sh, &ap, &mu, &x[3..6], &x[..3], &x[6..], &x[8..], bits, F::ONE))
}
