//! The prover's side of the transcript, its pads, and small helpers on tables.
use crate::prove::Hooks;
use crate::transcript::Transcript;
use prover::circuit::Cx;
use prover::field::*;
use prover::hash::V;
pub use prover::prove::{fold1, sc_msg};
use rayon::prelude::*;
use std::arch::x86_64::*;

/// The proof so far, and the weights of the pads that it has used.
pub struct Channel {
    pub c: Cx,
    pub tr: Transcript,
    pub proof: Vec<u64>,
    /// values of the pads (empty in a plain shape), their weights in the claim, and the order of use
    pub pads: Vec<F>,
    pub weights: Vec<F>,
    pub next_pad: Box<dyn FnMut() -> usize>,
    pub hooks: Hooks,
}
impl Channel {
    pub fn words(&mut self, w: &[u64]) {
        let o = self.proof.len();
        self.proof.extend(w);
        self.tr.fresh(&mut self.c, self.hooks.replay.get(o..o + w.len()).unwrap_or(w));
    }
    pub fn challenge(&self) -> F {
        self.tr.challenge().v
    }
    pub fn send(&mut self, e: &[F]) -> F {
        self.words(&e.iter().flat_map(|x| x.0).collect::<Vec<_>>());
        self.challenge()
    }
    /// the next n pads, as (place, value)
    pub fn take(&mut self, n: usize) -> Vec<(usize, F)> {
        (0..n)
            .map(|_| {
                if self.pads.is_empty() {
                    (0, F::ZERO)
                } else {
                    let p = (self.next_pad)();
                    (p, self.pads[p])
                }
            })
            .collect()
    }
    /// notes for tests that the next elements of the proof hold these pads, times k
    pub fn note(&mut self, places: impl Iterator<Item = usize>, k: F) {
        let o = self.proof.len();
        self.hooks.pads.extend(places.enumerate().map(|(i, p)| (o + 3 * i, p, k)));
    }
    pub fn weigh(&mut self, pads: &[(usize, F)], w: &[F]) {
        for (p, w) in pads.iter().zip(w).filter(|_| !self.pads.is_empty()) {
            self.weights[p.0] = *w;
        }
    }
    /// sends padded values; scale says whether the round multiplies the claim by its challenge
    pub fn padded(&mut self, e: &[F], scale: bool, weights: impl FnOnce(F) -> Vec<F>) -> F {
        let p = self.take(e.len());
        self.note(p.iter().map(|x| x.0), F::ONE);
        let x = self.send(&e.iter().zip(&p).map(|(a, b)| *a + b.1).collect::<Vec<_>>());
        for w in self.weights.iter_mut().filter(|_| scale) {
            *w = *w * x;
        }
        self.weigh(&p, &weights(x));
        x
    }
    /// A round as in step 2. h = (h0, h2), and h1 follows from the claim, which moves to the challenge.
    pub fn eq_round(&mut self, r: F, claim: &mut F, h: [F; 2]) -> Option<F> {
        let h1 = (*claim + h[0]) * (!r.is_zero()).then(|| r.inv())? + h[1];
        let x = self.padded(&[h1, h[1]], false, |x| vec![r + x, r + x * x]);
        *claim = h[0] + x * (h1 + x * h[1]);
        Some(x)
    }
    pub fn padded_round(&mut self, h: [F; 2]) -> F {
        self.padded(&h, true, |r| vec![F::ONE, r + r * r])
    }
    /// Steps 3 and 4 for pairs of operands ev with coefficients mu. Returns alpha, after which weight(alpha) gives the coefficients of the operands.
    pub fn products(&mut self, mut ev: Vec<F>, mu: &[F], weight: impl FnOnce(F) -> Vec<F>) -> Option<F> {
        let (cross, dots, mut l) = (self.take(2), self.take(ev.len()), F::ZERO);
        if !self.pads.is_empty() {
            let (mut m1, mut m2) = (cross[0].1, cross[1].1);
            for (q, m) in mu.iter().enumerate() {
                let (a, b) = (dots[2 * q].1, dots[2 * q + 1].1);
                m1 += *m * (ev[2 * q] * b + ev[2 * q + 1] * a);
                m2 += *m * a * b;
            }
            self.note(cross.iter().map(|x| x.0), F::ONE);
            l = self.send(&[m1, m2]);
            self.weigh(&cross, &[l, l * l]);
            for (e, d) in ev.iter_mut().zip(&dots) {
                *e += l * d.1;
            }
            (!l.is_zero()).then_some(())?;
        }
        self.note(dots.iter().map(|x| x.0), l);
        let alpha = self.send(&ev);
        self.weigh(&dots, &weight(alpha).iter().map(|w| l * *w).collect::<Vec<_>>());
        Some(alpha)
    }
    /// n plain rounds on the product of two tables; no challenge may be 0, nor 1 if not_one
    pub fn plain_rounds(&mut self, a: &mut Vec<F>, f: &mut Vec<F>, n: usize, not_one: bool) -> Option<Vec<F>> {
        let round = |_| {
            let r = self.send(&sc_msg(a, f));
            (*a, *f) = (fold1(a, r), fold1(f, r));
            (!r.is_zero() && !(not_one && r == F::ONE)).then_some(r)
        };
        (0..n).map(round).collect()
    }
}
pub fn powers_of(x: F, n: usize) -> Vec<F> {
    std::iter::successors(Some(F::ONE), |p| Some(*p * x)).take(n + 1).collect()
}
/// the coefficients of the operands in step 4
pub fn operand_weights(ap: &[F], lanes: usize) -> Vec<F> {
    (0..lanes + 2).flat_map(|q| if q == 0 { [ap[1], ap[2]] } else { [ap[3 * q], ap[3 * q + 1]] }).collect()
}
pub fn wide_sum(mut a: Vec<Wide>, b: Vec<Wide>) -> Vec<Wide> {
    a.iter_mut().zip(b).for_each(|(x, y)| x.acc(y));
    a
}
pub fn sum(mut a: Vec<F>, b: Vec<F>) -> Vec<F> {
    a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
    a
}
/// An entry (a, b, c) of the tables of a product gate.
pub type Gate = [F; 3];
/// a b + c at the first entry of a pair, and the product of the differences
#[inline(always)]
pub fn pair(p: &[Gate]) -> (F, F) {
    let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] };
    (p[0][0] * p[0][1] + p[0][2], (p[0][0] + q[0]) * (p[0][1] + q[1]))
}
pub fn fold_gates(v: &[Gate], x: F) -> Vec<Gate> {
    let f = |p: &[Gate]| std::array::from_fn(|i| p[0][i] + x * (p[0][i] + p.get(1).map_or(F::ZERO, |q| q[i])));
    v.par_chunks(2).with_min_len(1024).map(f).collect()
}
/// (h0, h2) of a table of gates under weights e on its pairs
pub fn gate_message(v: &[Gate], e: &[F]) -> [F; 2] {
    let add = |mut s: Vec<Wide>, (p, e): (&[Gate], &F)| {
        let (u, w) = pair(p);
        s[0].acc(u.wide(e));
        s[1].acc(w.wide(e));
        s
    };
    let s = v.par_chunks(2).with_min_len(1024).zip(e).fold(|| vec![Wide::zero(); 2], add).reduce(|| vec![Wide::zero(); 2], wide_sum);
    [s[0].red(), s[1].red()]
}
/// Entry width i + j is the sum over r < n of wt[r] times bit i of word j of record first + r step. Records have st words, a multiple of 8,
/// and those up to the next multiple of 64 must exist; width is at least st.
pub fn bit_sum(w: &[u64], st: usize, width: usize, first: usize, step: usize, wt: &[F], n: usize) -> Vec<F> {
    assert!(w.len() >= (first + (n.div_ceil(64) * 64 - 1) * step + 1) * st);
    let group = |mut o: Vec<F>, g: usize| unsafe {
        let map = LinMap::new(&wt[64 * g..64 * g + 64]);
        for j in (0..st).step_by(8) {
            let mut t: [V; 64] =
                std::array::from_fn(|u| _mm512_loadu_si512(w.as_ptr().add((first + (64 * g + u) * step) * st + j) as *const _));
            transpose64(&mut t);
            for i in 0..64 {
                let x: [u64; 8] = std::mem::transmute(t[i]);
                for l in 0..8 {
                    o[i * width + j + l] += map.word(0, x[l]);
                }
            }
        }
        o
    };
    (0..n.div_ceil(64)).into_par_iter().fold(|| vec![F::ZERO; 64 * width], group).reduce_with(sum).unwrap()
}
