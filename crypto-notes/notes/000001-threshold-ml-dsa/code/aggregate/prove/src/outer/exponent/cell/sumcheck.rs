//! The sumcheck rounds of the level of the cells over any transcript: rows, and the senders of rounds in the
//! forms that the verifier of round R3 reads.
use crate::outer::exponent_sums::Sum;
use crate::outer::exponent_sums::T4;
use crate::outer::exponent_sums::eval;
use crate::outer::exponent_sums::hsum4;
use crate::outer::exponent_sums::inv_all;
use crate::outer::exponent_sums::lerp;
use crate::outer::exponent_sums::psum;
use crate::outer::exponent_sums::scale_into;
use crate::outer::field::*;
use crate::outer::pool::Shared;
use crate::outer::simd::*;
use aggregate_simd::isa::*;

/// The prover's side of a transcript: what the rounds send and draw.
pub trait Tr {
    /// Sends elements.
    fn send_e(&mut self, e: &[E]);
    /// Draws a challenge.
    fn chal(&mut self) -> E;
    /// Draws n challenges.
    fn chals(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.chal()).collect()
    }
}

/// Sends the coefficients of a round of degree A with eq(p, .) factored out (pinv = 1/p), and returns the
/// challenge.
pub fn send_gruen<const A: usize>(tr: &mut impl Tr, claim: &mut E, pinv: E, t: T4) -> E {
    let c = coefs::<A>((*claim + t[0]) * pinv, t);
    tr.send_e(&c);
    let r = tr.chal();
    *claim = t[0] + c.iter().rev().fold(E::ZERO, |a, &x| (a + x) * r);
    r
}
/// The coefficients of a round of degree A from its values.
fn coefs<const A: usize>(d1: E, t: T4) -> Vec<E> {
    if A == 2 {
        vec![d1 + t[1], t[1]]
    } else {
        static K: std::sync::OnceLock<[u64; 2]> = std::sync::OnceLock::new();
        let [i2, i3] = *K.get_or_init(|| [kinv(2), kinv(3)]);
        let a = d1 + t[1];
        let b = (t[2] + t[0] + t[1].mul_k(16)).mul_k(i2);
        let c = (t[3] + t[0] + t[1].mul_k(17)).mul_k(i3);
        let c1 = a + b + c;
        let c3 = ((b + c1).mul_k(i2) + b + c).mul_k(i3);
        vec![c1, b + c + c3, c3, t[1]]
    }
}
/// Sends the values at 0 and infinity of a round of degree two with no factor eq, and returns the challenge.
pub fn send_plain(tr: &mut impl Tr, claim: &mut E, t: T4) -> E {
    tr.send_e(&t[..2]);
    let r = tr.chal();
    *claim = t[0] + r * (*claim + t[1] + r * t[1]);
    r
}
/// The lanes of v with index i and i ^ h exchanged.
#[inline(always)]
fn swap(v: E8, h: usize) -> E8 {
    let ix = K8::from_array(crate::outer::arr::from_fn(|i| (i ^ h) as u64));
    E8(crate::outer::arr::map(v.0, |k| K8(_mm512_permutexvar_epi64(ix.0, k.0))))
}
/// The rounds of sum over groups of sum_x [eq(p, x)] prod_a v_a(x), highest variable first. Returns the
/// challenges and the factors' values at the end.
///
/// # Safety
/// Each pointer of v points to len initialised vectors (at least one), the regions of all its pointers are
/// pairwise disjoint, and nothing else reads or writes them during the call: the rounds read and fold them in
/// place.
pub(crate) unsafe fn rows<const A: usize>(
    tr: &mut impl Tr,
    claim: &mut E,
    v: &[[Shared<E8>; A]],
    mut len: usize,
    eq: Option<(&[E], &mut [E8])>,
) -> (Vec<E>, Vec<[E; A]>) {
    // The table of eq is read and folded at indices below len / 2.
    assert!(len >= 1 && eq.as_ref().is_none_or(|(_, e)| e.len() >= len / 2), "eq holds len / 2 blocks");
    let n = len.trailing_zeros() as usize + 3;
    let mut pt = vec![E::ZERO; n];
    let (p, e) = match eq {
        Some((p, e)) => (Some(p), Some(Shared(e.as_mut_ptr()))),
        None => (None, None),
    };
    let pinv = p.map(inv_all);
    let ch = (48 / (v.len() * A)).max(2);
    let mut last: Option<E8> = None;
    assert!(A == 2 || pinv.is_some(), "a product of four factors has a weight");
    let mut send = |claim: &mut E, i: usize, t: T4| match &pinv {
        Some(q) => send_gruen::<A>(tr, claim, q[i], t),
        None => send_plain(tr, claim, t),
    };
    for i in (3..n).rev() {
        let h = len / 2;
        // SAFETY: every index below lies under the first len for v's regions (k + h < 2 h <= len, and j + len
        // with j < len after the first halving) and under len / 2 for e (asserted). The task of k writes v at
        // k and k + h and e at k, and its other reads lie at or above the bounds where no task writes in the
        // round.
        let t = psum(h, ch.max(h / 256), |s, t| unsafe {
            let mut acc = [Sum::zero(); 4];
            for k in s..t {
                if let (Some(e), true) = (e, last.is_some()) {
                    *e.at(k) += *e.at(k + h)
                }
                let (mut x, weigh) = ([Sum::zero(); 4], e.filter(|_| A != 4));
                for g in v {
                    let mut l: [[E8; 2]; A] = crate::outer::arr::from_fn(|a| {
                        crate::outer::arr::map([k, k + h], |j| match last {
                            Some(r) => {
                                let y = lerp(*g[a].at(j), *g[a].at(j + len), r);
                                *g[a].at(j) = y;
                                y
                            }
                            None => *g[a].at(j),
                        })
                    });
                    // Four sums cost more to weigh than one line.
                    if let (Some(e), 4) = (e, A) {
                        l[0] = [l[0][0] * *e.at(k), l[0][1] * *e.at(k)]
                    }
                    eval(if weigh.is_some() { &mut x } else { &mut acc }, &l, A);
                }
                if let Some(e) = weigh {
                    scale_into::<A>(&mut acc, &x, *e.at(k))
                }
            }
            hsum4(&acc)
        });
        pt[i] = send(claim, i, t);
        last = Some(E8::splat(pt[i]));
        len = h;
    }
    let mut s: Vec<[E8; A]> = v
        .iter()
        // SAFETY: index 0, and 1 after a round (len was at least 2 then), inside each region.
        .map(|g| g.map(|g| unsafe { last.map_or(*g.at(0), |r| lerp(*g.at(0), *g.at(1), r)) }))
        .collect();
    for i in (0..3).rev() {
        let h = 1 << i;
        let mut ww = p.map_or(vec![E::ONE; h], |p| eq_table(&p[..i]));
        ww.resize(8, E::ZERO);
        let (mut x, mut acc) = ([Sum::zero(); 4], [Sum::zero(); 4]);
        for g in &s {
            eval(&mut x, &crate::outer::arr::map(*g, |a| [a, swap(a, h)]), A)
        }
        scale_into::<A>(&mut acc, &x, E8::from_slice(&ww));
        pt[i] = send(claim, i, hsum4(&acc));
        let r = E8::splat(pt[i]);
        for g in s.iter_mut() {
            *g = crate::outer::arr::map(*g, |a| lerp(a, swap(a, h), r))
        }
    }
    (pt, s.iter().map(|g| g.map(|a| a.get(0))).collect())
}
