//! The fold of claims in a circuit (aggregate-proof-system.md, section 8).
use super::context::Ctx;

use super::hash::NO_SALT;
use super::hash::Salt;
use super::layout::Stack;
use super::ledger::Ledger;
use super::system::Claim;
use super::system::Format;
use super::transcript::Prover;
use super::transcript::Verifier;
use crate::outer::field::*;

/// The coordinates in the order in which they are bound.
pub fn order(st: &Stack) -> impl Iterator<Item = usize> + use<> {
    (0..st.mu).rev().chain((st.mu..st.mu + st.m).rev()).chain((st.mu + st.m..st.vars()).rev())
}

/// The coordinates that take no round, since every claim has one constant there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fixed {
    /// Column coordinates from this one on are 0.
    pub cols: usize,
    /// Row coordinates from this one on are 0.
    pub rows: usize,
    /// This many top coordinates of the table number are 1.
    pub types: usize,
}
impl Fixed {
    /// No coordinate is fixed.
    pub const NONE: Self = Self { cols: usize::MAX, rows: usize::MAX, types: 0 };
    /// The constant at coordinate `k`, if it is fixed.
    pub fn at(&self, st: &Stack, k: usize) -> Option<u64> {
        assert!(self.types <= st.lty && k < st.vars());
        if k < st.mu {
            (k >= self.cols).then_some(0)
        } else if k < st.mu + st.m {
            (k - st.mu >= self.rows).then_some(0)
        } else {
            (k + self.types >= st.vars()).then_some(1)
        }
    }
}
/// The free coordinates in the order in which they are bound.
pub fn order_fixed(st: &Stack, fixed: Fixed) -> impl Iterator<Item = usize> + use<> {
    let st = *st;
    order(&st).filter(move |&k| fixed.at(&st, k).is_none())
}

/// What the fold's prover starts from.
pub struct Begun {
    /// The transcript, after the claims.
    pub tr: Prover,
    /// The fixed coordinates.
    pub fixed: Fixed,
}
/// Gives the prover's words of a fold.
pub trait AccProver: FnOnce(&[Claim<E>], Begun) -> Vec<u64> {}
impl<F: FnOnce(&[Claim<E>], Begun) -> Vec<u64>> AccProver for F {}
/// The prover of a run that only records a circuit.
pub fn no_proof(_: &[Claim<E>], _: Begun) -> Vec<u64> {
    Vec::new()
}
/// The prover's transcript after the count, the key and the claims.
pub fn begin_salted(tag: u64, salt: &Salt, key: &[u64], claims: &[Claim<E>]) -> Prover {
    let mut pr = Prover::salted(tag, salt);
    assert!(claims.len() >> 16 == 0);
    pr.absorb(&[claims.len() as u64]);
    pr.absorb(key);
    for (q, v) in claims {
        let mut l: Vec<E> = q.iter().rev().copied().collect();
        l.push(*v);
        for g in l.chunks(Format::PER) {
            pr.boundary();
            for e in g {
                pr.absorb(&e.0)
            }
        }
    }
    pr
}

/// Folds the claims and ties the result to the accumulator of the circuit's statement. The transcript's tag
/// is `level` XOR 1. `key` holds the system's key and the words after it.
pub fn fold_acc_fixed<C: Ctx>(
    st: &Stack,
    c: &mut C,
    level: &C::V,
    fixed: Fixed,
    key: &[C::V],
    claims: &[Claim<C::V>],
    acc_proof: impl AccProver,
) {
    assert!(!claims.is_empty() && claims.iter().all(|x| x.0.len() == st.vars()));
    // No round reads a fixed coordinate, so a claim with another value there would pass. The builder refuses
    // such a claim.
    let constant = |k: usize| fixed.at(st, k).map(|x| c.ck(x));
    let held = (0..st.vars()).all(|k| constant(k).is_none_or(|x| claims.iter().all(|p| p.0[k] == x)));
    let mut q: Vec<C::V> = (0..st.vars()).map(|k| constant(k).unwrap_or_else(|| c.zero())).collect();
    c.check(held, "fold: a fixed coordinate");
    c.note_fold(super::context::Fold { claims: claims.len(), st: *st, held });
    c.scope("fold", |c| {
        let tag = c.add(level, &c.one());
        let vals: Vec<Claim<E>> =
            claims.iter().map(|(q, v)| (q.iter().map(|x| c.val(x)).collect(), c.val(v))).collect();
        let kw: Vec<u64> = key.iter().map(|x| c.valk(x)).collect();
        let salt: Salt = c.salt().map_or(NO_SALT, |s| core::array::from_fn(|i| c.valk(&s[i])));
        // A level out of range has no transcript, and the run fails.
        let tv = c.valk(&tag);
        c.check(tv < super::hash::TAG_BOUND, "level");
        let words = if tv < super::hash::TAG_BOUND {
            acc_proof(&vals, Begun { tr: begin_salted(tv, &salt, &kw, &vals), fixed })
        } else {
            Vec::new()
        };
        let mut tr = Verifier::new(c, &words, &tag);
        let j = c.ck(claims.len() as u64);
        tr.absorb(c, &j);
        for x in key {
            tr.absorb(c, x)
        }
        tr.boundary(c);
        // The absorbed lanes stand for the claims from here on.
        const PER: usize = Format::PER;
        let a = st.vars();
        let n = a + 1;
        let calls = n.div_ceil(PER);
        let got: Vec<Vec<C::V>> = c.each("fold absorb", claims.len() * calls, |c, i| {
            let ((q, v), g) = (&claims[i / calls], i % calls);
            let l = (PER * g..n.min(PER * g + PER))
                .map(|e| {
                    let x = if e < a { &q[a - 1 - e] } else { v };
                    let y = if e < a { vals[i / calls].0[a - 1 - e] } else { vals[i / calls].1 };
                    let w: Vec<C::V> = y.0.iter().map(|&y| tr.absorb_free(c, y)).collect();
                    let w = c.join(&w);
                    c.assert_eq(&w, x, "fold claim");
                    w
                })
                .collect();
            tr.boundary(c);
            l
        });
        let lists: Vec<Vec<C::V>> = got.chunks(calls).map(|g| g.concat()).collect();
        let gamma = tr.chal(c);
        let horner = |c: &mut C, xs: Vec<C::V>| {
            xs.into_iter()
                .rev()
                .reduce(|a, x| {
                    let t = c.mul(&a, &gamma);
                    c.add(&t, &x)
                })
                .unwrap()
        };
        let mut claim = horner(c, lists.iter().map(|l| l[a].clone()).collect());
        let mut rs = Vec::new();
        c.each("fold round", order_fixed(st, fixed).count(), |c, _| {
            claim = super::opening::round(c, &mut tr, &claim, &mut rs)
        });
        for (k, r) in order_fixed(st, fixed).zip(rs) {
            q[k] = r
        }
        let v = tr.read_e(c);
        tr.boundary(c);
        let (q, v) = tie_acc(c, &(q, v));
        let free: Vec<usize> = (0..a).filter(|&k| fixed.at(st, a - 1 - k).is_none()).collect();
        let steps = free.len().div_ceil(PER);
        let mut e = c.one();
        let ws: Vec<C::V> = c
            .each("fold eq", claims.len() * steps, |c, i| {
                let (j, g) = (i / steps, i % steps);
                if g == 0 {
                    e = c.one()
                }
                for &k in &free[PER * g..free.len().min(PER * g + PER)] {
                    let f = c.eq1(&lists[j][k], &q[a - 1 - k]);
                    e = c.mul(&e, &f)
                }
                e.clone()
            })
            .into_iter()
            .skip(steps - 1)
            .step_by(steps)
            .collect();
        let w = horner(c, ws);
        c.assert_mul(&w, &v, &claim, "fold")
    })
}
fn tie_acc<C: Ctx>(c: &mut C, cl: &Claim<C::V>) -> Claim<C::V> {
    let a = cl.0.len();
    let mut w = c.each("acc out", a + 1, |c, i| {
        let x = if i < a { &cl.0[a - 1 - i] } else { &cl.1 };
        let w: Vec<C::V> = (0..ED)
            .map(|k| {
                let y = c.val(x).0[k];
                c.stmt_word(Format::acc_word(i) + k, y)
            })
            .collect();
        let j = c.join(&w);
        c.assert_eq(&j, x, "accumulator");
        j
    });
    let f = Format { acc_vars: a, payload: 0 };
    c.scope("acc pad", |c| {
        for i in (Format::ACC..f.payload_at()).filter(|&i| f.is_pad(i)) {
            let x = c.stmt_word(i, 0);
            c.assert_zero_k(&x, "accumulator")
        }
    });
    let v = w.pop().unwrap();
    w.reverse();
    (w, v)
}

/// The round errors of a fold of `j` claims. A fold with fixed coordinates runs fewer rounds.
pub fn ledger(l: &mut Ledger, st: &Stack, j: usize) {
    if j > 1 {
        l.round_list("fold gamma", (j - 1) as f64, 1.0)
    }
    for k in order(st) {
        l.round_list(format!("fold round {k}"), 2.0, 1.0)
    }
}
