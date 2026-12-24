//! The front end run interactively on pseudorandom challenges (coins) of at most 64 bits, with the last claim evaluated
//! directly on the witness. On short coins the prover cheats.
use crate::circuit::*;
use crate::front::*;
use prover::field::F;
use prover::verify::dot;
use stamp::{recursion::Agg, Tower};

const GRID: &str = "14,14/11,11,11";

/// the element of E for a coin
fn embed(x: u64) -> F {
    F([x, 0, 1 << 63])
}

/// multiplies a polynomial (lowest coefficient first) by T + x
fn times_root(p: &mut Vec<F>, x: F) {
    p.insert(0, F::ZERO);
    for i in 0..p.len() - 1 {
        let u = p[i + 1] * x;
        p[i] += u;
    }
}

fn horner(p: &[F], x: F) -> F {
    p.iter().rev().fold(F::ZERO, |s, c| s * x + *c)
}

/// the polynomial e of degree below 63 with vanish * e + err = 0 on the first 63 coins, by Newton's interpolation
fn skip_error(err: F) -> Vec<F> {
    let (mut e, mut basis) = (vec![F::ZERO; 63], vec![F::ONE]);
    for x in (0..63).map(embed) {
        let c = (err * vanish(x).inv() + horner(&e, x)) * horner(&basis, x).inv();
        e.iter_mut().zip(&basis).for_each(|(a, b)| *a += c * *b);
        times_root(&mut basis, x);
    }
    e
}

impl BaseLayer {
    /// Runs the rounds with coins of the given length. Below 64 bits the prover claims false public values and puts the
    /// roots of every error polynomial on coins. Returns (hit, ok): hit[i] says that the error is gone after round i, and
    /// ok that the last claim differs from the truth by exactly the tracked error (zero at 64 bits).
    pub fn run(&self, t: &Tower, root: &[u64; 4], w: &Witness, bits: u32, mut state: u64) -> (Vec<bool>, bool) {
        let Some(mut public) = self.public(t, root, &w.seeds) else { return (vec![], false) };
        let mut coin = || {
            state = prover::hash::h(0, &[state; 4], &[1; 8])[0];
            embed(state >> (64 - bits))
        };
        let cheat = bits < 64;
        let mut lie = vec![F::ONE];
        if cheat {
            (0..public.values.len() as u64 - 1).for_each(|x| times_root(&mut lie, embed(x)));
            public.values.iter_mut().zip(&lie).for_each(|(p, e)| *p += *e);
        }
        let it = Instance::new(self, Grid::parse(GRID), public, [0; 32]);
        let rho = coin();
        let (mut err, mut hit) = (F::ZERO, vec![]);
        if cheat {
            err = dot(&lie, &it.group_weights(&it.powers(rho))[it.first_public_group()..]);
            hit.push(err.is_zero());
        }
        let (msgs, chals) = it.messages(&w.words, rho, &mut |stage, m| {
            let z = coin();
            if cheat {
                match stage {
                    Stage::Skip => {
                        let e = skip_error(err);
                        m.iter_mut().zip(&e).for_each(|(a, b)| *a += *b);
                        err += vanish(z) * horner(&e, z);
                    }
                    Stage::Digit(weights) => {
                        let roots = |y: F| (0..m.len() as u64).fold(F::ONE, |s, x| s * (y + embed(3 * x + 1)));
                        let at: Vec<F> = (0..=m.len() as u64).map(|i| roots(F::k(i))).collect();
                        let at_z = roots(z);
                        err = err * dot(weights, &at).inv();
                        m.iter_mut().zip(&at[1..]).for_each(|(a, b)| *a += err * *b);
                        err = err * at_z;
                    }
                    Stage::Tail(right) => {
                        let d = err * (right + embed(0)).inv();
                        m[0] += d;
                        err += d * (right + z);
                    }
                }
                hit.push(err.is_zero());
            }
            z
        });
        let r = it.reduce(rho, &chals, msgs[msgs.len() - 1][0]);
        let value = r.coef.iter().zip(&msgs).fold(r.constant, |s, (c, m)| s + dot(c, m));
        (hit, value + r.claim.eval(&w.words, self.stride()) == err)
    }

    /// honest messages on 64-bit coins: is the last claim true of the witness?
    pub fn holds(&self, t: &Tower, root: &[u64; 4], w: &Witness) -> bool {
        self.run(t, root, w, 64, 1).1
    }

    /// accumulation with registry t, tables with t2, last table with t3
    pub fn holds_mixed(&self, t: &Tower, t2: &Tower, t3: &Tower, a: &Agg, hook: Hook) -> bool {
        self.witness_mixed(t, t2, a, &hook).is_some_and(|w| self.holds(t3, &a.stmt, &w))
    }
}
