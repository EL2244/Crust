//! The second stage: polynomials of high degree modulo p, by baby steps and giant steps on three levels.
use super::*;
use crate::bgv::Job;
use std::collections::HashMap;

/// How to evaluate a polynomial of degree at most 6 s, where s = 8 b.
///
/// With G_j = x^(s j), the value is Q_0 + Q_1 G_1 + Q_2 G_2 + Q_3 G_3 + (Q_4 + Q_5 G_1 + c G_2) G_4, where c
/// is the coefficient of x^(6 s). Each Q_j has degree below s. It sums x^(b i), for i < 8, times a *leaf*,
/// which is a linear combination of the powers x^r with r < b.
pub struct Plan {
    b: usize,
    /// An odd polynomial needs the odd powers alone in its leaves.
    odd: bool,
    /// Powers of two come from repeated squaring. Each recipe (e, a, b) forms another power as x^e = x^a x^b.
    recipes: &'static [(usize, usize, usize)],
}

/// Odd polynomials of degree up to 767.
pub const ODD_767: Plan = Plan {
    b: 16,
    odd: true,
    recipes: &[
        (3, 1, 2),
        (5, 1, 4),
        (7, 3, 4),
        (9, 1, 8),
        (11, 3, 8),
        (13, 5, 8),
        (15, 7, 8),
        (48, 32, 16),
        (80, 64, 16),
        (96, 64, 32),
        (112, 64, 48),
        (384, 256, 128),
    ],
};

/// All polynomials of degree up to 384.
pub const ALL_384: Plan = Plan {
    b: 8,
    odd: false,
    recipes: &[
        (3, 1, 2),
        (5, 1, 4),
        (6, 2, 4),
        (7, 3, 4),
        (24, 16, 8),
        (40, 32, 8),
        (48, 32, 16),
        (56, 32, 24),
        (192, 128, 64),
    ],
};

/// The levels at which the last sum, the sums Q_4 + Q_5 G_1 and Q_0, and Q_1 to Q_5 take their inputs.
const LAST_SUM: usize = EVALUATED + 1;
const INNER_SUM: usize = EVALUATED + 2;
const NODES: usize = EVALUATED + 3;

impl Plan {
    /// The exponents r > 0 that the leaves read.
    fn babies(&self) -> Vec<usize> {
        (1..self.b).filter(|r| !self.odd || r % 2 == 1).collect()
    }

    /// The highest level at which each power is read in a product other than a squaring. A recipe forms its
    /// power just one level above that, where it is cheapest. A squaring runs at the level of its input.
    fn levels(&self) -> HashMap<usize, usize> {
        let (mut need, s) = (HashMap::new(), 8 * self.b);
        let mut reads: Vec<(usize, usize)> = self.babies().into_iter().map(|r| (r, NODES)).collect();
        reads.extend((1..8).map(|i| (self.b * i, NODES)));
        reads.extend([(s, INNER_SUM), (2 * s, LAST_SUM), (3 * s, LAST_SUM), (4 * s, LAST_SUM)]);
        let raise = |need: &mut HashMap<usize, usize>, e: usize, level: usize| {
            let old = need.entry(e).or_insert(level);
            *old = level.max(*old);
        };
        for (e, level) in reads {
            raise(&mut need, e, level);
        }
        for &(e, a, b) in self.recipes.iter().rev() {
            let level = need[&e] + 1;
            raise(&mut need, a, level);
            raise(&mut need, b, level);
        }
        need
    }
}

impl Circuit {
    /// The polynomial with the coefficients c at x, at level 18 with the factor 1.
    pub(super) fn polynomial(&self, x: Ciphertext, c: &[u64], plan: &Plan) -> Ciphertext {
        let (cx, key, b, s) = (&self.cx, &self.keys[RELINEARIZE], plan.b, 8 * plan.b);
        let coefficient = |e: usize| c.get(e).copied().unwrap_or(0);

        let (need, mut powers) = (plan.levels(), HashMap::from([(1, x)]));
        for e in (0..(4 * s).ilog2()).map(|i| 1 << i) {
            powers.insert(2 * e, cx.mul(&powers[&e], &powers[&e], key, 1));
        }
        for &(e, a, b) in plan.recipes {
            let (a, b) = (&powers[&a], &powers[&b]);
            powers.insert(e, cx.mul_sum(&[(a, b)], None, need[&e] + 1, mul_p4(a.factor, b.factor), key, 1));
        }

        // The factor that a term needs so that its product with x^e has the given factor.
        let beside = |factor: u64, e: usize| over(factor, powers[&e].factor);
        let babies = plan.babies();
        let base: Vec<&Ciphertext> = babies.iter().map(|r| &powers[r]).collect();
        // The leaves of Q_j at a level, for the given factor after its modulus switch.
        let leaves = |j: usize, level: usize, factor: u64| {
            let before = mul_p4(factor, dropped(level, 1));
            let leaf = |i: usize, factor: u64| -> Job {
                let at = s * j + b * i;
                (babies.iter().map(|r| coefficient(at + r)).collect(), coefficient(at), level, factor)
            };
            Vec::from_iter((1..8).map(|i| leaf(i, beside(before, b * i))).chain([leaf(0, before)]))
        };
        let in_last = dropped(LAST_SUM, 1);
        let in_inner = mul_p4(beside(in_last, 4 * s), dropped(INNER_SUM, 1));
        let mut groups = vec![leaves(0, INNER_SUM, in_last)];
        groups.extend([1, 2, 3].map(|j| leaves(j, NODES, beside(in_last, s * j))));
        groups.extend([leaves(4, NODES, in_inner), leaves(5, NODES, beside(in_inner, s))]);
        let right = Vec::from_iter((1..8).map(|i| &powers[&(b * i)]));
        let sums = cx.leaf_products(&base, &right, &groups);
        let q: Vec<_> = sums.into_par_iter().map(|sum| cx.relinearize(sum, key, 1)).collect();
        let mut q = q.into_iter();
        let [q0, q1, q2, q3, mut q4, q5] = std::array::from_fn(|_| q.next().expect("six sums"));

        // A term of degree 6 s is G_2 G_4.
        if coefficient(6 * s) != 0 {
            q4 = cx.lincomb(&[&q4, &powers[&(2 * s)]], &[1, coefficient(6 * s)], 0, INNER_SUM, in_inner);
        }
        let inner = cx.mul_sum(&[(&q5, &powers[&s])], Some(&q4), INNER_SUM, in_inner, key, 1);
        let giants = [1, 2, 3, 4].map(|j| &powers[&(s * j)]);
        let terms: Vec<_> = [&q1, &q2, &q3, &inner].into_iter().zip(giants).collect();
        cx.mul_sum(&terms, Some(&q0), LAST_SUM, in_last, key, 1)
    }
}
