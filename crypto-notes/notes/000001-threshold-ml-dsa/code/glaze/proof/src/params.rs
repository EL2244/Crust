//! Parameter sets and their soundness. The counts of queries, of degree tests and of repetitions follow from the
//! bounds of SmallWood [Feneuil and Rivain, ePrint 2025/1085], as its first version numbers them inside CAPSS
//! [Feneuil and Rivain, ePrint 2025/061]: Theorem 1 for the degree test, Theorem 3 for the opened positions, and
//! Theorem 7 for the random combination and the points. All polynomials are committed with the block, before the
//! toss, so they are fixed only where the degree test's agreement set has more than its degree bound plus one points;
//! otherwise the opened positions must all fall in that set. This allows one point more than Theorem 3 and
//! Lemma P of the proof need, as a margin. Each bound is for one query of the Fiat-Shamir
//! transform; a cheater with Q hash calls wins with chance at most Q times the largest.

use crate::field::P;
use crate::lppc::{DEGREE, Frame};
use crate::relation::Layout;

/// The parameters of one argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// Bits of soundness against a classical prover, per hash call.
    pub lambda: u32,
    /// Bytes of a digest: at least twice the bits of soundness.
    pub hash_bytes: usize,
    /// Bytes of the salt of a leaf.
    pub salt_bytes: usize,
    /// Entries in a row of the witness.
    pub s: usize,
    /// Points at which the IOP's polynomials are evaluated.
    pub lp: usize,
    /// Repetitions of the random combination of constraints.
    pub rho: usize,
    /// Coefficients in a column of a polynomial's matrix.
    pub mu: usize,
    /// Layers of the stacked matrix.
    pub beta: usize,
    /// The coset of the commitment has 2^log_n points.
    pub log_n: u32,
    /// Opened positions.
    pub queries: usize,
    /// Polynomials of the degree test.
    pub eta: usize,
    /// Bits of proof of work before the positions are drawn.
    pub grind: u32,
    /// Digits of kappa_1..kappa_127.
    pub kappa_digits: usize,
}

/// log2 of the binomial coefficient (n choose k).
pub fn log2_binom(n: u64, k: u64) -> f64 {
    if k > n {
        return f64::NEG_INFINITY;
    }
    let k = k.min(n - k);
    let mut acc = 0.0;
    for i in 0..k {
        acc += ((n - i) as f64 / (i + 1) as f64).log2();
    }
    acc
}

/// log2 of P, rounded down, so that no bound is overstated.
pub const LOG_P: f64 = 43.905_481;

/// The degree bounds of the committed polynomials: the witness rows, then rho masks of Q1, then rho of Q2.
pub fn degrees(p: &Params) -> Vec<usize> {
    let l = Layout::new(p.s, p.kappa_digits);
    let fr = Frame::new(p.s, p.lp);
    let mut d = vec![fr.dw; l.rows];
    for _ in 0..p.rho {
        d.push(fr.d1);
    }
    for _ in 0..p.rho {
        d.push(fr.dgl);
    }
    d
}

/// The columns of a layer of the commitment.
pub fn columns(p: &Params) -> usize {
    let mut nu = 0;
    for d in degrees(p) {
        nu += (d + 1).saturating_sub(p.lp).max(1).div_ceil(p.mu);
    }
    nu.div_ceil(p.beta)
}

/// The soundness of each step, in bits: -log2 of the chance that one hash call yields a false pass.
#[derive(Clone, Copy, Debug)]
pub struct Soundness {
    /// The random combination of constraints.
    pub combination: f64,
    /// The evaluation of the IOP's relations at lp random points.
    pub points: f64,
    /// The degree test.
    pub degree_test: f64,
    /// The opened positions, with the proof of work.
    pub positions: f64,
}

impl Soundness {
    /// The least of the bounds.
    pub fn bits(&self) -> f64 {
        self.combination.min(self.points).min(self.degree_test).min(self.positions)
    }
}

/// The bounds for a parameter set.
pub fn soundness(p: &Params) -> Soundness {
    let fr = Frame::new(p.s, p.lp);
    let nc = columns(p) as u64;
    let n = 1u64 << p.log_n;
    let q = p.queries as u64;
    let drel = (DEGREE * fr.dw).max(fr.dgl) as u64;
    // Points are drawn from the field less the numbers below 2^20.
    let points = log2_binom(P - (1 << 20), p.lp as u64) - log2_binom(drel, p.lp as u64);
    // A false opening passes only if all q positions fall in a set of at most nc + q points: the agreement set of a
    // degree test that fixes no polynomial, or the points where a false combination meets the true one.
    let positions = log2_binom(n, q) - log2_binom(nc + q, q) + p.grind as f64;
    Soundness {
        combination: p.rho as f64 * LOG_P,
        points,
        degree_test: p.eta as f64 * LOG_P - log2_binom(n, nc + q + 1),
        positions,
    }
}

impl Params {
    /// The parameters for lambda bits with the given shape, with the least counts of repetitions, points, queries and
    /// degree tests that reach lambda bits. The proof covers the two sets below and no other shape.
    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    fn derive(
        lambda: u32,
        s: usize,
        mu: usize,
        beta: usize,
        log_n: u32,
        grind: u32,
        kappa_digits: usize,
    ) -> Params {
        let l = lambda as f64;
        let mut p = Params {
            lambda,
            hash_bytes: (2 * lambda as usize).div_ceil(8),
            salt_bytes: (lambda as usize).div_ceil(8),
            s,
            lp: 1,
            rho: (l / LOG_P).ceil() as usize,
            mu,
            beta,
            log_n,
            queries: 1,
            eta: 1,
            grind,
            kappa_digits,
        };
        while soundness(&p).points < l {
            p.lp += 1;
        }
        assert!(p.lp <= mu);
        while soundness(&p).positions < l {
            p.queries += 1;
        }
        while soundness(&p).degree_test < l {
            p.eta += 1;
        }
        p
    }

    /// The set for 192 bits. A test finds its counts again by derive, so that no call reads floating point.
    pub const fn level192() -> Params {
        Params {
            lambda: 192,
            hash_bytes: 48,
            salt_bytes: 24,
            s: 16,
            lp: 6,
            rho: 5,
            mu: 16,
            beta: 4,
            log_n: 13,
            queries: 27,
            eta: 20,
            grind: 12,
            kappa_digits: 3,
        }
    }

    /// The set for 228 bits, with digests of 64 bytes and salts of 32.
    pub const fn level228() -> Params {
        let p = Params::level192();
        Params { lambda: 228, hash_bytes: 64, salt_bytes: 32, lp: 7, rho: 6, queries: 32, eta: 22, ..p }
    }

    /// Whether these are the numbers of one of the two sets. block_commit, leaf, prove, verify and the two forms with a
    /// cap refuse others.
    pub fn known(&self) -> bool {
        *self == Params::level192() || *self == Params::level228()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_sets_have_the_least_counts_for_their_bits() {
        let wide = |p: Params| Params { hash_bytes: 64, salt_bytes: 32, ..p };
        assert_eq!(Params::level192(), Params::derive(192, 16, 16, 4, 13, 12, 3));
        assert_eq!(Params::level228(), wide(Params::derive(228, 16, 16, 4, 13, 12, 3)));
        assert_ne!(
            Params::level228(),
            Params { lambda: 228, ..wide(Params::derive(240, 16, 16, 4, 13, 12, 3)) }
        );
    }
}
