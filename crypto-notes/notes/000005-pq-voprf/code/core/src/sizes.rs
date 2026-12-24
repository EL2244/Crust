//! Lengths of keys and messages in bytes, from a suite's constants.

use crate::params::{Suite, DIGEST_BYTES, FP_BYTES, HW, MODE_PLAIN};

const fn words(bits: usize, n: usize) -> usize {
    (n * bits + 63) / 64
}

const fn ct_len(s: &Suite) -> usize {
    8 * (words(s.du, s.cts * s.n * s.deg) + words(s.dv, s.cts * s.m * s.deg))
}

/// A client proof without the Merkle siblings.
const fn client_fixed(s: &Suite) -> usize {
    let c = &s.client;
    let d1 = c.k + c.ell + 1;
    let head = HW + words(s.qb, c.eta * d1) + words(s.zb1, s.j1) + words(s.zb2, s.j2);
    8 * (head + c.mu * words(s.qb, 2 * s.e) + words(s.qb, s.e * d1) + 1 + words(s.qb, c.ell * (c.rows + s.e)))
}

const fn body_len(s: &Suite) -> usize {
    let tm = s.tau * s.m;
    8 * (HW + words(s.qb, s.n * s.m * s.deg) + words(s.qb, s.n * tm * s.deg) + words(s.qb, s.m * tm * s.deg))
}

/// A key proof without the Merkle siblings.
const fn key_fixed(s: &Suite) -> usize {
    let c = &s.pk;
    let d1 = c.k + c.ell + 1;
    let dq1 = 2 * (c.k + c.ell) + c.k;
    let opened = c.rows + c.rho * ((dq1 - d1 + c.k - 1) / c.k);
    let head = HW + words(s.qb, c.eta * d1) + words(c.zbg, c.jg);
    8 * (head + words(s.qb, c.rho * dq1) + 1 + words(s.qb, c.ell * opened))
}

pub const fn min_public_key(s: &Suite) -> usize {
    2 + body_len(s) + key_fixed(s)
}

pub const fn max_public_key(s: &Suite) -> usize {
    min_public_key(s) + DIGEST_BYTES * s.pk.ell * s.pk.log_d
}

pub const fn short_key(s: &Suite) -> usize {
    2 + body_len(s) + DIGEST_BYTES
}

pub const fn evaluation_key(s: &Suite) -> usize {
    2 + DIGEST_BYTES + FP_BYTES * s.tau
}

pub const fn min_request(s: &Suite) -> usize {
    ct_len(s) + client_fixed(s)
}

pub const fn max_request(s: &Suite) -> usize {
    min_request(s) + DIGEST_BYTES * s.client.ell * s.client.log_d
}

pub const fn response(s: &Suite) -> usize {
    FP_BYTES * s.n_main + if s.mode == MODE_PLAIN { 0 } else { DIGEST_BYTES }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn words_round_up() {
        assert_eq!([0, 1, 63, 64, 65].map(|n| words(1, n)), [0, 1, 1, 1, 2]);
    }

    #[test]
    fn a_round_of_the_client_proof_holds_two_extension_elements() {
        let mut s = crate::suites::V192;
        for (qb, e, words) in [(48, 32, 48), (49, 32, 49), (31, 1, 1), (33, 1, 2)] {
            (s.qb, s.e) = (qb, e);
            let before = min_request(&s);
            s.client.mu += 1;
            assert_eq!(min_request(&s) - before, 8 * words);
        }
    }

    /// The prover opens three rows for each of the rho polynomials, which is right for 2 <= ell <= k + 1.
    #[test]
    fn the_key_proof_opens_three_rows_per_polynomial() {
        let mut s = crate::suites::V192;
        (s.qb, s.pk.eta, s.pk.jg) = (64, 0, 0);
        let k = s.pk.k;
        for (ell, parts) in [(1, 2), (2, 3), (k, 3), (k + 1, 3), (k + 2, 4)] {
            s.pk.ell = ell;
            let c = s.pk;
            assert_eq!(key_fixed(&s), 8 * (HW + c.rho * (3 * k + 2 * ell) + 1 + ell * (c.rows + parts * c.rho)), "{ell}");
        }
    }
}
