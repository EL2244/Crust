//! The standard's own pass on a given nonce.
use mldsa::Set::MlDsa65;
use mldsa::encode::SecretParts;
use mldsa::{Poly, ring, round};
use yedoma::profile::{BETA, G, GAMMA1};

/// How a pass of the standard's loop ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Low,
    Z,
    Hints,
    Signed(Vec<u8>),
}

/// The values of a pass.
pub struct Pass {
    pub end: End,
    pub c: Poly,
    pub w1: [Poly; 6],
    pub z: [Poly; 5],
    /// gamma_2 less the low part of A y - c s_2.
    pub u: Vec<u32>,
    pub hints: u32,
}

pub fn times<const N: usize>(c: &Poly, s: &[Poly]) -> [Poly; N] {
    core::array::from_fn(|i| ring::multiply(c, &s[i]))
}

/// Lines 12 to 30 of Algorithm 7 of FIPS 204 on the nonce y, with the test on the low bits first.
pub fn pass(key: &SecretParts, mu: &[u8; 64], y: &[u32], omega: u32) -> Pass {
    let (mut w, mut z): (_, [Poly; 5]) = ([[0; 256]; 6], y.as_chunks().0.try_into().unwrap());
    mldsa::sample::expand_a(MlDsa65, &key.rho).times(&z, &mut w);
    let w1 = w.map(|w| round::high_bits(MlDsa65, &w));
    let c_tilde = mldsa::hash::commitment_hash(MlDsa65, mu, &w1);
    let c = mldsa::sample::challenge(MlDsa65, &c_tilde);
    let (cs1, cs2, ct0) = (times::<5>(&c, &key.s1), times::<6>(&c, &key.s2), times::<6>(&c, &key.t0));
    (0..5).for_each(|i| ring::add_assign(&mut z[i], &cs1[i]));
    (0..6).for_each(|i| ring::sub_assign(&mut w[i], &cs2[i]));
    let low = w.iter().map(|w| ring::signed_norm(&round::low_bits(MlDsa65, w))).max().unwrap();
    let at = |n: usize| ring::sub(G / 2 + G * w1[n / 256][n % 256], w[n / 256][n % 256]);
    let (u, before) = ((0..1536).map(at).collect(), w.map(|w| round::high_bits(MlDsa65, &w)));
    (0..6).for_each(|i| ring::add_assign(&mut w[i], &ct0[i]));
    let h: Vec<_> =
        (0..6).map(|i| round::differences(&round::high_bits(MlDsa65, &w[i]), &before[i])).collect();
    let (hints, mut sig) = (mldsa::encode::hint_weight(&h, 6), vec![0; MlDsa65.sig_len()]);
    let end = if low >= G / 2 - BETA {
        End::Low
    } else if ring::vector_norm(&z, 5) >= GAMMA1 - BETA {
        End::Z
    } else if hints > omega {
        End::Hints
    } else {
        assert!(mldsa::encode::sig_encode(MlDsa65, &c_tilde, &z, &h, &mut sig));
        End::Signed(sig)
    };
    Pass { end, c, w1, z, u, hints }
}
