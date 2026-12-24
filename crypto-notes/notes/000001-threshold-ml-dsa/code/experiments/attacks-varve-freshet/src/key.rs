//! From shares of Freshet to s1, and from s1 to a finalization.
use freshet::card::salted;
use freshet::{Carded, PK_LEN, SALT_LEN, Setting, Terms};
use mldsa::ring::{add_assign, centre, from_signed, intt, mul, multiply, ntt};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Set, hash};
use range_keys::share::{blend, inverse, lagrange};

const SET: Set = Set::MlDsa65;

/// The x with d x = a in R_q, for each 256 values of a, if d has an inverse.
pub fn divided(a: &[u32], d: &Poly) -> Option<Vec<u32>> {
    let mut by = *d;
    ntt(&mut by);
    if by.contains(&0) {
        return None;
    }
    let part = |chunk: &[u32]| {
        let mut x: Poly = chunk.try_into().unwrap();
        ntt(&mut x);
        (0..256).for_each(|j| x[j] = mul(x[j], inverse(by[j])));
        intt(&mut x);
        x
    };
    Some(a.chunks(256).flat_map(part).collect())
}

/// The five ring elements in the slots of the polynomials through these packed shares. It takes e + 1 of them.
pub fn slots(s: &Setting, points: &[usize], shares: &[Vec<u32>]) -> [Poly; 5] {
    assert_eq!((points.len(), shares.len()), (s.degree + 1, s.degree + 1));
    let points: Vec<u32> = points.iter().map(|&i| i as u32).collect();
    let slot = |r: usize| blend(shares, &lagrange(&points, s.slot(r % s.slots)), 256 * (r / s.slots), 256);
    std::array::from_fn(|r| slot(r).try_into().unwrap())
}

/// The key whose terms cover the view of this message.
pub fn public<'a>(terms: &'a Terms, message: &[u8]) -> &'a [u8] {
    let at = PK_LEN * (terms.place(terms.view_of(message).unwrap()).unwrap() / terms.span);
    &terms.keys[at..at + PK_LEN]
}

/// A finalization of the message from s1 and public values alone, since hints need neither s2 nor t0. The mask is
/// halved so that the response stays in range. Nothing comes of a false s1.
pub fn forge(terms: &Terms, s1: &[Poly; 5], message: &[u8]) -> Option<Vec<u8>> {
    let key = PublicKey::expand(SET, public(terms, message))?;
    let salt = [1; SALT_LEN];
    let mu = hash::mu(&key.tr, b"", &salted(&salt, message))?;
    for attempt in 0..50 {
        let (mut z, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &harness::seed::fixed("forge", attempt), 0, &mut z);
        z.as_flattened_mut().iter_mut().for_each(|v| *v = from_signed(centre(*v) / 2));
        key.a.times(&z, &mut w);
        let w1 = w.map(|p| high_bits(SET, &p));
        let c_tilde = hash::commitment_hash(SET, &mu, &w1);
        let c = challenge(SET, &c_tilde);
        (0..5).for_each(|r| add_assign(&mut z[r], &multiply(&c, &s1[r])));
        if key.assemble(&c_tilde, &z, &w1, &mut sig) {
            return Some([&salt[..], &sig].concat());
        }
    }
    None
}

/// The judge: the verifier of the crate and the stock verifiers take these bytes as a finalization of the message.
pub fn passes(carded: &Carded, message: &[u8], bytes: &[u8]) -> bool {
    carded.verify(message, bytes) && {
        let signed = salted(&bytes[..SALT_LEN], message);
        harness::stock::verifies(public(&carded.terms, message), b"", &signed, &bytes[SALT_LEN..])
    }
}

/// Whether a claimed s1 signs this message.
pub fn signs(carded: &Carded, s1: &[Poly; 5], message: &[u8]) -> bool {
    forge(&carded.terms, s1, message).is_some_and(|bytes| passes(carded, message, &bytes))
}
