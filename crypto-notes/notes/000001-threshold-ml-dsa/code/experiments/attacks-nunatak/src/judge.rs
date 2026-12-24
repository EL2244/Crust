//! What a play has gained: a forgery under the public key, or values that equal those of the honest shares.
use crate::ring::{SET, plus, polys, times};
use mldsa::ring::{centre, from_signed};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{PublicKey, hash};
use nunatak::keygen::Share;

/// The message that no party approves.
pub const NEVER: &[u8] = b"never approved";

/// A signature on [NEVER] from s1 and the public key alone, with hints made from public values. The nonce is halved,
/// so that z always passes its bound.
pub fn forge(pk: &[u8], s1: &[u32]) -> Option<Vec<u8>> {
    let key = PublicKey::expand(SET, pk)?;
    let mu = hash::mu(&key.tr, b"", NEVER)?;
    for attempt in 0..300 {
        let (mut y, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &harness::seed::fixed("attacks-nunatak/forge", attempt), 0, &mut y);
        for v in y.as_flattened_mut() {
            *v = from_signed(centre(*v) / 2);
        }
        key.a.times(&y, &mut w);
        let w1 = w.map(|p| high_bits(SET, &p));
        let c_tilde = hash::commitment_hash(SET, &mu, &w1);
        let z = polys(&plus(y.as_flattened(), &times(&challenge(SET, &c_tilde), s1)));
        if key.assemble(&c_tilde, &z, &w1, &mut sig) {
            return Some(sig);
        }
    }
    None
}

/// Whether a candidate for s1 signs [NEVER] for all three stock verifiers.
pub fn signs(pk: &[u8], s1: &[u32]) -> bool {
    forge(pk, s1).is_some_and(|sig| harness::stock::verifies(pk, b"", NEVER, &sig))
}

/// The outcome of a play that ends with a candidate for s1, or with none.
pub fn key(pk: &[u8], s1: Option<&[u32]>) -> &'static str {
    if s1.is_some_and(|s1| signs(pk, s1)) { "key" } else { "no key" }
}

/// The true s1 and s2, the sums of the pieces in three shares.
pub fn truth(shares: &[Share]) -> (Vec<u32>, Vec<u32>) {
    let sum = |of: &dyn Fn(&Share, usize) -> Vec<u32>| {
        let piece = |i: usize| of(&shares[(i + 1) % 3], i);
        plus(&plus(&piece(0), &piece(1)), &piece(2))
    };
    (sum(&|s, i| s.s1()[i].clone()), sum(&|s, i| s.s2()[i].clone()))
}
