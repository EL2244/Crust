//! A signature from s1.

use harness::seed;
use mldsa::ring::{add_assign, centre, from_signed, multiply};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Set, hash};

/// Signs from s1 and the public key alone, with hints made from public values.
pub fn sign(key: &[u8], s1: &[Poly; 5], message: &[u8]) -> Option<Vec<u8>> {
    const SET: Set = Set::MlDsa65;
    let key = PublicKey::expand(SET, key)?;
    let mu = hash::mu(&key.tr, b"", message)?;
    (0..100).find_map(|attempt| {
        let (mut z, mut w, mut signature) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &seed::fixed("nonce", attempt), 0, &mut z);
        z.as_flattened_mut().iter_mut().for_each(|v| *v = from_signed(centre(*v) / 2));
        key.a.times(&z, &mut w);
        let w1 = w.map(|p| high_bits(SET, &p));
        let c_tilde = hash::commitment_hash(SET, &mu, &w1);
        let c = challenge(SET, &c_tilde);
        (0..5).for_each(|i| add_assign(&mut z[i], &multiply(&c, &s1[i])));
        key.assemble(&c_tilde, &z, &w1, &mut signature).then_some(signature)
    })
}
