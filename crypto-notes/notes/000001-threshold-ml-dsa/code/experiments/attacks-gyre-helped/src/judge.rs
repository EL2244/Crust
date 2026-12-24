//! The judge. It sees the public key and what the adversary claims to have found, and knows nothing of dropped rules.
use mldsa::ring::{add_assign, centre, from_signed, multiply};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Set, hash};

const SET: Set = Set::MlDsa65;

/// The message that no party approves.
pub const NEVER: &[u8] = b"never approved";

/// The verdict on a guess of s1 that signs.
pub const KEY: &str = "the key, and a forgery passes the stock verifiers";
/// The verdict on a guess that does not sign.
pub const NO_KEY: &str = "no key";

/// A signature on [NEVER] from a guess of s1 (1,280 values below q) and the public key alone, with hints from public
/// values. A false guess gives none.
pub fn forge(pk: &[u8], s1: &[u32]) -> Option<Vec<u8>> {
    let key = PublicKey::expand(SET, pk)?;
    let mu = hash::mu(&key.tr, b"", NEVER)?;
    let s1: &[Poly] = s1.as_chunks::<256>().0;
    for attempt in 0..300 {
        let (mut z, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &[7; 64], 5 * attempt, &mut z);
        for v in z.as_flattened_mut() {
            *v = from_signed(centre(*v) / 2);
        }
        key.a.times(&z, &mut w);
        let w1 = w.map(|p| high_bits(SET, &p));
        let c_tilde = hash::commitment_hash(SET, &mu, &w1);
        let c = challenge(SET, &c_tilde);
        for i in 0..5 {
            add_assign(&mut z[i], &multiply(&c, s1.get(i)?));
        }
        if key.assemble(&c_tilde, &z, &w1, &mut sig) && key.verify(b"", NEVER, &sig) {
            return Some(sig);
        }
    }
    None
}

/// Whether a guess of s1 signs [NEVER] for the stock verifiers.
pub fn signs(pk: &[u8], s1: &[u32]) -> bool {
    forge(pk, s1).is_some_and(|sig| harness::stock::verifies(pk, b"", NEVER, &sig))
}

/// The verdict on a guess of s1, in words. It rests on the forgery alone.
pub fn key(pk: &[u8], s1: &[u32]) -> &'static str {
    if signs(pk, s1) { KEY } else { NO_KEY }
}

/// Prints the outcome of a play. It expects the given outcome, unless PLAY_REPORT is set, as tools/variants.py does in
/// both of its runs.
#[track_caller]
pub fn report(play: &str, outcome: &str, expected: &str) {
    println!("play: {play}: {outcome}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, expected, "{play}");
    }
}
