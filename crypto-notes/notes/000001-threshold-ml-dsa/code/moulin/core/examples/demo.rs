//! The signing layer with no MPC: one party holds the key, the nonce and the noise, plays the dithers of 17 signers, and
//! runs attempts until the rejection test passes. Stock verifiers take the signature.
use moulin_core::clear::{Key, Outcome, Rng, attempt, block};
use moulin_core::dist::COORDINATES;
use moulin_core::params::{FIPS_LARGE_NARROW, FIPS_SMALL_NARROW, PARAM_SETS};
use moulin_core::pick::OffsetTable;

fn main() {
    let mut rng = Rng::new(u64::from_le_bytes(harness::seed::fresh()));
    let message = b"one scalar test";
    for params in PARAM_SETS.iter().chain(&[FIPS_SMALL_NARROW, FIPS_LARGE_NARROW]) {
        let key = Key::new(params, &mut rng);
        let (table, mu) =
            (OffsetTable::new(key.public.matrix()), key.public.mu(&[&[0, 0], &message[..]].concat()));
        let mut attempts = 0;
        let signature = 'signed: loop {
            for x in block(&mut rng).chunks(COORDINATES) {
                attempts += 1;
                if let Outcome::Signed(signature) = attempt(params, &key, &table, &mu, x, 17, true, &mut rng)
                {
                    break 'signed signature;
                }
            }
        };
        harness::stock::assert_verifies(key.public.bytes(), &[], message, &signature);
        println!(
            "set {} ({:?} key): signed at attempt {attempts}, and stock verifiers accept",
            params.id, params.key
        );
    }
}
