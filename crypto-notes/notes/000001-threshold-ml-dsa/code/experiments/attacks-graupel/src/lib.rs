//! Attacks on the crates of Graupel, played through their public calls. The shared judge of forgeries stands here.
#![forbid(unsafe_code)]
use graupel::fips::{LEN_L, Q};
use graupel::sharing::lagrange;
use graupel::table::Table;
use graupel_fhe::opening::{DEGREE, PRIMES};
use harness::stock;
use mldsa::Poly;
use resets::NEVER;

/// Prints the outcome of a play. It must be the expected one, unless tools/variants.py runs the play, which compares
/// the printed lines with a stored output.
pub fn report(play: &str, outcome: impl core::fmt::Display, expected: &str) {
    let outcome = outcome.to_string();
    println!("play: {play}: {outcome}");
    assert!(std::env::var_os("PLAY_REPORT").is_some() || outcome == expected, "{play}: {outcome}");
}

/// The value at 0 through these shares, modulo the first prime and centred.
pub fn opening_from(shares: &[(u8, &[u32])]) -> Vec<i64> {
    let (points, p): (Vec<u8>, _) = (shares.iter().map(|s| s.0).collect(), PRIMES[0]);
    let weights: Vec<u64> = points.iter().map(|&a| lagrange(&points, 0, a)[0]).collect();
    let at = |k: usize| shares.iter().zip(&weights).map(|(s, w)| w * u64::from(s.1[k]) % p).sum::<u64>() % p;
    (0..DEGREE).map(at).map(|x| if x > p / 2 { x as i64 - p as i64 } else { x as i64 }).collect()
}

/// What the signing-key row of the table decrypts to under a guess of the opening key.
pub fn s1_under<E>(table: &Table<E>, opening: &[i64]) -> [Poly; 5] {
    let (ring, row) = (table.ring(), table.signing_row());
    let mut phase = ring.mul(&row.c1, &ring.from_integers(opening));
    ring.add(&mut phase, &row.c0);
    let fractions = ring.fractions(&phase, LEN_L);
    let rounded = |x: u128| (((x >> 64) * u128::from(Q) + (1 << 63)) >> 64) as u64 % Q;
    std::array::from_fn(|j| std::array::from_fn(|k| rounded(fractions[256 * j + k]) as u32))
}

/// Whether s1 and the public key alone sign a message that nobody approved, for the stock verifiers.
pub fn forges(public_key: &[u8], s1: &[Poly; 5]) -> bool {
    let forgery = resets::algebra::forge(public_key, s1);
    forgery.inspect(|f| stock::assert_verifies(&f.pk, b"", NEVER, &f.sig)).is_some()
}
