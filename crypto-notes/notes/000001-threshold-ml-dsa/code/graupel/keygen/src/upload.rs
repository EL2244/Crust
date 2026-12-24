//! Mask and upload (rounds 23 and 24 of specs/graupel-keygen.md): each row of the table as a sum.
//!
//! Every row is a linear function phi_r of the secrets Xi and of Gamma, plus an error: its payload less its uniform
//! half times its key. The uploaders mask Xi with wide integers, the parties open o = Xi less all masks, and each
//! uploader sends phi_r on its own masks plus its own error. A party then adds phi_r on o, so that the sum is
//! phi_r(Xi) plus the sum of the uploaders' errors. The same holds for t = [A | I] s modulo q.
use crate::draws::places::{self, G, G_OK, GAMMA, LOCK_KEY, OK, OPENING, S, SK, SK2};
pub use crate::ext::rows_in_order;
use crate::parallel::spread;
use crate::{ext, hash};
use core::hint::black_box;
use graupel::Abort as CoreAbort;
use graupel::fips::{LEN_K, LEN_L, PK_BYTES, Q};
use graupel::gate::bounds_pass;
use graupel::hash::Digest;
use graupel::table::SEED;
use graupel::wire;
use graupel_fhe::ATTEMPTS;
use graupel_fhe::dealer::{Dealer, residues};
use graupel_fhe::opening::{self, Ring};
use graupel_fhe::table::{Row, RowKind};
use mldsa::encode::pack_centred;
use mldsa::ring::lifted;
use mldsa::round::power2rounds;
use mldsa::{Poly, Set};
use zeroize::Zeroizing;

/// The weight W of Gamma on each place of a, times 2^24: 3,478,207,438 at place 0 and 141,967,651 elsewhere.
pub const GAMMA_WEIGHT: [i128; 2] = [3_478_207_438, 141_967_651];

fn weight(k: usize) -> i128 {
    GAMMA_WEIGHT[(k > 0) as usize]
}

/// An uploader's part of Gamma (round 23, step 1): floor((2^30 W_k a_k + nu_k + 2^53) / 2^54) for each k, from the
/// uploader's masks of a and its noise. Each product stays below 2^30 2^32 2^45, so nothing wraps.
pub fn gamma_share(masks_of_a: &[i128], noise: &[i128]) -> Vec<i64> {
    let mut out = Vec::with_capacity(GAMMA);
    for k in 0..GAMMA {
        let x = (weight(k).wrapping_mul(masks_of_a[k]) << 30).wrapping_add(noise[k]).wrapping_add(1 << 53);
        out.push((x >> 54) as i64);
    }
    out
}

/// The part of Gamma on the opened values (round 23, step 5): W o / 2^24 at the places of a, halves rounded up.
pub fn gamma_opened(opened_a: &[i64]) -> Vec<i64> {
    let mut out = Vec::with_capacity(GAMMA);
    for k in 0..GAMMA {
        out.push(((weight(k) * opened_a[k] as i128 + (1 << 23)) >> 24) as i64);
    }
    out
}

/// A claim, as round 23 reads it. Claims on shares carry no total and are left as drawn.
#[derive(Clone, Copy)]
pub struct Claim {
    /// The prime of its weights.
    pub prime: u64,
    /// Its count of balanced ternary digits.
    pub digits: usize,
    /// Whether it is a claim on shares.
    pub on_shares: bool,
}

/// sum_k 3^k n_k modulo a prime below 2^31, for secret values below 2^46 in size, so that nothing wraps.
pub fn joined(values: &[i64], p: u64) -> u32 {
    let mut sum = 0;
    for k in 0..values.len() {
        sum = residues(&[(sum as i64).wrapping_mul(3).wrapping_add(values[values.len() - 1 - k])], p)[0];
    }
    sum
}

/// Round 23, step 2: for each claim on rows or on t, subtract from its values n_0, n_1, ... the balanced ternary
/// digits of sum_k 3^k n_k reduced to (-p/2, p/2), so that the sum becomes 0 modulo p. digits holds all claims' values
/// in the order of the claims. The centred sum is raised by (3^d - 1)/2, so that its digits in base 3 are the balanced
/// digits plus 1. A division by the constant 3 is a product.
pub fn adjust_digits(digits: &mut [i64], claims: &[Claim]) {
    let mut at = 0;
    for c in 0..claims.len() {
        adjust(&mut digits[at..at + claims[c].digits], claims[c]);
        at += claims[c].digits;
    }
}

/// The same for the values of one claim.
fn adjust(digits: &mut [i64], claim: Claim) {
    if !claim.on_shares {
        let (p, sum) = (claim.prime, joined(digits, claim.prime) as u64);
        let above_half = black_box(((p / 2).wrapping_sub(sum) as i64 >> 63) as u64);
        let mut rest = sum.wrapping_add((3i64.pow(claim.digits as u32) as u64 - 1) / 2).wrapping_sub(p & above_half);
        for k in 0..claim.digits {
            digits[k] = digits[k].wrapping_add(1).wrapping_sub((rest % 3) as i64);
            rest /= 3;
        }
    }
}

/// sum_k x_k P^k modulo 2^256 over the values of a coin, in little-endian bytes, by Horner's rule.
fn powers_sum(coin: &[u64], prime: u64) -> [u8; 32] {
    let mut sum = [0u64; 4];
    for k in 0..coin.len() {
        let mut carry = coin[coin.len() - 1 - k] as u128;
        for w in 0..4 {
            carry += sum[w] as u128 * prime as u128;
            sum[w] = carry as u64;
            carry >>= 64;
        }
    }
    let mut bytes = [0; 32];
    for w in 0..4 {
        bytes[8 * w..8 * (w + 1)].copy_from_slice(&sum[w].to_le_bytes());
    }
    bytes
}

/// Round 23, step 5: the seed rho from the first ten values of omega_1, and the table's seed from all twelve. The
/// specification cuts a sum modulo 2^512 to the seed's 32 bytes, which is the sum modulo 2^256.
pub fn seeds(omega_1: &[u64; 12], prime: u64) -> ([u8; 32], [u8; SEED]) {
    (powers_sum(&omega_1[..10], prime), powers_sum(omega_1, prime))
}

/// Values below 2^32 as words.
pub fn narrow(x: &[u64]) -> Vec<u32> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(x[i] as u32);
    }
    out
}

/// The same values as double words.
pub fn widen(x: &[u32]) -> Vec<u64> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(x[i] as u64);
    }
    out
}

/// The limb at the prime p of the half c1 of a row.
pub fn half(seed: &[u8], row: &Row, p: u64) -> Zeroizing<Vec<u64>> {
    hash::half(seed, &ext::label(row.kind), row.number, p, row.count)
}

/// The half c1 of a row, limb after limb, as graupel::table::uniform_half gives it.
fn uniform_half(seed: &[u8], row: &Row) -> Vec<u32> {
    let mut out = Vec::with_capacity(row.primes.len() * row.count);
    for i in 0..row.primes.len() {
        let values = half(seed, row, row.primes[i]);
        for k in 0..row.count {
            out.push(values[k] as u32);
        }
    }
    out
}

/// Appends the half c0 of a row, limb after limb, as graupel::table::write_row does.
pub fn write_row(out: &mut Vec<u8>, row: &Row, c0: &[u32]) {
    for i in 0..row.primes.len() {
        wire::write(out, &widen(&c0[i * row.count..(i + 1) * row.count]), row.primes[i]);
    }
}

/// The error, and on the signing-key row s1 times round(Q/q).
fn small_payload(ring: &Ring, kind: RowKind, s1: &[i64], error: &[i64]) -> opening::Words {
    let mut c0 = ring.from_integers(error);
    if matches!(kind, RowKind::SigningKey) {
        let mut s1 = ring.from_integers(s1);
        ring.scale(&mut s1, &ring.scaled(1, Q));
        ring.add(&mut c0, &s1);
    }
    c0
}

/// A lock row with its error.
fn lock_row(xi: &[i64], row: &Row, c1: &[u32], error: &[i64]) -> Vec<u32> {
    let (key, product) = (G.start + row.number / 4 * LOCK_KEY, G_OK.start + row.number / 4 * OPENING);
    let mut c0 = ext::lock_row(row, &xi[OK], &xi[key..key + LOCK_KEY], &xi[product..product + OPENING], c1);
    for i in 0..row.primes.len() {
        let mut sums = Zeroizing::new(Vec::with_capacity(OPENING));
        for k in 0..OPENING {
            sums.push(error[k].wrapping_add(c0[i * OPENING + k] as i64));
        }
        c0[i * OPENING..(i + 1) * OPENING].copy_from_slice(&residues(&sums, row.primes[i]));
    }
    c0
}

/// phi_r for one row plus its error. key is the part of xi at ok, in slots.
fn one_row(
    ring: &Ring,
    key: &[u32],
    dealer: &Dealer,
    xi: &[i64],
    seed: &[u8],
    row: &Row,
    error: &[i64],
) -> Vec<u32> {
    let c1 = uniform_half(seed, row);
    match row.kind {
        RowKind::SigningKey | RowKind::Zero => {
            let mut c0 = small_payload(ring, row.kind, &xi[S.start..S.start + LEN_L], error);
            ring.subtract(&mut c0, &ring.mul(&ring.from_residues(&c1), key));
            ring.residues(&c0, opening::DEGREE).to_vec()
        }
        RowKind::Lock => lock_row(xi, row, &c1, error),
        _ => ext::main_row(dealer, row, &c1, error),
    }
}

/// The same for row number r, with its error if errors are given.
fn row_at(
    ring: &Ring,
    key: &[u32],
    dealer: &Dealer,
    xi: &[i64],
    seed: &[u8],
    row: &Row,
    errors: &[Zeroizing<Vec<i64>>],
    r: usize,
) -> Vec<u32> {
    if errors.is_empty() {
        one_row(ring, key, dealer, xi, seed, row, &vec![0; row.count])
    } else {
        one_row(ring, key, dealer, xi, seed, row, &errors[r])
    }
}

/// phi_r for all rows on 222,784 values in the places of Xi and 128 values of Gamma, which may be an uploader's masks,
/// the opened o or the secrets themselves, plus each row's error unless the list is empty (e / pi on a seed row), in the
/// stored form of the table: R2 rows by coefficient, R1 rows in evaluation form, prime after prime.
pub fn rows(
    xi: &[i64],
    gamma: &[i64],
    table_seed: &[u8; SEED],
    errors: &[Zeroizing<Vec<i64>>],
) -> Vec<Vec<u32>> {
    assert!(xi.len() == places::SECRETS && gamma.len() == GAMMA);
    let ring = Ring::new();
    let (key, all) = (ring.from_integers(&xi[OK]), rows_in_order());
    let dealer = ext::dealer(&xi[SK], &xi[SK2], &xi[OK], &xi[S], gamma);
    spread!(all.len(), |r| row_at(&ring, &key, &dealer, xi, table_seed, &all[r], errors, r))
}

/// [A | I] x modulo q for a vector x laid out as s = (s1, s2), by coefficient: 1,536 values.
pub fn t_part(rho: &[u8; 32], s: &[i64]) -> Vec<u32> {
    let (mut s1, mut product) = (Zeroizing::new([[0u32; 256]; 5]), Zeroizing::new([[0u32; 256]; 6]));
    let low = residues(&s[..LEN_L], Q);
    for c in 0..5 {
        s1[c].copy_from_slice(&low[256 * c..256 * (c + 1)]);
    }
    graupel::hash::matrix(rho).times(&s1[..], &mut product[..]);
    let mut sums = Zeroizing::new(Vec::with_capacity(LEN_K));
    for i in 0..LEN_K {
        sums.push(s[LEN_L + i].wrapping_add(product[i / 256][i % 256] as i64));
    }
    residues(&sums, Q).to_vec()
}

/// The public key from rho and t by coefficient (FIPS 204's Power2Round and pkEncode).
pub fn public_key(rho: &[u8; 32], t: &[u32]) -> [u8; PK_BYTES] {
    let mut t1 = [[0u32; 256]; 6];
    for r in 0..6 {
        let mut poly: Poly = [0; 256];
        poly.copy_from_slice(&t[256 * r..256 * (r + 1)]);
        t1[r] = power2rounds(&poly).0;
    }
    let mut pk = [0u8; PK_BYTES];
    mldsa::encode::pk_encode(Set::MlDsa65, rho, &t1, &mut pk);
    pk
}

/// The low part t0 of t by coefficient, in the 13 bits a value of FIPS 204's skEncode.
pub fn low_part(t: &[u32]) -> Vec<u8> {
    let mut bytes = vec![0; 416 * 6];
    for r in 0..6 {
        let mut poly: Poly = [0; 256];
        poly.copy_from_slice(&t[256 * r..256 * (r + 1)]);
        pack_centred(&lifted(&power2rounds(&poly).1), 4_096, 13, &mut bytes, 416 * r);
    }
    bytes
}

/// The largest bound on a block's product with the key that the trial block may have, half a bit under the signing
/// threshold: the bits of the largest double below 2^-104.8. Bits of positive doubles rise with their values.
pub const TRIAL_BOUND: u64 = 0x3962_6111_86ba_e674;

/// The first bound of attempt k, as the bits of a double. Each attempt has 14 bounds of eight bytes.
fn first_bound(bounds: &[u8], k: usize) -> u64 {
    let mut word = [0; 8];
    word.copy_from_slice(&bounds[14 * 8 * k..14 * 8 * k + 8]);
    u64::from_le_bytes(word)
}

/// Whether a block's bounds pass the noise test, with each bound on its product with the key, which comes first, at most
/// the double with the bits most.
fn trial_passes(bounds: &[u8], most: u64) -> bool {
    let mut holds = bounds_pass(bounds);
    for k in 0..ATTEMPTS {
        holds = holds && first_bound(bounds, k) <= most;
    }
    holds
}

/// Round 24, step 5: loads the table as a signer does, and tests block 0 of the all-zero coin. It gives the table's
/// hash.
pub fn trial_block(table: &[u8], most: u64) -> Result<Digest, CoreAbort> {
    let (hash, bounds) = ext::trial(table)?;
    if trial_passes(&bounds, most) { Ok(hash) } else { Err(CoreAbort::NoiseTooLarge) }
}

#[cfg(test)]
pub(crate) mod tests;
