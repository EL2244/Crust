//! A trusted dealer: it draws the key, writes the table and deals the shares. Whoever runs it holds the key, so it
//! stands in for key generation among the parties, which is the crate graupel-keygen.
//!
//! A seed serves one dealing: its streams do not read T and N, so two dealings from one seed share the key, the
//! coefficients of the sharing and the pair keys, and the second sharing falls to the lower threshold.
//!
//! No address, division or branch but tests for overflow depends on a secret. The count of refused draws shows, which says nothing of the
//! draws that are kept, but with chance under 2^-118 for Gamma. The Gaussian draws are the chained sampler of the
//! specification's Appendix B, at the widths of its Table 4.
use crate::fips::{LEN_L, PK_BYTES, PublicKey, Q, SET};
use crate::hash::Digest;
use crate::key::{GroupKey, KeyShare, held};
use crate::pads::PAIR_KEY;
use crate::sampler::{self, Noise, round_noisily};
use crate::sharing::{self, evaluate};
use crate::table::{SEED, ZERO_ROWS, table_hash, uniform_half, write_row};
use crate::wire::Parts;
use graupel_fhe::dealer::{Dealer, ROW_BOUND, SEED_BOUND, lock_row, main_key_fits, opening_key_fits};
use graupel_fhe::lock::LOCK_KEYS;
use graupel_fhe::opening::{DEGREE, LOCK_KEY_LEN, ROW, Ring, Words};
use graupel_fhe::table::{Row, RowKind, lock_rows, main_rows, small_row};
use graupel_fhe::{RATIO, SEED_ROWS};
use mldsa::ring::centre;
use mldsa::sample::expand_s;
use mldsa::{MAX_K, MAX_L, Stream, Xof};
use zeroize::{Zeroize, Zeroizing};

/// The coefficients of an element of the main ring.
const MAIN: usize = 4 * DEGREE;
/// The weight of Gamma, times 2^64.
pub const GAMMA_WEIGHT: i128 = 78_047_541_269_218_047_953;
/// The bound on the norm of each lock key.
const LOCK_KEY_NORM: u64 = 27;

/// What the dealer gives out.
pub struct Dealt {
    /// The public values.
    pub group: GroupKey,
    /// One share for each party, in order.
    pub shares: Vec<KeyShare>,
    /// The bytes of the table.
    pub table: Vec<u8>,
}

impl Dealt {
    /// Records in each share the hash of the first committee, of order 0, with the parties' ML-KEM keys. Without it a
    /// share holds the hash of T, order 0 and an empty list of keys, and takes part in no resharing.
    pub fn register(&mut self, committee: &Digest) {
        for share in &mut self.shares {
            share.committee = *committee;
        }
    }
}

/// The bytes of the stack that a draw of secrets and a dealing overwrite when they end.
const STACK: usize = 1 << 19;

/// The dealer's secrets.
pub struct Secrets {
    /// The seed of FIPS 204's key generation.
    pub xi: [u8; 32],
    /// The public key.
    pub public_key: [u8; PK_BYTES],
    /// The signing key s = (s1, s2), 2,816 values.
    pub signing: Vec<i64>,
    /// Gamma, 128 values.
    pub gamma: Vec<i64>,
    /// The evaluation key S.
    pub main: Vec<i64>,
    /// The opening key S2.
    pub opening: Vec<i64>,
    /// The five lock keys in a row.
    pub lock_keys: Vec<i64>,
    /// The value of each seed row.
    pub seed_values: Vec<Vec<i64>>,
    /// The public seed of the table.
    pub table_seed: [u8; SEED],
}

impl Drop for Secrets {
    /// The dealer erases every secret once it has dealt.
    fn drop(&mut self) {
        self.xi.zeroize();
        self.signing.zeroize();
        self.gamma.zeroize();
        self.main.zeroize();
        self.opening.zeroize();
        self.lock_keys.zeroize();
        self.seed_values.iter_mut().for_each(|v| v.zeroize());
    }
}

/// The stream of one kind of draw.
fn stream(seed: &[u8; 64], purpose: &str, number: usize) -> Stream {
    let mut parts = Parts::new();
    parts.part(seed);
    parts.part(purpose.as_bytes());
    parts.number(number);
    Xof::labelled(b"graupel/dealer").with(parts.bytes()).finish()
}

/// The next bytes of a stream.
fn bytes<const N: usize>(stream: &mut Stream) -> [u8; N] {
    let mut out = [0; N];
    stream.squeeze(&mut out);
    out
}

/// Secret integers. Each draw is sized ahead and wiped on drop, so that no draw, kept or refused, leaves a copy.
type Drawn = Zeroizing<Vec<i64>>;

/// Moves a draw out, with no copy, to a place that wipes it.
fn kept(mut drawn: Drawn) -> Vec<i64> {
    core::mem::take(&mut *drawn)
}

fn by_byte(stream: &mut Stream, count: usize, value: impl Fn(u8) -> i64) -> Drawn {
    Zeroizing::new((0..count).map(|_| value(stream.byte())).collect())
}

/// Draws until the test passes. Each verdict is public.
fn until<T>(mut draw: impl FnMut() -> T, passes: impl Fn(&T) -> bool) -> T {
    loop {
        let x = draw();
        if ct::open(passes(&x)) {
            return x;
        }
    }
}

/// FIPS 204's key generation from a seed xi: the public key, and s1 and s2 uniform on -4..4 by ExpandS.
fn stock_key(xi: &[u8; 32]) -> ([u8; PK_BYTES], Drawn) {
    let (mut pk, mut sk) = ([0; PK_BYTES], Zeroizing::new(vec![0; SET.sk_len()]));
    assert!(mldsa::keygen(SET, xi, &mut pk, &mut sk), "key generation fails with chance under 2^-252");
    let mut expanded = Xof::shake256().with(xi).with(&[6, 5]).finish();
    let (_rho, rho_prime): ([u8; 32], Zeroizing<[u8; 64]>) =
        (bytes(&mut expanded), Zeroizing::new(bytes(&mut expanded)));
    let (mut s1, mut s2) = (Zeroizing::new([[0; 256]; MAX_L]), Zeroizing::new([[0; 256]; MAX_K]));
    assert!(ct::open(expand_s(SET, &rho_prime, &mut *s1, &mut *s2)));
    let mut s = Zeroizing::new(Vec::with_capacity(11 * ROW));
    for poly in s1[..5].iter().chain(&s2[..6]) {
        s.extend(poly.iter().map(|&x| centre(x) as i64));
    }
    (pk, s)
}

/// The sum over the eleven polynomials of a(X) b(1/X), where the last six count weight times.
pub fn correlate(a: &[i64], b: &[i64], weight: i64) -> [i64; ROW] {
    let mut sum = [0; ROW];
    for p in 0..a.len() / ROW {
        let (a, b, w) =
            (&a[p * ROW..(p + 1) * ROW], &b[p * ROW..(p + 1) * ROW], if p < 5 { 1 } else { weight });
        for k in 0..ROW {
            let mut dot = 0;
            for j in 0..ROW {
                dot += if j + k < ROW { a[j + k] * b[j] } else { -a[j + k - ROW] * b[j] };
            }
            sum[k] += w * dot;
        }
    }
    sum
}

/// The key test in integers: 49 G_0 + 2 sqrt(1,250 n2) <= 5,280^2, for the autocorrelation G of the weighted key.
/// About 99.2% of keys pass. For coefficients below 2^16 in size no product wraps, and a test for overflow of 128
/// bits would branch on the key.
pub fn key_passes(s: &[i64]) -> bool {
    let g = correlate(s, s, RATIO * RATIO).map(i128::from);
    let room = (5_280 * 5_280i128).wrapping_sub(g[0].wrapping_mul(49));
    let n2 = g[1..ROW / 2].iter().fold(0i128, |sum, g| sum.wrapping_add(g.wrapping_mul(*g)));
    (room >= 0) & (n2.wrapping_mul(4 * 1_250) <= room.wrapping_mul(room))
}

/// The chained sampler for the errors of rows. Each sampler of the dealer has the last weight whose deviation, 13.2
/// times the norm of the weights over 2^bits, lies nearest to its target, which is 4.53 here.
pub const ERROR: Noise = Noise { last: 6_103_532_831_424_678, bits: 54 };
/// The sampler for the values of seed rows, with the target 284.3.
pub const SEED_VALUE: Noise = Noise { last: 5_982_116_710_048_146, bits: 48 };
/// The sampler for the rounding of Gamma, with the target 2.
pub const GAMMA_ROUNDING: Noise = Noise { last: 5_369_639_298_353_418, bits: 55 };

/// A modulus far above any draw, for noisy rounding around a centre.
const WIDE: u64 = 1 << 40;

/// Draws around centres, given as integer parts and 64-bit fractions, by the chained sampler on the stream's bytes.
fn around(stream: &mut Stream, noise: Noise, whole: &[i64], fraction: &[u64]) -> Drawn {
    // m x / 2^128 is the fraction over 2^64 for m = 2^40 and x = fraction times 2^24.
    let x: Zeroizing<Vec<u128>> = Zeroizing::new(fraction.iter().map(|&f| (f as u128) << 24).collect());
    let mut coins = Zeroizing::new(vec![0; sampler::BYTES * x.len()]);
    stream.squeeze(&mut coins);
    let y = round_noisily(&coins, noise, &x, WIDE);
    // Two shifts copy the top bit of the 40, which takes 2^40 from the upper half of the values.
    let signed = |y: u64| (y << 24) as i64 >> 24;
    Zeroizing::new((0..x.len()).map(|k| whole[k] + signed(y[k])).collect())
}

/// count draws around 0.
fn gauss(noise: Noise, count: usize, stream: &mut Stream) -> Drawn {
    around(stream, noise, &vec![0; count], &vec![0; count])
}

/// Gamma: the weighted autocorrelation, rounded by a draw of deviation 2 around it, drawn again while it lies more than
/// 27 from its centre.
fn gamma(s: &[i64], stream: &mut Stream) -> Vec<i64> {
    let g = correlate(s, s, RATIO * RATIO);
    let mut out = Vec::with_capacity(ROW / 2);
    for k in 0..ROW / 2 {
        let centre = (GAMMA_WEIGHT * if k == 0 { 49 } else { 2 }).wrapping_mul(g[k] as i128);
        let (whole, fraction) = ((centre >> 64) as i64, centre as u64);
        let near = |&pick: &i64| (-26 <= pick) & (pick <= 27);
        let draw = until(|| around(stream, GAMMA_ROUNDING, &[0], &[fraction])[0], near);
        out.push(whole + draw);
    }
    out
}

/// Whether the Euclidean norm keeps a bound. A draw is at most 2^39 in size, so no sum of squares wraps.
fn short(x: &[i64], bound: u64) -> bool {
    let mut sum = 0u128;
    for i in 0..x.len() {
        sum = sum.wrapping_add((x[i] as i128).wrapping_mul(x[i] as i128) as u128);
    }
    sum <= bound as u128 * bound as u128
}

/// Ternary values, each 0 with chance 1/2.
fn ternary(stream: &mut Stream, count: usize) -> Drawn {
    by_byte(stream, count, |bits| (bits & 1) as i64 - (bits >> 1 & 1) as i64)
}

impl Secrets {
    /// Draws each secret by its law, and draws again until each passes its bound.
    pub fn draw(seed: &[u8; 64]) -> Self {
        ct::wiped!(STACK, {
            let mut keys = stream(seed, "signing key", 0);
            let (xi, (public_key, signing)) = until(
                || {
                    let xi = bytes(&mut keys);
                    (xi, stock_key(&xi))
                },
                |(_, (_, s))| key_passes(s),
            );
            ct::open_slice(&public_key);
            // Each draw that fails its test is followed by the next draw of the same stream.
            let mut main_stream = stream(seed, "main key", 0);
            let main = until(
                || by_byte(&mut main_stream, MAIN, |b| (b % 32 == 0) as i64 - (b % 32 == 1) as i64),
                |s| main_key_fits(s),
            );
            let (mut opening, mut lock) = (stream(seed, "opening key", 0), stream(seed, "lock keys", 0));
            let lock_fits =
                |d: &Drawn| d.chunks(LOCK_KEY_LEN).fold(true, |all, key| all & short(key, LOCK_KEY_NORM));
            Self {
                xi,
                public_key,
                gamma: gamma(&signing, &mut stream(seed, "gamma", 0)),
                signing: kept(signing),
                main: kept(main),
                opening: kept(until(|| ternary(&mut opening, DEGREE), |s| opening_key_fits(s))),
                lock_keys: kept(until(|| ternary(&mut lock, LOCK_KEYS * LOCK_KEY_LEN), lock_fits)),
                seed_values: (0..SEED_ROWS)
                    .map(|i| kept(seed_value(&mut stream(seed, "seed row", i))))
                    .collect(),
                table_seed: ct::open(bytes(&mut stream(seed, "table", 0))),
            }
        })
    }

    /// The public key, expanded.
    pub fn public_key(&self) -> PublicKey {
        PublicKey::decode(&self.public_key)
    }
}

/// The value of a seed row, drawn again until its norm passes the bound.
fn seed_value(stream: &mut Stream) -> Drawn {
    until(|| gauss(SEED_VALUE, MAIN, stream), |w| short(w, SEED_BOUND))
}

/// The error of a row, drawn again until its norm passes the bound.
pub fn error(seed: &[u8; 64], row: &Row) -> Zeroizing<Vec<i64>> {
    let mut errors = stream(seed, &format!("error {}", row.kind.label()), row.number);
    until(|| gauss(ERROR, row.count, &mut errors), |e| short(e, ROW_BOUND))
}

/// An encryption under the opening key of a plaintext, given as residues, with a fresh error.
pub fn small_row_c0(ring: &Ring, opening: &Words, c1: &[u32], plaintext: Words, error: &[i64]) -> Words {
    let mut c0 = ring.from_residues(&plaintext);
    ring.add(&mut c0, &ring.from_integers(error));
    ring.subtract(&mut c0, &ring.mul(&ring.from_residues(c1), opening));
    ring.residues(&c0, DEGREE)
}

/// Deals a key for t of n parties, with a table for the homomorphic engine.
pub fn deal(threshold: u8, parties: u8, seed: &[u8; 64]) -> Dealt {
    deal_with(threshold, parties, seed, &mut |secrets, table| {
        let dealer = Dealer::new(&secrets.main, &secrets.opening, &secrets.signing, &secrets.gamma);
        for row in main_rows() {
            let value = if row.kind == RowKind::Seed {
                Zeroizing::new(secrets.seed_values[row.number].clone())
            } else {
                error(seed, &row)
            };
            write_row(table, &row, &dealer.stored(&row, &uniform_half(&secrets.table_seed, &row), &value));
        }
    })
}

/// Deals a key with a table whose part after the lock's rows another engine writes. An engine that gives secrets to
/// other threads overwrites their stacks itself, as graupel_fhe::dealer does.
pub fn deal_with(
    threshold: u8,
    parties: u8,
    seed: &[u8; 64],
    engine: &mut dyn FnMut(&Secrets, &mut Vec<u8>),
) -> Dealt {
    ct::wiped!(STACK, { deal_secrets(threshold, parties, seed, Secrets::draw(seed), engine) })
}

/// Deals given secrets: a test may change them after Secrets::draw.
pub fn deal_secrets(
    threshold: u8,
    parties: u8,
    seed: &[u8; 64],
    secrets: Secrets,
    engine: &mut dyn FnMut(&Secrets, &mut Vec<u8>),
) -> Dealt {
    ct::wiped!(STACK, {
        assert!(2 <= threshold && threshold <= parties && parties as usize <= crate::MAX_PARTIES);
        let ring = Ring::new();
        let (table_seed, public_key) = (secrets.table_seed, secrets.public_key());
        let opening = ring.from_integers(&secrets.opening);
        let mut table = table_seed.to_vec();
        let small = |kind: RowKind, number: usize, plaintext: Words, table: &mut Vec<u8>| {
            let row = small_row(kind, number);
            let c1 = uniform_half(&table_seed, &row);
            let c0 = small_row_c0(&ring, &opening, &c1, plaintext, &error(seed, &row));
            write_row(table, &row, &c0);
        };
        let mut s1 = ring.from_integers(&secrets.signing[..LEN_L]);
        ring.scale(&mut s1, &ring.scaled(1, Q));
        small(RowKind::SigningKey, 0, ring.residues(&s1, DEGREE), &mut table);
        for number in 0..ZERO_ROWS {
            small(RowKind::Zero, number, Zeroizing::new(vec![0; 6 * DEGREE]), &mut table);
        }
        for row in lock_rows() {
            let key = &secrets.lock_keys[row.number / 4 * LOCK_KEY_LEN..][..LOCK_KEY_LEN];
            write_row(
                &mut table,
                &row,
                &lock_row(&row, &secrets.opening, key, &uniform_half(&table_seed, &row), &error(seed, &row)),
            );
        }
        engine(&secrets, &mut table);
        ct::open_slice(&table);
        // A dealt key's handle is its table's hash, which is fresh with the key.
        let table_hash = table_hash(&table);
        let group = GroupKey {
            handle: table_hash,
            threshold,
            parties,
            public_key: *public_key.bytes(),
            table: table_hash,
        };
        Dealt { shares: shares(&group, &ring, &secrets, seed), group, table }
    })
}

/// Shamir shares of the opening key, pair keys and coin keys.
pub fn shares(group: &GroupKey, ring: &Ring, secrets: &Secrets, seed: &[u8; 64]) -> Vec<KeyShare> {
    let mut coefficients = vec![ring.residues(&ring.from_integers(&secrets.opening), DEGREE)];
    for degree in 1..group.threshold as usize {
        coefficients.push(sharing::draw(DEGREE, &mut stream(seed, "sharing", degree)));
    }
    let n = group.parties as usize;
    let pair = |i: usize, j: usize| -> [u8; PAIR_KEY] {
        if i == j { [0; PAIR_KEY] } else { bytes(&mut stream(seed, "pair key", 256 * i.min(j) + i.max(j))) }
    };
    let pairs = |party: usize| {
        let mut keys = Zeroizing::new(Vec::with_capacity(PAIR_KEY * n));
        (1..=n).for_each(|other| keys.extend_from_slice(&Zeroizing::new(pair(party, other))[..]));
        keys
    };
    (1..=n)
        .map(|party| KeyShare {
            group: group.clone(),
            party: party as u8,
            share: evaluate(ring, &coefficients, party as u8),
            pair_keys: pairs(party),
            coin_key: held(&Zeroizing::new(bytes::<32>(&mut stream(seed, "coin key", party)))[..]),
            order: 0,
            committee: crate::hash::committee(group.threshold, 0, &[]),
            origin: [0; 64],
            mark: true,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The mean and deviation of draws.
    fn moments(x: &[i64], centre: f64) -> (f64, f64) {
        let n = x.len() as f64;
        let mean = x.iter().map(|&v| v as f64).sum::<f64>() / n;
        (mean, (x.iter().map(|&v| (v as f64 - centre).powi(2)).sum::<f64>() / n).sqrt())
    }

    #[test]
    fn a_norm_passes_at_its_bound_and_fails_past_it() {
        assert!(short(&[-27], LOCK_KEY_NORM) && short(&[18, -18, 9], LOCK_KEY_NORM));
        assert!(!short(&[-27, 1], LOCK_KEY_NORM));
        for (bound, due) in [(ROW_BOUND, 42_200), (SEED_BOUND, 9_380 * 2_842 / 10)] {
            assert!(short(&[0, -due], bound) && !short(&[1, -due], bound));
        }
        // Squares of the largest draws pass 2^64 and do not wrap to a short sum.
        assert!(!short(&[1 << 32], SEED_BOUND) && !short(&vec![-(1 << 39); MAIN], SEED_BOUND));
    }

    #[test]
    fn the_dealer_draws_at_its_widths() {
        let mut s = stream(&[5; 64], "moments", 0);
        // 20,000 draws give the deviation within about 0.5%, so 2% catches a slip of scale.
        for (noise, width) in [(ERROR, 4.53), (SEED_VALUE, 284.3)] {
            let (mean, deviation) = moments(&gauss(noise, 20_000, &mut s), 0.0);
            assert!(
                mean.abs() < 0.05 * width && (deviation / width - 1.0).abs() < 0.02,
                "{mean} {deviation} {width}"
            );
        }
        // Around the centre 3 + 1/4 with deviation 2.
        let x = around(&mut s, GAMMA_ROUNDING, &vec![3; 20_000], &vec![1 << 62; 20_000]);
        let (mean, deviation) = moments(&x, 3.25);
        assert!((mean - 3.25).abs() < 0.05 && (deviation / 2.0 - 1.0).abs() < 0.02, "{mean} {deviation}");
    }
}
