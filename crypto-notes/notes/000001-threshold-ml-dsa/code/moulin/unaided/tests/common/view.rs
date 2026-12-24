//! What T parties know together: the secret key from stored shares, and the secrets of an attempt.
use super::lies::{Log, response_sum};
use super::{Group, Ready, sign};
use harness::{Meter, Phase};
use moulin_core::field::{Fp, Fq, Q, Scalar};
use moulin_core::fips::{Challenge, LEN_K, LEN_L, Matrix, PublicKey};
use moulin_core::hash::spans;
use moulin_core::lift::phase;
use moulin_core::ntt::inverse_each;
use moulin_core::pack::read_values;
use moulin_core::params::Params;
use moulin_core::pick::{OffsetTable, pick};
use moulin_core::shamir::{lagrange, numbers};
use moulin_unaided::formatted;

/// The values at 0 through one part of the stored shares of these parties.
fn joined<F: Scalar>(group: &Group, parties: &[u8], part: usize) -> Vec<F> {
    let weights = lagrange(&numbers::<F>(parties), F::ZERO);
    let weighted = parties.iter().zip(weights).map(|(&i, weight)| {
        let stored = group.shares[i as usize - 1].write();
        let body = &stored[..stored.len() - 64];
        let values: Vec<F> = read_values(spans(body, 6).expect("a share has six parts")[part].of(body));
        values.into_iter().map(|x| weight * x).collect::<Vec<F>>()
    });
    weighted
        .reduce(|sum, next| sum.iter().zip(next).map(|(&a, b)| a + b).collect())
        .expect("one party at least")
}

/// The key vector mod P: s1, s2, 128 Gram values, two zeros, the MAC key and the MACs.
pub fn key_vector(group: &Group, parties: &[u8]) -> Vec<Fp> {
    joined(group, parties, 3)
}

/// s1 mod q.
pub fn s1_mod_q(group: &Group, parties: &[u8]) -> Vec<Fq> {
    joined(group, parties, 4)
}

/// s = (s1, s2) as integers.
pub fn secret(group: &Group, parties: &[u8]) -> Vec<i64> {
    key_vector(group, parties)[..2_816].iter().map(|x| x.centred()).collect()
}

/// The public key with all of t.
pub fn public(group: &Group) -> PublicKey {
    let bytes = group.key.write();
    let parts = spans(&bytes, 7).expect("the public part has seven parts");
    PublicKey::new(Matrix::expand(parts[3].of(&bytes).try_into().unwrap()), read_values(parts[4].of(&bytes)))
}

pub fn centred(x: Fq) -> i64 {
    x.value() as i64 - if x.value() > Q / 2 { Q as i64 } else { 0 }
}

pub fn residues(x: &[i64]) -> Vec<Fq> {
    x.iter().map(|&x| Fq::from_i64(x)).collect()
}

/// Whether these parties hold one short s with t = A s1 + s2, mod P and mod q alike.
pub fn holds_the_key(group: &Group, parties: &[u8], bound: i64) -> bool {
    let (s, key) = (secret(group, parties), public(group));
    let (s1, s2) = (residues(&s[..1_280]), residues(&s[1_280..]));
    let t: Vec<Fq> = key.matrix().apply(&s1).iter().zip(&s2).map(|(&a, &b)| a + b).collect();
    s.iter().all(|x| x.abs() <= bound) && t == key.t() && s1 == s1_mod_q(group, parties)
}

/// One honest attempt that found a challenge.
pub struct Seen {
    /// The nonce, the noise plus the mask E + r, and the cell of r, which the signers hold in shares.
    pub x: Vec<i64>,
    pub masked_noise: Fp,
    pub cell: usize,
    /// The challenge and the opened statistic.
    pub c: [i64; 256],
    pub v: Fp,
    /// (y + c s1, y' + c s2) if the cover cancelled. The second part follows from w to within its rounding.
    pub response: Option<Vec<i64>>,
    pub signed: bool,
}

/// Runs the online rounds of each attempt of a batch on a meter that keeps this log.
pub fn seen(
    meter: &mut Meter,
    log: &Log,
    group: &Group,
    params: &Params,
    mut ready: Ready,
) -> Vec<Option<Seen>> {
    let key = public(group);
    let (table, mu) = (OffsetTable::new(key.matrix()), key.mu(&formatted(b"", b"message").unwrap()));
    let sum = |a: Vec<Fp>, b: Vec<Fp>| a.iter().zip(b).map(|(&a, b)| a + b).collect::<Vec<Fp>>();
    let left = ready.coordinator.left();
    let each = |attempt| {
        let y = ready.coordinator.public_nonce(attempt).unwrap();
        let carried = ready.signers.iter().map(|signer| signer.carried(attempt).unwrap());
        let (mut test, cells) = carried.reduce(|a, b| (sum(a.0, b.0), sum(a.1, b.1))).unwrap();
        let signed = !sign(meter, &mut ready, &[attempt], b"message").unwrap().is_empty();
        let reply = |step| -> Option<Vec<Fp>> {
            let log = log.borrow();
            let at = log
                .iter()
                .find(|(hop, _)| (hop.phase, hop.step, hop.from_party) == (Phase::Online, step, false));
            at.map(|(_, message)| read_values(message))
        };
        let (packed, v, released) = (reply(1).unwrap(), reply(2), response_sum(log));
        let ay = key.matrix().apply(&y[..LEN_L]);
        let rounded =
            |j: usize| (packed[j / 2].value() >> (21 * (j % 2))) + phase(ay[j] + y[LEN_L + j]) as u64;
        let w: Vec<u16> = (0..LEN_K).map(|j| rounded(j) as u16 & 0x3fff).collect();
        let c = pick(&table, params.margin, &mu, &w)?.c;
        let response = released.filter(|sum| sum.iter().all(|x| x.value() < 128 * Q as u64)).map(|sum| {
            let z: Vec<Fq> = sum.iter().zip(&y).map(|(sum, &y)| Fq::reduce(sum.value()) + y).collect();
            let (az, ct) = (key.matrix().apply(&z), Challenge::of(&c).times(key.t()));
            let rest =
                (0..LEN_K).map(|j| Fq::reduce((w[j] as u64 * Q as u64 + (1 << 13)) >> 14) - az[j] + ct[j]);
            z.iter().copied().chain(rest).map(centred).collect()
        });
        let cell = cells.iter().position(|&bit| bit == Fp::ONE).expect("r lies in a cell");
        assert_eq!(cells.iter().filter(|&&bit| bit != Fp::ZERO).count(), 1, "r lies in one cell");
        let masked_noise = test[test.len() - 1];
        inverse_each(&mut test[..LEN_L + LEN_K]);
        let x = test[..LEN_L + LEN_K].iter().map(|x| x.centred()).collect();
        Some(Seen { x, masked_noise, cell, c, v: v?[0], response, signed })
    };
    left.into_iter().map(each).collect()
}

impl Seen {
    /// c s, by coefficient.
    pub fn shift(&self, s: &[i64]) -> Vec<i64> {
        Challenge::of(&self.c).times(&residues(s)).into_iter().map(centred).collect()
    }

    /// Whether v = -3 (2 <x, nu> + |nu|^2) + E + r for nu = 2 g c s, and the response came just if v admits r's cell.
    pub fn exact(&self, params: &Params, s: &[i64]) -> bool {
        let nu = self.shift(s).into_iter().enumerate().map(|(i, shift)| 2 * params.scale(i / 256) * shift);
        let theta: i64 = nu.zip(&self.x).map(|(nu, x)| -3 * (2 * x * nu + nu * nu)).sum();
        let admitted = moulin_core::statistic::admitted(params, self.v)[self.cell];
        self.v == Fp::from_i64(theta) + self.masked_noise && admitted == self.response.is_some()
    }
}
