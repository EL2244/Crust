//! What key generation and resharing add to the engine's first rounds: pair keys from ML-KEM, and Shamir shares of
//! masks that each signer deals to the receivers under one-time encryption.
use crate::binding::stored_key;
use crate::channel::{Channel, Landed, PAIR_KEY, Round};
use crate::coins::Coins;
use crate::committee::Committee;
use crate::convert::{WIDE, low_degree, of_wide, share_out};
use crate::engine::{Draws, Long, WIDE as WIDE_LAW, wide};
use crate::error::{Abort, check};
use crate::ext::{KEM_CIPHERTEXT, decapsulate, encapsulate};
use crate::field::{Fp, Fq, Scalar};
use crate::hash::{Digest, Stream, prf, uniform};
use crate::keygen::program::dealing_weights;
use crate::labels;
use crate::parties::Side;
use crate::program::Program;
use crate::rounds::{DEALT_P, DEALT_Q, TESTS_P, deal_test};
use crate::secret::Secret;
use crate::share::SHARE_P;
use crate::toss::Coin;
use crate::wire::{Vector, read_into, write_values};

/// The ciphertexts that a party sends to make pair keys, and their secrets, by rising place.
pub struct Encapsulated {
    pub ciphertexts: Vec<u8>,
    pub secrets: Secret<Vec<u8>>,
}

impl Encapsulated {
    pub fn none() -> Self {
        Self { ciphertexts: Vec::new(), secrets: Secret::new(Vec::new()) }
    }

    /// C8, and one ciphertext to the holder of this key, which has this number.
    fn add(&mut self, key: &[u8], number: u16, coins: &Coins) -> Result<(), Abort> {
        let random = Secret::new(coins.early(b"kem", number)?.bytes::<32>());
        match encapsulate(key, &random) {
            Some((ciphertext, secret)) => {
                self.ciphertexts.extend_from_slice(&ciphertext);
                self.secrets.extend_from_slice(&secret);
                Ok(())
            }
            None => Err(Abort::KemKey),
        }
    }

    /// One ciphertext for each place with which this session makes a key. The committees are those of the signers
    /// and of the new parties.
    pub fn new(channel: &Channel, old: &Committee, new: &Committee, coins: &Coins) -> Result<Self, Abort> {
        let (keyed, mut out, mut valid) = (channel.parties.keyed(channel.place), Self::none(), true);
        for k in 0..keyed.len() {
            let (index, number) = (channel.parties.index(keyed[k]), channel.parties.number(keyed[k]));
            if channel.parties.is_new(keyed[k]) {
                valid &= out.add(new.key(index), number, coins).is_ok();
            } else {
                valid &= out.add(old.key(index), number, coins).is_ok();
            }
        }
        check(Abort::KemKey, valid)?;
        Ok(out)
    }

    /// Sets the key with place j from the k-th ciphertext of each direction. It joins both secrets, under a context
    /// and both ciphertexts in rising order of sender.
    fn set_key(
        &self,
        channel: &mut Channel,
        seed: &[u8],
        context: &Digest,
        got: &[u8],
        k: usize,
        j: usize,
    ) -> bool {
        let (start, end) = (KEM_CIPHERTEXT * k, KEM_CIPHERTEXT * (k + 1));
        let theirs = match decapsulate(seed, &got[start..end]) {
            Some(secret) => secret,
            None => return false,
        };
        let (mut lower, mut higher) = (self.ciphertexts[start..end].to_vec(), got[start..end].to_vec());
        if j < channel.place {
            (lower, higher) = (higher, lower);
        }
        let (me, other) = (channel.parties.number_bytes(channel.place), channel.parties.number_bytes(j));
        let sent =
            prf(&self.secrets[32 * k..32 * (k + 1)], labels::PAIR, &[&me, &other, context, &lower, &higher]);
        let came = prf(&theirs, labels::PAIR, &[&other, &me, context, &lower, &higher]);
        channel.set_key(j, &joined(sent, came)[..]);
        true
    }

    /// Sets the pair keys from the ciphertexts that came, by rising place, and erases the secrets.
    pub fn set_keys(
        &mut self,
        channel: &mut Channel,
        seed: &[u8],
        context: &Digest,
        got: &[u8],
    ) -> Result<(), Abort> {
        let (keyed, mut valid) = (channel.parties.keyed(channel.place), true);
        for k in 0..keyed.len() {
            valid &= self.set_key(channel, seed, context, got, k, keyed[k]);
        }
        self.secrets = Secret::new(Vec::new());
        check(Abort::KemKey, valid)
    }
}

pub fn joined(mut a: Stream, mut b: Stream) -> Secret<[u8; PAIR_KEY]> {
    let (mut key, other) = (Secret::new(a.bytes::<PAIR_KEY>()), Secret::new(b.bytes::<PAIR_KEY>()));
    for i in 0..PAIR_KEY {
        key[i] ^= other[i];
    }
    key
}

/// The keys that a share keeps for the other receivers, by index, with zeros at the party's own.
pub fn stored_keys(channel: &Channel, receivers: Side) -> Secret<Vec<u8>> {
    let group = channel.parties.places(receivers);
    let mut keys = Secret::new(vec![0; PAIR_KEY * (group.end - group.start)]);
    for place in group.start..group.end {
        if place != channel.place {
            let at = PAIR_KEY * (place - group.start);
            keys[at..at + PAIR_KEY].copy_from_slice(&stored_key(channel, place)[..]);
        }
    }
    keys
}

/// What one receiver holds of the dealt polynomials: its points mod P and mod q.
pub struct Points {
    pub mod_p: Secret<Vec<Fp>>,
    pub mod_q: Secret<Vec<Fq>>,
}

fn encrypt<F: Scalar>(out: &mut Vec<u8>, values: &[F], stream: &mut Stream) -> Result<(), Abort> {
    let mut hidden = uniform::<F>(stream, values.len())?;
    for i in 0..values.len() {
        hidden[i] = hidden[i] + values[i];
    }
    out.extend_from_slice(&write_values(&hidden));
    Ok(())
}

fn decrypt<F: Scalar>(sums: &mut [F], bytes: &[u8], stream: &mut Stream) -> Result<(), Abort> {
    let (pad, mut hidden) = (uniform::<F>(stream, sums.len())?, Vec::<F>::new());
    read_into(bytes, &mut hidden);
    for i in 0..sums.len() {
        sums[i] = sums[i] + hidden[i] - pad[i];
    }
    Ok(())
}

impl Points {
    pub fn zero() -> Self {
        Self { mod_p: Secret::new(vec![Fp::ZERO; DEALT_P]), mod_q: Secret::new(vec![Fq::ZERO; DEALT_Q]) }
    }

    fn add_from(&mut self, channel: &Channel, other: usize, entry: &[u8]) -> Result<(), Abort> {
        let (cut, mut stream) = (Vector::values(DEALT_P).len(), channel.key_stream(other, false));
        decrypt(&mut self.mod_p, &entry[..cut], &mut stream)?;
        decrypt(&mut self.mod_q, &entry[cut..], &mut stream)
    }

    /// Adds the points that all other signers encrypted to this party in field i.
    pub fn add_dealt(&mut self, channel: &Channel, landed: &Landed, i: usize) -> Result<(), Abort> {
        let (mut k, mut drawn) = (0, true);
        for other in 0..channel.parties.signers.len() {
            if other != channel.place {
                drawn &= self.add_from(channel, other, landed.handed(i, k)).is_ok();
                k += 1;
            }
        }
        check(Abort::Draw, drawn)
    }

    /// The six masked sums that a receiver lists on its points mod P, under the vectors of toss 4.
    pub fn test_values(&self, toss: &Coin) -> Result<Vec<u8>, Abort> {
        let (weights, mut values) = (dealing_weights(toss)?, Vec::new());
        for l in 0..TESTS_P {
            values.push(self.mod_p[SHARE_P + l] + inner(&weights[l], &self.mod_p));
        }
        Ok(write_values(&values))
    }
}

fn inner(weights: &[Fp], values: &[Fp]) -> Fp {
    let mut sum = Fp::ZERO;
    for i in 0..weights.len() {
        sum = sum + weights[i] * values[i];
    }
    sum
}

/// A signer's wide integers wm and wb.
pub fn wide_integers(coins: &Coins) -> Result<Long, Abort> {
    Ok(wide(&Draws::fresh(coins.early(b"wide", 0)?), "wide", 0, WIDE_LAW, WIDE))
}

pub fn encrypt_to(
    channel: &Channel,
    other: usize,
    mod_p: &[Fp],
    mod_q: &[Fq],
    out: &mut Vec<u8>,
) -> Result<(), Abort> {
    let mut stream = channel.key_stream(other, true);
    encrypt(out, mod_p, &mut stream)?;
    encrypt(out, mod_q, &mut stream)
}

/// Shares this signer's parts of the masks mod P, and its wide integers mod q, on polynomials of degree below the
/// receivers' threshold. It gives the encryptions to the other receivers, and its own points if it is a receiver.
pub fn deal(
    channel: &Channel,
    coins: &Coins,
    to: Side,
    receivers: &Committee,
    masks: &[Fp],
    wide: &[i128],
) -> Result<(Vec<u8>, Points), Abort> {
    let mut narrow = Secret::new(Vec::with_capacity(wide.len()));
    for i in 0..wide.len() {
        narrow.push(of_wide::<Fq>(wide[i]));
    }
    let (t, n, first) = (receivers.threshold(), receivers.size(), channel.parties.places(to).start);
    let mod_p = share_out(masks, t, n, &mut coins.early(b"deal", 0)?)?;
    let mod_q = share_out(&narrow, t, n, &mut coins.early(b"deal", 1)?)?;
    let (mut out, mut own, mut drawn) = (Vec::new(), Points::zero(), true);
    for k in 0..n {
        if first + k == channel.place {
            own.mod_p.copy_from_slice(&mod_p[k]);
            own.mod_q.copy_from_slice(&mod_q[k]);
        } else {
            drawn &= encrypt_to(channel, first + k, &mod_p[k], &mod_q[k], &mut out).is_ok();
        }
    }
    check(Abort::Draw, drawn)?;
    Ok((out, own))
}

/// The program's first round of openings: the six sums at 0, the receivers' lists, and the other openings.
pub fn test_round(pending: &[Fp], receivers: Side, listed: Vec<u8>) -> Round {
    let data = vec![write_values(&pending[..TESTS_P]), listed, write_values(&pending[TESTS_P..])];
    Round::new(deal_test(receivers, pending.len() - TESTS_P), data)
}

/// Gives the program the openings of that round.
pub fn receive_test(program: &mut Program, landed: &Landed) {
    let mut opened = landed.values::<Fp>(0);
    opened.extend_from_slice(&landed.values::<Fp>(2));
    program.receive(&opened);
}

/// C9: the opened sums at 0 and the listed sums at 1 to N lie on polynomials of degree below the threshold.
pub fn test_degree(landed: &Landed, threshold: usize) -> Result<(), Abort> {
    let mut points = landed.values::<Fp>(0);
    points.extend_from_slice(&landed.listed::<Fp>(1));
    check(Abort::DegreeModP, low_degree(points, TESTS_P, threshold))
}
