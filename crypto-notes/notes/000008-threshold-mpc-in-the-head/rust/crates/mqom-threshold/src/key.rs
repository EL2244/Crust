//! Key shares and their generation.

use crate::answer::point;
use crate::session::{agree_on_name, check_box};
use crate::sharing::weight;
use crate::{MALFORMED, PartyId, PartySet, SecretBytes, Sid, fresh, quadratic, take_rows};
use mqom::{Params, PublicKey, SecretKey, equations};
use tf_core::guard::{guarded, guarded_deep};
use tf_core::shake::{Xof, tagged_hash};
use tf_core::{BitMatrix, Gf128, ct};
use tf_mpc::{Abb, Shared};
use tf_net::{Error, Net, Result, ensure};
use tf_threshold::MAX_PARTIES;

/// The number of shared secrets: the halves `w1` and `w2` of the key, `xi` and the tag.
pub(crate) const SECRETS: usize = 4;

/// A share of a signing key.
///
/// The secrets are Shamir shares over GF(2^128) of the two halves of the key, a random `xi` and the
/// tag `xi^5 + w2 xi^2 + w1 xi`. The tag lets the MPC detect a party that inputs a wrong share.
#[derive(Clone)]
pub struct KeyShare {
    pub(crate) public_key: PublicKey,
    /// Names the run of key generation.
    pub(crate) group: [u8; 32],
    parties: usize,
    pub(crate) threshold: usize,
    pub(crate) me: PartyId,
    pub(crate) secrets: Box<[Gf128; SECRETS]>,
    /// Entry `j` is known to this party and to party `j` alone.
    pub(crate) pair_keys: Vec<[u8; 32]>,
}

tf_core::spare!(KeyShare { public_key, group, parties, threshold, me, secrets, pair_keys });

/// Generates a key that nobody ever holds. A party's number on the channels becomes its identity.
///
/// Each party saves its share and calls [`confirm`] before it publishes the public key.
pub fn generate(abb: &mut dyn Abb, params: &Params, threshold: usize) -> Result<KeyShare> {
    guarded_deep(|| generate_inner(abb, params, threshold))
}

fn generate_inner(abb: &mut dyn Abb, params: &Params, threshold: usize) -> Result<KeyShare> {
    let (parties, me) = (abb.net().parties(), abb.net().me() as PartyId);
    check_shape(threshold, parties)?;
    check_box(abb, threshold)?;
    abb.net().meter().stage("keygen");
    let group = agree_on_name(abb.net(), &[b"generate", params.name().as_bytes(), &[threshold as u8]])?;
    let pair_keys = exchange_pair_keys(abb.net())?.as_chunks().0.to_vec();

    let seed = abb.random(1, 256)?;
    let seed = abb.open(&[&seed])?[0].to_bytes().try_into().expect("256 bits");
    let key_and_xi = abb.random(3, 128)?;
    let key = key_and_xi.select_rows(0..2).reshape(1, 256);
    let y = quadratic::values(abb, params, &equations::expand(params, &seed), &key)?;
    let [x, z] = tag_factors(&key_and_xi);
    let terms = abb.gf128_mul(&x, &z)?;
    let y = abb.open(&[&y])?[0].to_bytes().try_into().expect("256 bits");

    let secrets = Shared::stack(&[&key_and_xi, &(terms.select_rows([0]) ^ &terms.select_rows([1]))]);
    let coins = abb.random(SECRETS * (threshold - 1), 128)?;
    let public_key = PublicKey { params: *params, seed, y };
    let mut share =
        KeyShare { public_key, group, parties, threshold, me, secrets: Default::default(), pair_keys };
    for holder in share.parties().iter() {
        let dealt = Shared::combine(&[&secrets, &coins], |planes| deal(planes[0], planes[1], holder));
        if let Some(dealt) = abb.open_to(holder.into(), &dealt)? {
            *share.secrets = take_rows(dealt);
        }
    }
    Ok(share)
}

/// Tells the other parties that this party has durably saved `share`, and waits until each has said
/// the same. On failure, keep the share: other parties may have heard from everyone.
pub fn confirm(net: &mut Net, share: &KeyShare) -> Result<()> {
    guarded(|| confirm_inner(net, share))
}

fn confirm_inner(net: &mut Net, share: &KeyShare) -> Result<()> {
    share.check_channels(net)?;
    net.meter().stage("keygen");
    let digest = share.group_digest();
    ensure(net.exchange(&digest)?.iter().all(|theirs| *theirs == digest), "confirmation of the public key")
}

/// Splits an existing key on one machine. Share `i` is for party `i`. The threshold protects nothing
/// until `secret` is erased.
pub fn split(secret: &SecretKey, threshold: usize, parties: usize) -> Result<Vec<KeyShare>> {
    guarded(|| split_inner(secret, threshold, parties))
}

fn split_inner(secret: &SecretKey, threshold: usize, parties: usize) -> Result<Vec<KeyShare>> {
    check_shape(threshold, parties)?;
    let [w1, w2] = take_rows(BitMatrix::from_bytes(2, 128, secret.solution()));
    let xi = Gf128::from_bytes(fresh());
    let square = xi * xi;
    let mut secrets =
        BitMatrix::from_elements(&[w1, w2, xi, (xi * ((square * square) ^ w1)) ^ (square * w2)]);
    let mut coins = BitMatrix::zero(SECRETS * (threshold - 1), 128);
    coins.words_mut().fill_with(|| u64::from_le_bytes(fresh()));
    let (public_key, group) = (*secret.public_key(), fresh());
    let mut pairs: Vec<[u8; 32]> = (0..parties * parties).map(|_| fresh()).collect();
    let share = |me: usize| KeyShare {
        public_key,
        group,
        parties,
        threshold,
        me: me as PartyId,
        secrets: Box::new(take_rows(deal(&secrets, &coins, me as PartyId))),
        pair_keys: (0..parties).map(|other| pairs[me.min(other) * parties + me.max(other)]).collect(),
    };
    let shares = (0..parties).map(share).collect();
    ct::wipe(secrets.words_mut());
    ct::wipe(coins.words_mut());
    ct::wipe(&mut pairs);
    Ok(shares)
}

/// The tag is the sum of two products. Given rows that start with `w1`, `w2` and `xi`, these are
/// the left factors `xi`, `xi^2` and the right factors `xi^4 + w1`, `w2`. Squaring is linear.
pub(crate) fn tag_factors(secrets: &Shared) -> [Shared; 2] {
    let factors = |side| {
        secrets.map(|plane| BitMatrix::from_elements(&factors(&take_rows(plane.select_rows(0..3)), side)))
    };
    [factors(0), factors(1)]
}

/// [`tag_factors`] on one plane.
fn factors(&[w1, w2, xi]: &[Gf128; 3], side: usize) -> [Gf128; 2] {
    let square = xi * xi;
    [[xi, square], [(square * square) ^ w1, w2]][side]
}

fn check_shape(threshold: usize, parties: usize) -> Result<()> {
    if parties > MAX_PARTIES || !(2..=parties).contains(&threshold) {
        return Err(Error::Refused("2 <= threshold <= parties <= 32 is required"));
    }
    Ok(())
}

/// A 32-byte key for each party, which is the sum of a fresh part from each of the two.
fn exchange_pair_keys(net: &mut Net) -> Result<SecretBytes> {
    let mut keys = SecretBytes::from(vec![0; 32 * net.parties()]);
    keys.as_chunks_mut::<32>().0.fill_with(fresh);
    for peer in net.peers() {
        net.send(peer, &keys[32 * peer..][..32])?;
    }
    for peer in net.peers() {
        let part = SecretBytes::from(net.recv(peer, 32)?);
        keys[32 * peer..].iter_mut().zip(part.iter()).for_each(|(byte, theirs)| *byte ^= theirs);
    }
    Ok(keys)
}

/// The Shamir shares of `party`, with `coins` as the polynomials' other coefficients. Linear in both.
fn deal(secrets: &BitMatrix, coins: &BitMatrix, party: PartyId) -> BitMatrix {
    let mut coefficients = [secrets.to_elements(), coins.to_elements()];
    let shares = shares(&coefficients[0], &coefficients[1], party);
    coefficients.iter_mut().for_each(|part| ct::wipe(part));
    BitMatrix::from_elements(&shares)
}

/// [`deal`] on elements, by Horner's rule.
fn shares(secrets: &[Gf128], coins: &[Gf128], party: PartyId) -> [Gf128; SECRETS] {
    let (mut shares, point) = ([Gf128::ZERO; SECRETS], point(party));
    for i in 0..coins.len() {
        let at = coins.len() - 1 - i;
        shares[at % SECRETS] = (shares[at % SECRETS] ^ coins[at]) * point;
    }
    for i in 0..SECRETS {
        shares[i] ^= secrets[i];
    }
    shares
}

impl KeyShare {
    /// The group's public key, an ordinary MQOM key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public_key
    }

    /// The identity of this share's holder.
    pub fn me(&self) -> PartyId {
        self.me
    }

    /// The fewest parties that can sign.
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// All key holders.
    pub fn parties(&self) -> PartySet {
        PartySet::all(self.parties)
    }

    /// The encoding, which is secret and not encrypted.
    pub fn to_bytes(&self) -> SecretBytes {
        guarded(|| self.to_bytes_inner())
    }

    fn to_bytes_inner(&self) -> SecretBytes {
        let mut bytes = Vec::with_capacity(200 + 32 * self.parties);
        bytes.extend(self.public_key.to_bytes());
        bytes.extend(self.group);
        bytes.extend([self.parties as u8, self.threshold as u8, self.me]);
        self.secrets.iter().for_each(|secret| bytes.extend(secret.to_bytes()));
        bytes.extend(self.pair_keys.as_flattened());
        bytes.extend(checksum(&self.public_key.params, &bytes));
        bytes.into()
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        guarded(|| Self::from_bytes_inner(bytes))
    }

    fn from_bytes_inner(bytes: &[u8]) -> Result<Self> {
        let (body, sum) = bytes.split_last_chunk::<32>().ok_or(MALFORMED)?;
        let params = Params::ALL.into_iter().find(|params| ct::eq(sum, &checksum(params, body)));
        let (public_key, rest) = body.split_first_chunk().ok_or(MALFORMED)?;
        let (&group, rest) = rest.split_first_chunk().ok_or(MALFORMED)?;
        let (&[parties, threshold, me], rest) = rest.split_first_chunk().ok_or(MALFORMED)?;
        let (secrets, pair_keys) = rest.split_first_chunk::<{ 16 * SECRETS }>().ok_or(MALFORMED)?;
        let (parties, threshold) = (parties.into(), threshold.into());
        check_shape(threshold, parties)?;
        if usize::from(me) >= parties || pair_keys.len() != 32 * parties {
            return Err(MALFORMED);
        }
        Ok(Self {
            public_key: PublicKey::from_bytes(params.ok_or(MALFORMED)?, public_key),
            group,
            parties,
            threshold,
            me,
            secrets: Box::new(take_rows(BitMatrix::from_bytes(SECRETS, 128, secrets))),
            pair_keys: pair_keys.as_chunks().0.to_vec(),
        })
    }

    /// Names this share without depending on its secrets.
    pub fn fingerprint(&self) -> [u8; 32] {
        tagged_hash("tmqom share", &[&self.group_digest(), &[self.me]]).bytes()
    }

    /// Names the key and the way it is shared; the same at every party.
    pub(crate) fn group_digest(&self) -> [u8; 32] {
        let shape = [self.parties as u8, self.threshold as u8];
        tagged_hash("tmqom group", &[&label(&self.public_key), &self.group, &shape]).bytes()
    }

    /// Whether every member of `set` is a key holder.
    pub(crate) fn holds(&self, set: PartySet) -> bool {
        u64::from(u32::from_le_bytes(set.to_bytes())) >> self.parties == 0
    }

    pub(crate) fn check_channels(&self, net: &Net) -> Result<()> {
        if (net.parties(), net.me()) != (self.parties, self.me.into()) {
            return Err(Error::Refused("the channels do not connect this party to its whole group"));
        }
        Ok(())
    }

    /// This party's summands of the secrets when exactly `contributors` take part.
    pub(crate) fn summands(&self, contributors: PartySet) -> [Gf128; SECRETS] {
        let (weight, mut summands) = (weight(contributors, self.me), *self.secrets);
        for i in 0..SECRETS {
            summands[i] = weight * summands[i];
        }
        summands
    }

    /// The mask of round 1, which only this party and `other` can compute.
    pub(crate) fn mask(
        &self,
        other: PartyId,
        sid: &Sid,
        signers: &[PartyId],
        quorum: PartySet,
        digest: &[u8; 32],
    ) -> Xof<136> {
        let key = &self.pair_keys[usize::from(other)];
        tagged_hash(
            "tmqom pair PRF",
            &[key, &label(&self.public_key), sid, signers, &quorum.to_bytes(), digest],
        )
    }
}

impl Drop for KeyShare {
    fn drop(&mut self) {
        ct::wipe(&mut *self.secrets);
        ct::wipe(&mut self.pair_keys);
    }
}

/// A digest of the parameter set and the public key.
pub(crate) fn label(key: &PublicKey) -> [u8; 32] {
    tagged_hash("tmqom key", &[key.set().name().as_bytes(), &key.to_bytes()]).bytes()
}

fn checksum(params: &Params, body: &[u8]) -> [u8; 32] {
    tagged_hash("tmqom key file", &[params.name().as_bytes(), body]).bytes()
}
