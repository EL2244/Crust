//! Shamir sharing of a secret in the box, such that each share is a pad plus public data.
//!
//! Every holder inputs a pad. The secret and the pads of the first `threshold - 1` holders fix a
//! polynomial. For each other holder the box opens the *correction* that turns its pad into a point
//! of that polynomial. All of this is linear over GF(2^128), so holders reveal a linear function of
//! the secret by sending the same function of their pads.

use crate::answer::{self, lagrange, point};
use crate::{MALFORMED, PartyId, PartySet, decode, encode, members};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::Shared;
use tf_net::{Error, Result};

const NO_QUORUM: Error = Error::Refused("t or more distinct signers of this presignature are required");

/// What one party sends in a signing round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Share {
    pub(crate) party: PartyId,
    pub(crate) values: Vec<Gf128>,
}

tf_core::spare!(Share { party, values });

impl Share {
    /// The encoding, which does not name the sender.
    pub fn to_bytes(&self) -> Vec<u8> {
        encode(&self.values)
    }

    /// Inverse of [`to_bytes`](Self::to_bytes), for a share that `party` sent.
    pub fn from_bytes(party: PartyId, bytes: &[u8]) -> Result<Self> {
        Ok(Self { party, values: decode(bytes)? })
    }
}

/// Any `threshold` of `holders` can recover the secret.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Sharing {
    pub holders: PartySet,
    pub threshold: usize,
}

tf_core::spare!(Sharing { holders, threshold });

impl Sharing {
    /// The number of holders that have a correction.
    pub fn corrected(self) -> usize {
        self.holders.len() + 1 - self.threshold
    }

    /// The corrections, one after the other, given the pad of every holder.
    pub fn deal(self, secret: &Shared, pads: &[Shared]) -> Shared {
        let weights = self.weights();
        Shared::combine(&[secret].into_iter().chain(pads).collect::<Vec<_>>(), |planes| {
            let values: Vec<_> = planes.iter().map(|plane| plane.to_elements()).collect();
            BitMatrix::from_elements(&self.corrections(&weights, &values))
        })
    }

    /// For each holder with a correction, the weights of the `threshold` values that fix the polynomial.
    fn weights(self) -> Vec<Gf128> {
        let holders = members(self.holders);
        let mut points = vec![Gf128::ZERO; 1];
        for i in 0..holders.len() {
            points.push(point(holders[i]));
        }
        let (fixed, others) = points.split_at(self.threshold);
        let mut weights = Vec::with_capacity(others.len() * fixed.len());
        for i in 0..others.len() * fixed.len() {
            weights.push(lagrange(fixed, fixed[i % fixed.len()], others[i / fixed.len()]));
        }
        weights
    }

    /// [`deal`](Self::deal) on one plane. `values` has the secret, and then the pads.
    fn corrections(self, weights: &[Gf128], values: &[Vec<Gf128>]) -> Vec<Gf128> {
        let (t, rows) = (self.threshold, values[0].len());
        let mut corrections = Vec::with_capacity(self.corrected() * rows);
        for k in 0..self.corrected() {
            corrections.extend_from_slice(&values[t + k]);
            for j in 0..t {
                add_multiple(&mut corrections[k * rows..], weights[k * t + j], &values[j]);
            }
        }
        corrections
    }

    /// Fails unless `quorum` is at least `threshold` holders.
    pub fn check(self, quorum: PartySet) -> Result<()> {
        if quorum.is_subset(self.holders) && quorum.len() >= self.threshold { Ok(()) } else { Err(NO_QUORUM) }
    }

    /// A `linear` function of the secret, from the same function of the pads of a quorum. If the
    /// shares are `weighted`, their senders have already multiplied them by their [`weight`]s.
    pub fn recover(
        self,
        corrections: &[Gf128],
        linear: impl Fn(&[Gf128]) -> Vec<Gf128>,
        shares: &[Share],
        weighted: bool,
    ) -> Result<Vec<Gf128>> {
        let holders = members(self.holders);
        let mut quorum = Vec::with_capacity(holders.len());
        for i in 0..holders.len() {
            if answered(shares, holders[i]) {
                quorum.push(holders[i]);
            }
        }
        if quorum.len() < self.threshold || quorum.len() != shares.len() {
            return Err(NO_QUORUM);
        }
        let rows = corrections.len() / self.corrected();
        let mut secret = linear(&vec![Gf128::ZERO; rows]);
        if !have_length(shares, secret.len()) {
            return Err(MALFORMED);
        }
        for i in 0..shares.len() {
            let weight = if weighted { Gf128::ONE } else { answer::weight(&quorum, shares[i].party) };
            add_multiple(&mut secret, weight, &shares[i].values);
        }
        for k in 0..self.corrected() {
            let holder = holders[self.threshold - 1 + k];
            if answered(shares, holder) {
                let image = linear(&corrections[k * rows..(k + 1) * rows]);
                add_multiple(&mut secret, answer::weight(&quorum, holder), &image);
            }
        }
        Ok(secret)
    }
}

fn answered(shares: &[Share], party: PartyId) -> bool {
    let mut found = false;
    for i in 0..shares.len() {
        found |= shares[i].party == party;
    }
    found
}

fn have_length(shares: &[Share], length: usize) -> bool {
    let mut all = true;
    for i in 0..shares.len() {
        all &= shares[i].values.len() == length;
    }
    all
}

/// Adds `weight * values[i]` to each `sums[i]`.
fn add_multiple(sums: &mut [Gf128], weight: Gf128, values: &[Gf128]) {
    for i in 0..sums.len() {
        sums[i] ^= weight * values[i];
    }
}

/// The Lagrange coefficient of `member` when exactly `quorum` recovers a secret.
pub(crate) fn weight(quorum: PartySet, member: PartyId) -> Gf128 {
    answer::weight(&members(quorum), member)
}
