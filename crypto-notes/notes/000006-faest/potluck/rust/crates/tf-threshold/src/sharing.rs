//! Shamir sharing of a secret in the black box, such that each share is a seed plus public data.
//!
//! Every holder inputs a pad. The secret and the pads of the first `threshold - 1` holders fix a
//! polynomial, and the box opens, for each other holder, the *correction* that turns its pad into a
//! point of that polynomial. All of this is linear over GF(2^128), so holders can reveal a linear
//! function of the secret by sending the same function of their pads.

use crate::codec::{MALFORMED, Reader, encode};
use crate::key::shamir_point;
use crate::{PartyId, PartySet};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::Shared;
use tf_net::{Error, Result};

const NO_QUORUM: Error = Error::Refused("the signers are not a quorum of the pool");

/// What one party sends in an online round: a linear function of its pads, in round 1 under pairwise masks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Share {
    /// A whole word, as in `KeyShare`.
    pub(crate) party: usize,
    pub(crate) values: Vec<Gf128>,
}

tf_core::spare!(Share { party, values });

const _: () = assert!(size_of::<Share>() == size_of::<[usize; 4]>());
const _: fn(&Share) -> usize = |share| share.party;
impl Share {
    /// The encoding, which does not name the sender.
    pub fn to_bytes(&self) -> Vec<u8> {
        encode(&self.values)
    }

    /// Inverse of [`to_bytes`](Self::to_bytes), for a share that `party` sent.
    pub fn from_bytes(party: PartyId, bytes: &[u8]) -> Result<Self> {
        Ok(Self { party: party.into(), values: Reader::new(bytes).remaining_elements()? })
    }
}

/// Any `threshold` of `holders` can recover the secret.
#[derive(Clone, Copy)]
pub(crate) struct Sharing {
    pub holders: PartySet,
    pub threshold: usize,
}

impl Sharing {
    /// The number of holders that have a correction.
    pub fn corrected(self) -> usize {
        self.holders.len() + 1 - self.threshold
    }

    /// The corrections, one after the other, given the pad of every holder.
    pub fn deal(self, secret: &Shared, pads: &[Shared]) -> Shared {
        let points: Vec<_> = [Gf128::ZERO].into_iter().chain(self.holders.iter().map(shamir_point)).collect();
        let (fixed, others) = points.split_at(self.threshold);
        let weights = |&target| fixed.iter().map(|&point| lagrange(fixed, point, target)).collect();
        let weights: Vec<Vec<_>> = others.iter().map(weights).collect();
        Shared::combine(&[secret].into_iter().chain(pads).collect::<Vec<_>>(), |planes| {
            let mut values: Vec<_> = planes.iter().map(|plane| plane.to_elements()).collect();
            let (fixed, others) = values.split_at_mut(self.threshold);
            for (correction, weights) in others.iter_mut().zip(&weights) {
                weights
                    .iter()
                    .zip(&*fixed)
                    .for_each(|(&weight, value)| add_multiple(correction, weight, value));
            }
            BitMatrix::from_elements(&others.concat())
        })
    }

    /// Fails unless `quorum` is at least `threshold` holders.
    pub fn check(self, quorum: PartySet) -> Result<()> {
        let valid = quorum.is_subset(self.holders) && quorum.len() >= self.threshold;
        valid.then_some(()).ok_or(NO_QUORUM)
    }

    /// A `linear` function of the secret, from the same function of the pads of a quorum. If the shares
    /// are `weighted`, their senders have already multiplied them by their [`weight`]s.
    pub fn recover(
        self,
        corrections: &[Gf128],
        linear: impl Fn(&[Gf128]) -> Vec<Gf128>,
        shares: &[Share],
        weighted: bool,
    ) -> Result<Vec<Gf128>> {
        let quorum = PartySet::new(
            self.holders.iter().filter(|&holder| shares.iter().any(|share| share.party == holder.into())),
        );
        self.check(quorum)?;
        if quorum.len() != shares.len() {
            return Err(NO_QUORUM);
        }
        let mut secret = vec![Gf128::ZERO; shares[0].values.len()];
        let mut add = |weight, values: &[Gf128]| {
            (values.len() == secret.len()).then(|| add_multiple(&mut secret, weight, values)).ok_or(MALFORMED)
        };
        let corrected = self.holders.iter().skip(self.threshold - 1);
        let corrections = corrected.zip(corrections.chunks(corrections.len() / self.corrected()));
        for share in shares {
            let weight = weight(quorum, share.party as PartyId);
            add(if weighted { Gf128::ONE } else { weight }, &share.values)?;
            if let Some((_, correction)) =
                corrections.clone().find(|&(holder, _)| share.party == holder.into())
            {
                add(weight, &linear(correction))?;
            }
        }
        Ok(secret)
    }
}

/// The Lagrange coefficient of `member` when exactly `quorum` recovers a secret.
pub(crate) fn weight(quorum: PartySet, member: PartyId) -> Gf128 {
    lagrange(&quorum.iter().map(shamir_point).collect::<Vec<_>>(), shamir_point(member), Gf128::ZERO)
}

/// The value at `target` of the polynomial that is 1 at `point` and 0 at the other `points`.
fn lagrange(points: &[Gf128], point: Gf128, target: Gf128) -> Gf128 {
    let others = points.iter().filter(|&&other| other != point);
    let vanishing = |at: Gf128| others.clone().fold(Gf128::ONE, |product, &other| product * (at ^ other));
    vanishing(target) * vanishing(point).inverse()
}

/// `sum += weight * values`.
fn add_multiple(sum: &mut [Gf128], weight: Gf128, values: &[Gf128]) {
    assert_eq!(sum.len(), values.len());
    sum.iter_mut().zip(values).for_each(|(sum, &value)| *sum ^= weight * value);
}
