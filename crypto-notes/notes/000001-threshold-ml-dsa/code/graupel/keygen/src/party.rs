//! One party in one key generation, from bytes to bytes.
use graupel::key::{Held, held};
use graupel::mark::NAME;
use graupel_reshare::{kem_public_key, place_taken};
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, PAIR_KEY, Round, Wiped};
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use moulin_mpc::error::Abort as Refused;
use moulin_mpc::parties::Side;
use moulin_mpc::rounds::nonces;
use moulin_mpc::session;

use crate::early::{Early, task_of};
use crate::error::{Abort, check};
use crate::late::{Late, Step};
use crate::upload::TRIAL_BOUND;
use crate::{Committee, place_of, valid};

/// The bytes of stack that a step overwrites when it ends.
const STACK: usize = 1 << 19;

/// The state from round 23 on, out of its box.
#[cfg(not(lean))]
macro_rules! unboxed {
    ($held:expr) => {
        $held.into_inner()
    };
}

#[cfg(lean)]
macro_rules! unboxed {
    ($held:expr) => {
        *$held
    };
}

/// What a party draws for one committee and for no other use.
pub struct Identity {
    /// The seed of its ML-KEM-1024 key.
    pub kem_seed: Held<64>,
    /// The secret hk under which it derives its coins.
    pub lasting: Held<64>,
}

/// A party between two rounds. Its secrets and the block of its state are erased when the session ends, by an abort too.
pub struct Party<E> {
    committee: Committee,
    lasting: Held<64>,
    trial: Option<u64>,
    early: Option<session::Party<Early<E>>>,
    late: Option<Wiped<Late>>,
}

impl<E: Engine> Party<E> {
    /// Starts on the coordinator's task and 64 fresh secret bytes, and gives the first message. The committee is the
    /// one that the caller was told to serve, and a task that names another is refused. standing holds the name of each
    /// record that stands at the host, damaged or whole, and the call refuses if one is for this committee and number.
    pub fn start(
        crs: &Crs,
        identity: &Identity,
        committee: &Committee,
        standing: &[[u8; NAME]],
        task: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            check(Abort::Committee, valid(committee))?;
            let own = kem_public_key(&identity.kem_seed);
            let place = place_of(&committee.keys, &own);
            check(Abort::Committee, place < committee.keys.len())?;
            let (due, coins) = (task_of(committee), Coins::new(&identity.lasting[..], fresh));
            check(Abort::Committee, !place_taken(standing, &due.committee, place as u8 + 1))?;
            due.is(task)?;
            let first = Round::new(nonces(Side::Signers), vec![coins.nonce(&due)]);
            let keys = Secret::new(vec![0; PAIR_KEY * committee.keys.len()]);
            let early =
                Early::new(Channel::party(due, 0, place, keys, None), committee, coins, &identity.kem_seed);
            check(Refused::Task.into(), early.served_by(crs))?;
            let (early, message) = session::Party::begin(early, first)?;
            let (committee, lasting) = (committee.clone(), held(&identity.lasting[..]));
            Ok((
                Self { committee, lasting, trial: Some(TRIAL_BOUND), early: Some(early), late: None },
                message,
            ))
        })
    }

    /// For tests: another bound for the trial block, or none. The block reads public values alone and takes most of
    /// a run's time, so runs that test other checks leave it out.
    #[cfg(feature = "testing")]
    pub fn with_trial(self, trial: Option<u64>) -> Self {
        Self { trial, ..self }
    }

    /// Takes the coordinator's reply to the last round.
    pub fn round(&mut self, crs: &Crs, reply: &[u8]) -> Result<Step, Abort> {
        ct::wiped!(STACK, { self.step(crs, reply) })
    }

    fn step(&mut self, crs: &Crs, reply: &[u8]) -> Result<Step, Abort> {
        let lasting = core::mem::replace(&mut self.lasting, held(&[0; 64]));
        if let Some(mut early) = self.early.take() {
            return match early.round(crs, reply)? {
                session::Step::Send(message) => {
                    (self.early, self.lasting) = (Some(early), lasting);
                    Ok(Step::Send(message))
                }
                session::Step::Done(checked) => {
                    let (late, step) = Late::begin(checked, self.committee.clone(), lasting, self.trial)?;
                    self.late = Some(Wiped::new(late));
                    Ok(step)
                }
                _ => Err(Refused::OutOfTurn.into()),
            };
        }
        let (late, step) = unboxed!(self.late.take().ok_or(Refused::OutOfTurn)?).round(reply)?;
        self.late = late;
        Ok(step)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use moulin_mpc::engine::Plain;

    #[test]
    fn a_party_starts_with_the_trial_block_and_ends_with_no_secret() {
        let identity = Identity { kem_seed: held(&[1; 64]), lasting: held(&[2; 64]) };
        let committee = Committee {
            threshold: 2,
            order: 0,
            keys: vec![kem_public_key(&[1; 64]), kem_public_key(&[3; 64])],
        };
        let (crs, task) = (crate::reference_string(&committee), task_of(&committee).write());
        let mut party = Party::<Plain>::start(&crs, &identity, &committee, &[], &task, &[4; 64]).unwrap().0;
        assert_eq!(party.trial.map(|bits| (f64::from_bits(bits).log2() * 1e6).round()), Some(-104.8e6));
        assert_eq!(party.lasting[..], [2; 64]);
        assert!(party.round(&crs, &[]).is_err());
        assert_eq!(party.lasting[..], [0; 64]);
    }
}
