//! Key generation in the sealed form. The state owns the keys, which count its salts.
use super::Keygen;
use super::program;
use super::stand_in;
use crate::Abort;
use crate::key::STACK;
use crate::key::Share;
use crate::key::recorded;
use crate::profile::Profile;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::name::Salt;

/// A holder's keys, with the key generation in work, if any.
pub struct Maker {
    keys: Keys,
    work: Option<Keygen>,
}

impl Maker {
    /// With no run in work.
    pub fn new(keys: Keys) -> Maker {
        Maker { keys, work: None }
    }

    /// Ends the run in work, starts another one and gives its salt. The 64 bytes need not be secret. Order unless
    /// profile and keys are sealed and the keys fit the caller's record, as in Keygen::new.
    pub fn start(
        &mut self,
        profile: &Profile,
        (dealer, kems): (Option<&[u8]>, &[Vec<u8>]),
        fresh: &[u8; 64],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.work = None;
            let keys = &mut self.keys;
            if !profile.sealed || !recorded(keys, dealer, kems) {
                return Err(Abort::Order);
            }
            let ((plan, layout), named) = (program(profile, &keys.terms)?, stand_in(profile, &keys.terms));
            let salt = Salt::sealed(keys, &named, &named, fresh)?;
            let out = salt.bytes().to_vec();
            self.work = Some(Keygen {
                profile: *profile,
                terms: keys.terms,
                me: keys.me,
                setup: Box::new(*keys.digest()),
                layout,
                waiting: Some((salt, plan)),
                run: None,
                fresh: Box::new([0; 32]),
                s1: vec![[0; 256]; 5],
                s2: vec![[0; 256]; 6],
                #[cfg(feature = "lab")]
                without: 0,
            });
            Ok(out)
        })
    }

    /// As Keygen::step.
    pub fn step(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.work {
            Some(work) => work.step(&self.keys, incoming),
            None => Err(Abort::Order),
        }
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.work {
            Some(work) => work.waits_for_verdict(),
            None => false,
        }
    }

    /// Takes the reply to Verdict, ends the run, and gives the share if this holder passes. Used if its kid is among
    /// the names of keys that the caller holds or has held.
    pub fn finish(&mut self, held: &[Digest], reply: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            let mut share = self.work.take().ok_or(Abort::Order)?.finish(reply)?;
            if held.contains(&share.group.kid) {
                return Err(Abort::Used);
            }
            share.derive_own(&self.keys)?;
            share.bind(Origin::Run, &self.keys.digest()[..]);
            Ok(share)
        })
    }

    /// Ends the run in work, and gives the keys back.
    pub fn keys(self) -> Keys {
        self.keys
    }
}
