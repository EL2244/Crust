//! A helper: batches, hand-offs and enrolments.
use crate::Abort;
use crate::batch::Batch;
use crate::hand;
use crate::key::Record;
use crate::key::Share;
use crate::order::Order;
use crate::pairs::Pairs;
use crate::profile::Holders;
use seed_engine::hash::Key;
use seed_engine::keys::Keys;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use zeroize::Zeroizing;

const STACK: usize = 1 << 17;

/// A helper's state. It must never be copied or restored.
pub struct Helper {
    share: Share,
    keys: Keys,
    layer: Zeroizing<Vec<Key>>,
    salt: Option<Salt>,
    /// The bytes of the newest salt, also after Join.
    drawn: Vec<u8>,
    work: Option<Box<Batch>>,
    used: [u64; 2],
    without: u64,
}

impl Helper {
    /// Order unless the share was made on these keys and is whole, and their terms fit the profile.
    pub fn new(share: Share, keys: Keys, pairs: &Pairs) -> Result<Helper, Abort> {
        ct::wiped!(STACK, {
            if !share.record.profile.fits(&keys.terms) || !share.fits(&keys, pairs) {
                return Err(Abort::Order);
            }
            let layer = pairs.layer(&share.record.kid);
            Ok(Helper {
                share,
                keys,
                layer,
                salt: None,
                drawn: Vec::new(),
                work: None,
                used: [0; 2],
                without: 0,
            })
        })
    }

    /// The public part of the key, as a claim that reports must bear out.
    pub fn record(&self) -> &Record {
        &self.share.record
    }

    /// The batches that it has joined since new, and their attempts.
    pub fn used(&self) -> [u64; 2] {
        self.used
    }

    /// The rows of the enrolment of these signers. Order unless they are T holders.
    pub fn enrol(&self, signers: Holders) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            if !self.share.record.profile.admits(signers) {
                return Err(Abort::Order);
            }
            Ok(hand::enrol(&self.share, &self.layer, signers))
        })
    }

    /// Gives a salt from fresh bytes. Order while a batch is in work, and Used if the salt equals the one before.
    pub fn salt(&mut self, fresh: &[u8; 64]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            if self.work.is_some() {
                return Err(Abort::Order);
            }
            let salt = Salt::draw(&self.keys, &self.share.record.kid, fresh);
            let out = salt.bytes().to_vec();
            if out == self.drawn {
                return Err(Abort::Used);
            }
            (self.salt, self.drawn) = (Some(salt), out.clone());
            Ok(out)
        })
    }

    /// Joins the batch of a request, forgets the salt and gives the message of Join. A refusal changes nothing, but keys
    /// that do not serve the profile are refused after the salt is gone.
    pub fn join(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (Some(salt), true) = (&self.salt, self.work.is_none()) else { return Err(Abort::Order) };
            let (request, p) = (Request::decode(request)?, &self.share.record.profile);
            request.admits(&self.keys, salt)?;
            let order = Order::decode(p, &request.body)?;
            if request.preparers != p.inner.all() {
                return Err(Abort::Order);
            }
            let Some(salt) = self.salt.take() else { return Err(Abort::Order) };
            let (batch, out) = Batch::start(&self.share, &self.keys, salt, (&request, &order), self.without)?;
            self.work = Some(Box::new(batch));
            self.used = [self.used[0] + 1, self.used[1] + order.counts[0] as u64];
            Ok(out)
        })
    }

    /// Whether the next reply goes to verdict.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.work {
            Some(batch) => batch.waits_for_verdict(),
            None => false,
        }
    }

    /// Takes a reply of the batch in work, and gives the next message. A refusal fails the batch.
    pub fn step(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Some(batch) = &mut self.work else { return Err(Abort::Order) };
            let out = batch.step(&self.share, &self.keys, reply);
            if out.is_err() {
                self.work = None;
            }
            out
        })
    }

    /// Takes the reply to Verdict. At a pass it gives the hand-off, and it keeps nothing of the batch. The caller erases
    /// the fresh bytes.
    pub fn verdict(&mut self, fresh: &[u8; 48], reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Some(batch) = self.work.take() else { return Err(Abort::Order) };
            let made = batch.finish(&self.share, reply)?;
            Ok(hand::send(&self.share, &self.layer, &made, fresh, self.without))
        })
    }

    /// Gives up the batch in work and the salt.
    pub fn abandon(&mut self) {
        (self.work, self.salt) = (None, None);
    }

    /// Leaves some rules out.
    #[cfg(feature = "lab")]
    pub fn leave_out(&mut self, rules: u64) {
        self.without = rules;
    }

    /// What a batch has made, in place of the hand-off.
    #[cfg(feature = "lab")]
    pub fn made(&mut self, reply: &[u8]) -> Result<crate::batch::Made, Abort> {
        self.work.take().ok_or(Abort::Order)?.finish(&self.share, reply)
    }

    /// The hand-off on given values.
    #[cfg(feature = "lab")]
    pub fn hand(&self, made: &crate::batch::Made, fresh: &[u8; 48]) -> Vec<u8> {
        hand::send(&self.share, &self.layer, made, fresh, self.without)
    }

    /// Its share and layer keys, as a cheater reads its own.
    #[cfg(feature = "lab")]
    pub fn own(&self) -> (&Share, &[Key]) {
        (&self.share, &self.layer)
    }
}
