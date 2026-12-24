//! Key generation in 32 rounds: that of majority Moulin, whose sum in round 24 also makes the tags, and then the tag test.
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::LEN_L;
use moulin_core::secret::Secret;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{Committee, SHARE, Share};
use moulin_majority::deal::{Both, none};
use moulin_majority::key::WIDE;
use moulin_majority::keygen::{self, narrow};
use moulin_majority::suite::{D, DQ};
use moulin_majority::{Abort, Step, require};

use crate::committee::ours;
use crate::tags::{HELD, TagTest, shift, stored, tag_products};

/// Rounds of majority Moulin's key generation: the commit point, whose reply leads to the sum that holds the tags after WIDE
/// values, and the round in which it stores. The four lists of the tag test come before that round.
const COMMIT: usize = 23;
const STORE: usize = 28;

/// A party's side of key generation, or the coordinator's follower.
pub struct KeyGen {
    pub(crate) inner: keygen::KeyGen,
    testing: Option<(Box<Share>, Box<TagTest>)>,
}

/// The key's part with x_0, the tag key and the masks of the tags, and then the test's elements.
fn joined<F: Scalar>(key: &[F], extra: &[F], held: usize) -> (Secret<Vec<F>>, Secret<Vec<F>>) {
    let mut all = Secret::new(key.to_vec());
    all.extend_from_slice(&extra[..held - key.len()]);
    (all, Secret::new(extra[held - key.len()..].to_vec()))
}

/// Adds the opened tags to their masks, which end the share.
fn unmask<F: Scalar>(held: &mut [F], opened: &[F]) {
    let first = held.len() - opened.len();
    for k in 0..opened.len() {
        held[first + k] = held[first + k] + opened[k];
    }
}

/// The public difference between s1 mod q and its masks, from the sums of both fields.
fn public_of(p: &[Fp], q: &[Fq]) -> Vec<Fq> {
    let mut public = Vec::new();
    for k in 0..LEN_L {
        public.push(narrow(p[k]) + q[k]);
    }
    public
}

impl KeyGen {
    /// Starts key generation. The arguments are those of majority Moulin.
    pub fn start(
        committee: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        seeds: &[[u8; 64]; 2],
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(ours(committee), Abort::Task)?;
            let (inner, message) = keygen::KeyGen::start(committee, kem_seed, task, seeds)?;
            Ok((Self { inner, testing: None }, message))
        })
    }

    /// The coordinator's follower.
    pub(crate) fn follow(committee: &Committee) -> Self {
        Self { inner: keygen::KeyGen::follow(committee), testing: None }
    }

    /// Key generation on a session of majority Moulin that has just started.
    pub(crate) fn on(inner: keygen::KeyGen) -> Self {
        Self { inner, testing: None }
    }

    /// The channel.
    pub(crate) fn channel(&self) -> &Channel {
        &self.inner.ch
    }

    /// The share before its tags, where masks stand for s1 mod q, and the test's elements.
    fn untagged(&self) -> (Both, Both) {
        let key = self.inner.held();
        let extra = &self.inner.extra;
        let (p, test) = joined(&key.0, &extra.0, HELD[0]);
        let (q, test_q) = joined(&key.1, &extra.1, HELD[1]);
        ((p, q), (test, test_q))
    }

    /// The test on the tagged share, from the sums of round 24.
    fn test(&mut self) -> TagTest {
        let p = &self.inner.sums.0;
        let q = &self.inner.sums.1;
        let (tags, tags_q) = (WIDE + SHARE + D, WIDE + LEN_L + DQ);
        let sums = (p[tags..].to_vec(), q[tags_q..].to_vec());
        if !self.inner.ch.is_party() {
            return TagTest::new(none(), none(), sums, none());
        }
        let (mut held, test) = self.untagged();
        let public = public_of(p, q);
        unmask::<Fp>(&mut held.0, &p[WIDE..tags]);
        unmask::<Fq>(&mut held.1, &q[WIDE..tags_q]);
        shift::<Fq, DQ>(&mut held.1, &public);
        self.inner.extra = none();
        self.inner.forget();
        TagTest::new(held, test, sums, none())
    }

    /// Rounds 2 to 27, and the start of the test. Majority Moulin's last message gives way to the test's first.
    fn early(&mut self, incoming: &[u8], seed: &[u8; 64]) -> Result<Step<Share>, Abort> {
        if self.inner.ch.round == COMMIT && self.inner.ch.is_party() {
            let (held, test) = self.untagged();
            self.inner.more =
                (tag_products::<Fp, D>(&held.0, &test.0), tag_products::<Fq, DQ>(&held.1, &test.1));
        }
        let step = self.inner.round(incoming, seed);
        self.inner.more = none();
        match step? {
            Step::Send(message) => Ok(Step::Send(message)),
            Step::Done(share, unsent) => {
                drop(Secret::new(unsent));
                let mut test = self.test();
                let first = test.start(&self.inner.ch);
                self.testing = Some((Box::new(share), Box::new(test)));
                Ok(Step::Send(self.inner.ch.send(first)))
            }
        }
    }

    /// Takes a reply and gives the next message. It ends with the share, which the caller stores before the last
    /// message leaves. The reply to that message goes to confirm. The call on reply 23 reads the seed, which must be
    /// uniform and must serve once.
    pub fn round(&mut self, incoming: &[u8], seed: &[u8; 64]) -> Result<Step<Share>, Abort> {
        ct::wiped!(131_072, {
            let Some((mut share, mut test)) = self.testing.take() else {
                if self.inner.ch.round < STORE {
                    return self.early(incoming, seed);
                }
                self.inner.ch.take(incoming)?;
                return Err(Abort::OutOfTurn);
            };
            let ch = &mut self.inner.ch;
            let landed = ch.take(incoming)?;
            if let Some(message) = test.step(ch, &landed)? {
                self.testing = Some((share, test));
                return Ok(Step::Send(ch.send(message)));
            }
            (share.mod_p, share.mod_q) = test.held();
            share.public.name = ch.view;
            let last = stored(ch);
            Ok(Step::Done(*share, ch.send(last)))
        })
    }

    /// Passes if all parties say that they stored their shares. Only then the party reports the public key.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            require(self.inner.ch.round == STORE + 4, Abort::OutOfTurn)?;
            self.inner.ch.take(incoming)?;
            Ok(())
        })
    }
}
