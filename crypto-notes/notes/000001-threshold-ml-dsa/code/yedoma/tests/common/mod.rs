//! Runs of batches and of signing through a coordinator, on the meter.
#![allow(dead_code)]
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use keys::Record;
use mldsa::Set::MlDsa65;
use seed_engine::Set;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::program::members;
use yedoma::coordinator::Turn;
use yedoma::import::{keep, split, take};
use yedoma::key::{Group, Share};
use yedoma::profile::Profile;
use yedoma::{Abort, Approval, Coordinator, Party};

#[cfg(feature = "lab")]
pub mod hand;
pub mod keys;
#[cfg(feature = "lab")]
pub mod lab;
#[cfg(all(feature = "sealed", feature = "lab"))]
pub mod replay;
pub mod standard;

/// Why a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    /// A party refused, or a message to it or from it was dropped.
    Party(usize, Silence<Abort>),
    /// The coordinator refused.
    Coordinator(Abort),
    /// No attempt or no gate is ready, or the last batch has run.
    Empty,
}

/// All holders and one coordinator.
pub struct World {
    pub parties: Vec<Party>,
    pub coordinator: Coordinator,
    pub preparers: Vec<usize>,
    pub seeds: Seeds,
    pub batches: u64,
    pub terms: Terms,
    pub setup: [u8; 64],
    /// Bytes that a holder stores.
    pub stored: usize,
    /// Signing stops when this many batches have run.
    pub last: u64,
    /// A trusted party runs the batches, and leaves their clear values.
    #[cfg(feature = "lab")]
    pub ideal: Option<yedoma::ideal::Twist>,
    #[cfg(feature = "lab")]
    pub clear: lab::Record,
}

pub fn of<T>(ids: &[usize], replies: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Fail> {
    all(replies).map_err(|(i, why)| Fail::Party(ids[i], why))
}

/// The terms of a set-up for a profile, before a record names the holders.
pub fn terms(p: &Profile, long: Long) -> Terms {
    Terms { n: p.n, f: p.f, holders: [0; 64], long, slots: p.slots }
}

/// ML-DSA.KeyGen on a seed.
pub fn stock_key(seed: &[u8; 32]) -> (Vec<u8>, zeroize::Zeroizing<Vec<u8>>) {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], zeroize::Zeroizing::new(vec![0; MlDsa65.sk_len()]));
    assert!(mldsa::keygen(MlDsa65, seed, &mut pk, &mut sk));
    (pk, sk)
}

/// The public key that authenticates the links of the owner of imported keys.
pub const OWNER: &[u8] = &[9; 32];

/// The shares of a stock key, on these keys.
pub fn deal(
    p: &Profile,
    (keys, record): (&[Keys], &Record),
    seed: &[u8; 32],
    fresh: &[u8; 64],
) -> Result<Vec<Share>, Abort> {
    let ((pk, sk), (terms, name)) = (stock_key(seed), record.reported(keys).ok_or(Abort::Order)?);
    let dealt = split(p, &terms, (&record.kems, OWNER, &name), &keep(&sk), fresh)?;
    (0..p.n).map(|j| take(p, (OWNER, &[]), record.with(&keys[j]), &pk, &dealt[j])).collect()
}

impl World {
    /// A dealt key and a dealt set-up.
    pub fn dealt(p: &Profile, long: Long, seeds: Seeds) -> World {
        let record = Record::dealt(p.n, seeds);
        let keys = record.deal(&terms(p, long), &seeds.get("set-up", 0, 0));
        #[cfg(feature = "sealed")]
        let keys = if p.sealed() { keys::attached(keys, seeds) } else { keys };
        let shares = deal(p, (&keys, &record), &seeds.get("key", 0, 0), &seeds.get("split", 0, 0));
        World::of(shares.expect("a key"), keys, seeds)
    }

    /// A set-up and a key generation on the meter.
    pub fn generated(m: &mut Meter, p: &Profile, long: Long, seeds: Seeds) -> Result<World, Abort> {
        #[cfg(feature = "sealed")]
        if p.sealed() {
            let (mut keys, record) = keys::ran_sealed(m, &terms(p, long), seeds)?;
            let shares = keys::generate_sealed(m, p, (&mut keys, &record), seeds)?;
            return Ok(World::on(m, shares, keys, seeds));
        }
        let (keys, record) = keys::ran(m, &terms(p, long), seeds)?;
        let shares = keys::generate(m, p, (&keys, &record), seeds, 0)?;
        Ok(World::on(m, shares, keys, seeds))
    }

    /// The first holders prepare, the first of them are online, and the last of these approve.
    pub fn of(shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds) -> World {
        World::on(&mut Meter::new(keys.len()), shares, keys, seeds)
    }

    /// The same, and the meter counts the start of the coordinator, which reads the group from its bytes.
    pub fn on(m: &mut Meter, shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds) -> World {
        let (terms, setup) = (keys[0].terms, keys[0].name);
        let stored = shares[0].stored_bytes() + keys[0].stored_bytes();
        #[allow(unused_mut)]
        let mut parties: Vec<_> =
            shares.into_iter().zip(keys).map(|(s, k)| Party::new(s, k).expect("they fit")).collect();
        let p = parties[0].group().profile;
        let (preparers, online): (Set, Set) = ((1 << p.m) - 1, (1 << p.t) - 1);
        #[cfg(feature = "sealed")]
        parties.iter_mut().for_each(|x| x.admit_guards(&[if p.fixed { online } else { preparers }]));
        let approvers = online >> (p.t - p.approvers) << (p.t - p.approvers);
        let group = parties[0].group().encode();
        let start =
            || Coordinator::new(&Group::decode(&group)?, &terms, &setup, preparers, online, approvers);
        let coordinator = m.coordinator(start).unwrap();
        World {
            parties,
            coordinator,
            preparers: members(preparers),
            seeds,
            batches: 0,
            terms,
            setup,
            stored,
            last: u64::MAX,
            #[cfg(feature = "lab")]
            ideal: None,
            #[cfg(feature = "lab")]
            clear: lab::Record::default(),
        }
    }

    pub fn pk(&self) -> Vec<u8> {
        self.parties[0].group().pk.clone()
    }

    /// All drop their items.
    pub fn discard(&mut self) {
        self.parties.iter_mut().for_each(Party::discard);
        self.coordinator.discard();
    }

    /// The call for salts.
    pub fn salts(&mut self, m: &mut Meter) -> Result<Vec<Vec<u8>>, Fail> {
        let (ids, seeds, number) = (&self.preparers, self.seeds, self.batches);
        self.batches += 1;
        let asks = m.coordinator(|| self.coordinator.ask());
        let salt = |i, p: &mut Party, b: &[u8]| p.salt(&seeds.get("salt", i, number), b);
        of(ids, m.round(ids, &mut self.parties, To::Each(&asks), salt))
    }

    /// A batch. If it does not pass everywhere, all give it up.
    pub fn batch(&mut self, m: &mut Meter, attempts: usize) -> Result<(), Fail> {
        m.begin(Phase::Offline);
        let end = self.prepare(m, attempts);
        if end.is_err() {
            self.parties.iter_mut().for_each(Party::abandon);
            self.coordinator.fail();
        }
        end
    }

    fn prepare(&mut self, m: &mut Meter, attempts: usize) -> Result<(), Fail> {
        let salts = self.salts(m)?;
        #[cfg(feature = "lab")]
        if let Some(twist) = self.ideal.clone() {
            let (request, order) =
                self.coordinator.request_ideal(attempts, &salts).map_err(Fail::Coordinator)?;
            let seen = self.run_ideal(&request, &order, &twist)?;
            self.coordinator.pass_ideal(seen);
            return Ok(());
        }
        let ids = &self.preparers;
        let request =
            m.coordinator(|| self.coordinator.request(attempts, &salts)).map_err(Fail::Coordinator)?;
        let mut sent = of(ids, m.round(ids, &mut self.parties, To::All(&request), |_, p, b| p.join(b)))?;
        loop {
            let (replies, last) =
                m.coordinator(|| self.coordinator.batch(&sent)).map_err(Fail::Coordinator)?;
            assert!(ids.iter().all(|&i| self.parties[i].waits_for_verdict() == last));
            if last {
                of(ids, m.deliver(ids, &mut self.parties, To::Each(&replies), |_, p, b| p.verdict(b)))?;
                return Ok(());
            }
            sent = of(ids, m.round(ids, &mut self.parties, To::Each(&replies), |_, p, b| p.step(b)))?;
        }
    }

    /// Goes on from a turn until it signs or lacks an attempt or a gate. Only approvers see the message.
    pub fn go_on(
        &mut self,
        m: &mut Meter,
        mut turn: Turn,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, Fail> {
        let approval = Approval::new(self.parties[0].group(), ctx, message).expect("a short context");
        let (ids, approvers) = (members(self.coordinator.sets().0), self.coordinator.sets().1);
        loop {
            let messages = match turn {
                Turn::Send(messages) => messages,
                Turn::Signed(sig) => return Ok(sig),
                Turn::Empty(close) => {
                    if !close.is_empty() {
                        of(
                            &ids,
                            m.deliver(&ids, &mut self.parties, To::Each(&close), |_, p, b| p.sign(None, b)),
                        )?;
                    }
                    return Err(Fail::Empty);
                }
            };
            let step =
                |i: usize, p: &mut Party, b: &[u8]| p.sign((approvers >> i & 1 == 1).then_some(&approval), b);
            let answers = of(&ids, m.round(&ids, &mut self.parties, To::Each(&messages), step))?;
            turn = m.coordinator(|| self.coordinator.round(&answers)).map_err(Fail::Coordinator)?;
        }
    }

    /// Signs under the stock verifiers. If no attempt or no gate is ready and batch is above 0, it runs a
    /// batch aimed at this many ready attempts (Coordinator::request). After any error all give the run up.
    pub fn sign(&mut self, m: &mut Meter, ctx: &[u8], message: &[u8], batch: usize) -> Result<Vec<u8>, Fail> {
        let end = self.try_to_sign(m, ctx, message, batch);
        if end.is_err() {
            self.parties.iter_mut().for_each(Party::withdraw);
            self.coordinator.abandon();
        }
        end
    }

    fn try_to_sign(
        &mut self,
        m: &mut Meter,
        ctx: &[u8],
        message: &[u8],
        batch: usize,
    ) -> Result<Vec<u8>, Fail> {
        let before = self.coordinator.counts.started;
        m.begin(Phase::Online);
        let mut turn = m.coordinator(|| self.coordinator.begin(ctx, message)).map_err(Fail::Coordinator)?;
        let sig = loop {
            match self.go_on(m, turn, ctx, message) {
                Err(Fail::Empty) if batch > 0 => self.batch(m, batch)?,
                end => break end?,
            }
            if self.batches == self.last {
                m.attempts(self.coordinator.counts.started - before, 0);
                return Err(Fail::Empty);
            }
            m.begin(Phase::Online);
            turn = m.coordinator(|| self.coordinator.resume()).map_err(Fail::Coordinator)?;
        };
        m.attempts(self.coordinator.counts.started - before, 1);
        m.signed_stock(&self.pk(), ctx, message, &sig);
        Ok(sig)
    }
}
