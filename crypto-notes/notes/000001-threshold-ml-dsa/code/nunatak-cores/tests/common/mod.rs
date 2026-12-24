//! Runs of batches and of signing through a coordinator, on the meter.
pub mod deal;
#[cfg(feature = "lab")]
pub mod hand;
pub mod keys;
pub mod record;
#[cfg(feature = "sealed")]
pub mod sealed;

use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use nunatak_cores::coordinator::Turn;
use nunatak_cores::key::{Group, Share};
use nunatak_cores::profile::Profile;
use nunatak_cores::{Abort, Approval, Coordinator, Party};
use record::{Record, drawn};
use seed_engine::Set;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::program::members;

/// Why a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    /// A party refused, or a message to it or from it was dropped.
    Party(usize, Silence<Abort>),
    /// The coordinator refused.
    Coordinator(Abort),
    /// No attempt is ready.
    Empty,
}

/// All holders and one coordinator.
pub struct World {
    pub parties: Vec<Party>,
    pub coordinator: Coordinator,
    /// The present turn, and the coordinators of the other turns that were taken.
    turn: usize,
    resting: Vec<(usize, Coordinator)>,
    pub signers: Vec<usize>,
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
    pub ideal: Option<nunatak_cores::ideal::Twist>,
    #[cfg(feature = "lab")]
    pub clear: Vec<([u8; 64], Vec<nunatak_cores::ideal::Clear>)>,
    /// The attempt of each release that the coordinator took with no error, with its signature if any.
    #[cfg(feature = "lab")]
    pub released: Vec<([u8; 64], usize, Option<Vec<u8>>)>,
}

fn of<T>(ids: &[usize], replies: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Fail> {
    all(replies).map_err(|(i, why)| Fail::Party(ids[i], why))
}

/// The terms of a set-up for a profile, among the holders of dealt set-ups.
pub fn terms(p: &Profile, long: Long) -> Terms {
    Record::dealt(p.n).named(&Terms { n: p.n, f: p.f, holders: [0; 64], long, slots: p.slots })
}

/// Signers, preparers and approvers in turn number i. The last T' preparers all approve, and T of them in a row sign.
fn roles(p: &Profile, i: usize) -> (Set, Set, Set) {
    let (m, among) = (p.preparers(), p.t() + p.approvers);
    let (signers, all): (Set, Set) =
        ((0..p.t()).map(|k| 1 << (m - among + (i + k) % among)).sum(), (1 << m) - 1);
    (signers, all, (all >> (m - among) << (m - among)) & !signers)
}

impl World {
    /// A dealt key and a dealt set-up. The first holders prepare, and the last f + 1 of them sign.
    pub fn dealt(p: &Profile, long: Long, seeds: Seeds) -> World {
        let record = Record::dealt(p.n);
        let keys = record.deal(&terms(p, long), &seeds.get("set-up", 0, 0));
        #[cfg(feature = "sealed")]
        let keys = if p.sealed { sealed::attach(keys, seeds) } else { keys };
        let shares = deal::deal(p, (&keys, &record), &seeds.get("key", 0, 0), &seeds.get("split", 0, 0));
        World::of(shares.expect("a key"), keys, seeds)
    }

    /// A set-up and a key generation on the meter.
    pub fn generated(m: &mut Meter, p: &Profile, long: Long, seeds: Seeds) -> Result<World, Abort> {
        #[cfg(feature = "sealed")]
        if p.sealed {
            let (keys, record) = keys::set_up_as(m, &terms(p, long), seeds, true)?;
            let (shares, keys) = sealed::generate(m, p, (keys, &record), seeds)?;
            return Ok(World::of(shares, keys, seeds).led(m));
        }
        let (keys, record) = keys::set_up(m, &terms(p, long), seeds)?;
        Ok(World::of(keys::generate(m, p, (&keys, &record), seeds, 0)?, keys, seeds).led(m))
    }

    /// The meter counts the start of the coordinator, which reads the group from its bytes.
    pub fn led(mut self, m: &mut Meter) -> World {
        let bytes = self.parties[0].group().encode();
        self.coordinator = m.coordinator(|| self.leader(&Group::decode(&bytes).unwrap(), self.turn));
        self
    }

    /// A new coordinator for turn number i.
    fn leader(&self, group: &Group, i: usize) -> Coordinator {
        let (signers, all, approvers) = roles(&group.profile, i);
        Coordinator::new(group, &self.terms, &self.setup, signers, all, approvers).unwrap()
    }

    pub fn of(shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds) -> World {
        let (terms, setup) = (keys[0].terms, keys[0].name);
        let stored = shares[0].stored_bytes() + keys[0].stored_bytes();
        #[allow(unused_mut)]
        let mut parties: Vec<_> =
            shares.into_iter().zip(keys).map(|(s, k)| Party::new(s, k).expect("they fit")).collect();
        #[cfg(feature = "sealed")]
        for x in &mut parties {
            let p = x.group().profile;
            x.admit_sets(&(0..p.t() + p.approvers).map(|i| roles(&p, i).0).collect::<Vec<_>>());
        }
        let (group, turn) = (parties[0].group(), parties[0].group().profile.approvers);
        let (signers, preparers, approvers) = roles(&group.profile, turn);
        let coordinator = Coordinator::new(group, &terms, &setup, signers, preparers, approvers).unwrap();
        World {
            parties,
            coordinator,
            turn,
            resting: Vec::new(),
            signers: members(signers),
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
            clear: Vec::new(),
            #[cfg(feature = "lab")]
            released: Vec::new(),
        }
    }

    /// Goes to turn number i, whose signers have a pool and a coordinator of their own.
    pub fn take_turn(&mut self, i: usize) {
        let (group, ahead) = (self.parties[0].group(), self.coordinator.look_ahead);
        let signers = roles(&group.profile, i).0;
        if signers != roles(&group.profile, self.turn).0 {
            let next = match self.resting.iter().position(|r| r.0 == i) {
                Some(at) => self.resting.swap_remove(at).1,
                None => self.leader(group, i),
            };
            self.resting.push((self.turn, std::mem::replace(&mut self.coordinator, next)));
            (self.coordinator.look_ahead, self.signers, self.turn) = (ahead, members(signers), i);
        }
    }

    pub fn pk(&self) -> Vec<u8> {
        self.parties[0].group().pk().to_vec()
    }

    /// All drop their items.
    pub fn discard(&mut self) {
        self.parties.iter_mut().for_each(Party::discard);
        self.coordinator.discard();
        self.resting.iter_mut().for_each(|r| r.1.discard());
    }

    /// All drop their items, and the coordinator starts anew, with nothing to list.
    pub fn afresh(&mut self) {
        self.discard();
        let ahead = self.coordinator.look_ahead;
        self.coordinator = self.leader(self.parties[0].group(), self.turn);
        self.coordinator.look_ahead = ahead;
        self.resting.clear();
    }

    /// The call for salts.
    pub fn salts(&mut self, m: &mut Meter) -> Result<Vec<Vec<u8>>, Fail> {
        let (ids, fresh) = (&self.preparers, drawn(self.seeds, "salt", self.terms.n, self.batches));
        self.batches += 1;
        let asks = m.coordinator(|| self.coordinator.ask());
        let salt = |i: usize, p: &mut Party, b: &[u8]| p.salt(&fresh[i], b);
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
        if let Some(twist) = self.ideal {
            let (request, order) =
                self.coordinator.request_ideal(attempts, &salts).map_err(Fail::Coordinator)?;
            let seen = self.run_ideal(&request, &order, twist)?;
            self.coordinator.pass_ideal(seen);
            return Ok(());
        }
        let (ids, fresh) = (&self.preparers, drawn(self.seeds, "masks", self.terms.n, self.batches));
        let request =
            m.coordinator(|| self.coordinator.request(attempts, &salts)).map_err(Fail::Coordinator)?;
        let join = |i: usize, p: &mut Party, b: &[u8]| p.join(&fresh[i], b);
        let mut sent = of(ids, m.round(ids, &mut self.parties, To::All(&request), join))?;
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

    /// All preparers join a request, and a trusted party runs the batch.
    #[cfg(feature = "lab")]
    pub fn run_ideal(
        &mut self,
        request: &[u8],
        order: &nunatak_cores::items::Order,
        twist: nunatak_cores::ideal::Twist,
    ) -> Result<nunatak_cores::items::Seen, Fail> {
        let mut rids = Vec::new();
        for &i in &self.preparers {
            rids.push(self.parties[i].join_ideal(request).map_err(|e| Fail::Party(i, Silence::Aborted(e)))?);
        }
        assert!(rids.iter().all(|r| *r == rids[0]), "Join passes");
        let (who, seed) = (self.preparers.iter().map(|&i| &self.parties[i]), self.seeds.get("ideal", 0, 0));
        let (made, seen, clear) =
            nunatak_cores::ideal::batch(&who.collect::<Vec<_>>(), order, &rids[0], &ct::open(seed), twist);
        self.preparers.iter().zip(made).for_each(|(&i, made)| self.parties[i].pass_ideal(made).unwrap());
        self.clear.push((seen.digest, clear));
        Ok(seen)
    }

    /// Goes on from a turn of the coordinator until it signs or has no attempt left.
    pub fn go_on(
        &mut self,
        m: &mut Meter,
        mut turn: Turn,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, Fail> {
        let approval = Approval::new(self.parties[0].group(), ctx, message).expect("a short context");
        loop {
            let entries = match turn {
                Turn::Send(entries) => entries,
                Turn::Ask(asked) => {
                    let ids = members(self.coordinator.approvers());
                    let macs =
                        m.round(&ids, &mut self.parties, To::All(&asked), |_, p, b| p.approve(&approval, b));
                    let macs = of(&ids, macs)?;
                    turn = m.coordinator(|| self.coordinator.approved(&macs)).map_err(Fail::Coordinator)?;
                    continue;
                }
                Turn::Signed(sig) => return Ok(sig),
                Turn::Empty => return Err(Fail::Empty),
            };
            let replies =
                m.round(&self.signers, &mut self.parties, To::Each(&entries), |_, p, b| p.sign(&approval, b));
            let answers = of(&self.signers, replies)?;
            #[cfg(feature = "lab")]
            let (count, now) =
                (self.coordinator.counts.released, self.coordinator.current().map(|x| (x.0, x.1)));
            turn = m.coordinator(|| self.coordinator.round(&answers)).map_err(Fail::Coordinator)?;
            #[cfg(feature = "lab")]
            if let (true, Some((batch, k))) = (self.coordinator.counts.released > count, now) {
                self.released.push((
                    batch,
                    k,
                    if let Turn::Signed(sig) = &turn { Some(sig.clone()) } else { None },
                ));
            }
        }
    }

    /// Signs a message under the stock verifiers. It runs a batch of this size, if above 0, when no attempt is ready.
    pub fn sign(&mut self, m: &mut Meter, ctx: &[u8], message: &[u8], batch: usize) -> Result<Vec<u8>, Fail> {
        let before = self.coordinator.counts;
        m.begin(Phase::Online);
        let mut turn = m.coordinator(|| self.coordinator.begin(ctx, message)).map_err(Fail::Coordinator)?;
        let sig = loop {
            match self.go_on(m, turn, ctx, message) {
                Err(Fail::Empty) if batch > 0 => self.batch(m, batch)?,
                end => break end?,
            }
            if self.batches == self.last {
                m.attempts(self.coordinator.counts.tried - before.tried, 0);
                return Err(Fail::Empty);
            }
            m.begin(Phase::Online);
            turn = m.coordinator(|| self.coordinator.resume()).map_err(Fail::Coordinator)?;
        };
        m.attempts(self.coordinator.counts.tried - before.tried, 1);
        m.signed_stock(&self.pk(), ctx, message, &sig);
        Ok(sig)
    }
}
