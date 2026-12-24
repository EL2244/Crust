//! Runs of batches and of signing through a coordinator, on meters.
#![allow(dead_code)]
#[cfg(feature = "lab")]
pub mod clear;
#[cfg(all(feature = "sealed", feature = "lab"))]
pub mod copies;
#[cfg(feature = "lab")]
pub mod hand;
pub mod keys;

use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use seed_engine::Set;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::program::members;
use serac::coordinator::{Turn, Want};
use serac::key::{Group, Share};
use serac::party::{CLOSE, ENTRY};
use serac::profile::{Kind, Profile};
use serac::{Abort, Approval, Coordinator, Party};

/// Why a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    /// A party refused, or a message to it or from it was dropped.
    Party(usize, Silence<Abort>),
    /// The coordinator refused.
    Coordinator(Abort),
    /// A batch must run first.
    Empty(Want),
}

/// The sizes of the batches of attempts, of nonces and of kits.
pub type Sizes = [usize; 3];

/// All holders and one coordinator.
pub struct World {
    pub parties: Vec<Party>,
    pub coordinator: Coordinator,
    pub signers: Vec<usize>,
    pub all: Vec<usize>,
    pub seeds: Seeds,
    /// The batches of each kind so far.
    pub batches: [u64; 3],
    pub terms: Terms,
    pub setup: [u8; 64],
    /// Bytes that a holder stores.
    pub stored: usize,
    /// Meters for batches of nonces and of kits, if these are counted apart.
    pub apart: Option<[Meter; 2]>,
    /// Signing stops when this many batches of attempts have run.
    pub last: u64,
    /// The name of the attempt in flight, and the count of attempts tried when it was taken up.
    taken: (Vec<u8>, u64),
    /// The batches of each kind before the last pool.
    before_pool: [u64; 3],
}

fn of<T>(ids: &[usize], replies: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Fail> {
    all(replies).map_err(|(i, why)| Fail::Party(ids[i], why))
}

/// A row in each form that is built.
pub fn forms(t: usize, n: usize, f: usize, stages: usize) -> Vec<Profile> {
    let p = Profile::row(t, n, f, stages).unwrap();
    #[cfg(feature = "sealed")]
    return vec![p, p.sealed()];
    #[cfg(not(feature = "sealed"))]
    vec![p]
}

impl World {
    /// A dealt key and a dealt set-up, or generated ones in the sealed form, which takes no dealer.
    pub fn dealt(p: &Profile, long: Long, seeds: Seeds) -> World {
        #[cfg(feature = "sealed")]
        if p.sealed {
            return World::generated(&mut Meter::new(p.cores.n), p, long, seeds).expect("a key");
        }
        let keys = keys::set_up(p, long, seeds);
        World::of(keys::dealt(p, &keys, seeds), keys, seeds)
    }

    /// A key and a set-up with no dealer. The holders start anew before they sign.
    pub fn generated(m: &mut Meter, p: &Profile, long: Long, seeds: Seeds) -> Result<World, Abort> {
        m.begin(Phase::Keygen);
        let (keys, record) = keys::set_up_on_kem(m, p, long, seeds)?;
        let shares = keys::generate(m, p, (&keys, &record), seeds)?;
        Ok(World::counted(m, shares, keys.iter().map(keys::again).collect(), seeds))
    }

    /// From shares that have admitted these keys. The last t holders sign.
    pub fn of(shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds) -> World {
        World::counted(&mut Meter::new(keys.len()), shares, keys, seeds)
    }

    /// The same, where m counts the coordinator's work on the group, whose values it has relayed.
    pub fn counted(m: &mut Meter, shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds) -> World {
        let (n, t, terms) = (keys.len(), shares[0].group().profile.t, keys[0].terms);
        let (setup, stored) = (keys[0].name, shares[0].stored_bytes() + keys[0].stored_bytes());
        #[allow(unused_mut)]
        let mut parties: Vec<_> =
            shares.into_iter().zip(keys).map(|(s, k)| Party::new(s, k).expect("they fit")).collect();
        let signers: Set = ((1 << t) - 1) << (n - t);
        #[cfg(feature = "sealed")]
        parties.iter_mut().for_each(|p| p.admit_signers(&[signers]));
        let group = parties[0].group().encode();
        let coordinator =
            m.coordinator(|| Coordinator::new(&Group::decode(&group).unwrap(), &terms, signers).unwrap());
        let (signers, all, batches) = (members(signers), (0..n).collect(), [0; 3]);
        World {
            parties,
            coordinator,
            signers,
            all,
            seeds,
            batches,
            terms,
            setup,
            stored,
            apart: None,
            last: u64::MAX,
            taken: (Vec::new(), 0),
            before_pool: [0; 3],
        }
    }

    pub fn pk(&self) -> Vec<u8> {
        self.parties[0].group().pk().to_vec()
    }

    /// All drop their items.
    pub fn discard(&mut self) {
        self.parties.iter_mut().for_each(Party::discard);
        self.coordinator.discard();
    }

    /// A batch. If it does not pass everywhere, all give it up.
    pub fn batch(&mut self, m: &mut Meter, want: Want, count: usize) -> Result<(), Fail> {
        let mut apart = self.apart.take();
        let m = match (&mut apart, want) {
            (Some(meters), Want::Nonces | Want::Kits) => &mut meters[want as usize - 1],
            _ => m,
        };
        m.begin(Phase::Offline);
        if want == Want::Kits {
            self.before_pool = self.batches;
        }
        let end = self.prepare(m, want, count);
        self.apart = apart;
        if end.is_err() {
            self.parties.iter_mut().for_each(Party::abandon);
            self.coordinator.fail();
        }
        end
    }

    /// In the first kind the kits for each nonce, over the pools since start but the last. No further nonce names such
    /// a pool, so each of its kits serves one of these nonces or is lost. None if there is no such pool.
    pub fn kits_for_a_nonce(&self, start: [u64; 3], sizes: Sizes) -> Option<f64> {
        let made = |i: usize| (self.before_pool[i].saturating_sub(start[i]) * sizes[i] as u64) as f64;
        let first = self.parties[0].group().profile.kind == Kind::First;
        (first && made(1) > 0.0).then(|| made(2) / made(1))
    }

    /// The call for salts.
    pub fn salts(&mut self, m: &mut Meter, want: Want) -> Result<Vec<Vec<u8>>, Fail> {
        let (ids, seeds, number) = (&self.all, self.seeds, self.batches.iter().sum());
        self.batches[want as usize] += 1;
        let asks = m.coordinator(|| self.coordinator.ask());
        let salt = |i, p: &mut Party, b: &[u8]| p.salt(&seeds.get("salt", i, number), b);
        of(ids, m.round(ids, &mut self.parties, To::Each(&asks), salt))
    }

    fn prepare(&mut self, m: &mut Meter, want: Want, count: usize) -> Result<(), Fail> {
        let salts = self.salts(m, want)?;
        let (ids, seeds, number) = (&self.all, self.seeds, self.batches.iter().sum());
        let request =
            m.coordinator(|| self.coordinator.request(want, count, &salts)).map_err(Fail::Coordinator)?;
        let join = |i, p: &mut Party, b: &[u8]| p.join(&seeds.get("noise", i, number), b);
        let mut sent = of(ids, m.round(ids, &mut self.parties, To::All(&request), join))?;
        loop {
            let (replies, last) =
                m.coordinator(|| self.coordinator.batch(&sent)).map_err(Fail::Coordinator)?;
            assert!(ids.iter().all(|&i| self.parties[i].waits_for_verdict() == last));
            if last {
                let (to, end) = (To::Each(&replies), |_, p: &mut Party, b: &[u8]| p.verdict(b));
                let deposits = want != Want::Attempts && self.parties[0].group().profile.kind == Kind::First;
                let answers = if deposits {
                    of(ids, m.round(ids, &mut self.parties, to, end))?
                } else {
                    of(ids, m.deliver(ids, &mut self.parties, to, end))?
                };
                return m.coordinator(|| self.coordinator.passed(&answers)).map_err(Fail::Coordinator);
            }
            sent = of(ids, m.round(ids, &mut self.parties, To::Each(&replies), |_, p, b| p.step(b)))?;
        }
    }

    /// The batches that give what is wanted.
    pub fn fill(&mut self, m: &mut Meter, want: Want, sizes: Sizes) -> Result<(), Fail> {
        loop {
            let next = if want == Want::Attempts { self.coordinator.lacks(sizes[0], sizes[1]) } else { want };
            self.batch(m, next, sizes[next as usize])?;
            if next == want {
                return Ok(());
            }
        }
    }

    /// Goes on from a turn of the coordinator until it signs or wants a batch.
    pub fn go_on(
        &mut self,
        m: &mut Meter,
        mut turn: Turn,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, Fail> {
        let signers = self.signers.iter().fold(0, |s, j| s | 1 << j);
        let approval =
            Approval::new(self.parties[0].group(), signers, ctx, message).expect("a short context");
        loop {
            let entries = match turn {
                Turn::Send(entries) => entries,
                Turn::Signed(sig) => return Ok(sig),
                Turn::Empty(want) => return Err(Fail::Empty(want)),
            };
            // The first entry after those that close names the attempt in flight.
            if let Some(head) = entries[0].chunks(ENTRY).find(|e| e[0] != CLOSE)
                && head[1..] != self.taken.0[..]
            {
                self.taken = (head[1..].to_vec(), self.coordinator.counts.tried);
            }
            let replies =
                m.round(&self.signers, &mut self.parties, To::Each(&entries), |_, p, b| p.sign(&approval, b));
            let answers = of(&self.signers, replies)?;
            turn = m.coordinator(|| self.coordinator.round(&answers)).map_err(Fail::Coordinator)?;
        }
    }

    /// Signs a message under the stock verifiers, and runs batches when they are wanted.
    pub fn sign(&mut self, m: &mut Meter, ctx: &[u8], message: &[u8], sizes: Sizes) -> Result<Vec<u8>, Fail> {
        let before = self.coordinator.counts;
        m.begin(Phase::Online);
        let mut turn = m.coordinator(|| self.coordinator.begin(ctx, message)).map_err(Fail::Coordinator)?;
        let sig = loop {
            match self.go_on(m, turn, ctx, message) {
                Err(Fail::Empty(want)) => self.fill(m, want, sizes)?,
                end => break end?,
            }
            if self.batches[0] == self.last {
                m.attempts(self.coordinator.counts.tried - before.tried, 0);
                return Err(Fail::Empty(Want::Attempts));
            }
            m.begin(Phase::Online);
            turn = m.coordinator(|| self.coordinator.resume()).map_err(Fail::Coordinator)?;
        };
        // Attempts ahead of the one that signs do not count, whether their top passed or not.
        m.attempts(self.taken.1 - before.tried, 1);
        m.signed_stock(&self.pk(), ctx, message, &sig);
        Ok(sig)
    }
}
