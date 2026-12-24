//! Runs of batches and of signing through a coordinator, on meters.
#![allow(dead_code, clippy::type_complexity)]
#[cfg(feature = "lab")]
pub mod hand;
mod keys;

use frazil_large::coordinator::Turn;
use frazil_large::items::{LOAD, Order};
use frazil_large::key::Share;
use frazil_large::profile::{BOTH, PLACES, Profile};
use frazil_large::{Approval, Coordinator, Party};
use harness::meter::{Meter, Phase, To};
use harness::seed::Seeds;
#[allow(unused_imports)]
pub use keys::*;
use large_engine::keys::Keys;

/// All holders and one coordinator.
pub struct World {
    pub p: Profile,
    pub parties: Vec<Party>,
    pub coordinator: Coordinator,
    /// The preparers, and the profile of their batches.
    pub all: Vec<usize>,
    pub here: Profile,
    pub seeds: Seeds,
    /// Bytes that a holder stores.
    pub stored: usize,
    /// The batches so far, the sizes of the next ones of attempts and kits, and whether circuits are short.
    pub batches: u64,
    pub sizes: [usize; 2],
    pub short: bool,
    /// The batches of attempts so far. Signing stops when it wants one after last.
    pub made: u64,
    pub last: u64,
    /// Whether signing stops when it wants kits, and the most packed bytes that a holder had in memory after a batch.
    pub no_kits: bool,
    pub pooled: usize,
    /// The key in the clear, if batches are ideal.
    pub secret: Option<Vec<i64>>,
    #[cfg(feature = "lab")]
    pub clear: Vec<frazil_large::ideal::Clear>,
}

/// The sizes of the proof's table.
pub fn sizes(p: &Profile) -> [usize; 2] {
    [p.values() * 30usize.div_ceil(p.values()), p.values() * 256usize.div_ceil(p.values())]
}

impl World {
    /// A run of pair keys and key generation.
    pub fn made(m: &mut Meter, p: &Profile, seeds: Seeds) -> World {
        let (shares, keys) = made(m, p, seeds);
        World::of(shares, keys, seeds, (0, 0))
    }

    /// A run of pair keys and a dealt key.
    pub fn dealt(m: &mut Meter, p: &Profile, seeds: Seeds) -> World {
        let (keys, holders) = recorded(m, p, seeds);
        World::of(dealt(p, &holders, &keys, seeds), keys, seeds, (0, 0))
    }

    /// A dealt key, with rules left out at all parties, and ideal batches unless secret is taken away.
    #[cfg(feature = "lab")]
    pub fn ideal(p: &Profile, seeds: Seeds, rules: (u64, u64)) -> World {
        let keys = large_engine::keys::deal(&p.terms, &seeds.get("pairs", 0, 0));
        let (shares, secret) = frazil_large::ideal::keys(p, &keys, &seeds.get("key", 0, 0));
        World { secret: Some(secret), ..World::of(shares, keys, seeds, rules) }
    }

    /// From shares on these keys.
    pub fn of(shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds, rules: (u64, u64)) -> World {
        let p = *shares[0].group().profile();
        let stored = shares[0].stored_bytes() + keys[0].encode().len();
        #[cfg(feature = "lab")]
        let party = |(s, k)| if rules == (0, 0) { Party::new(s, k) } else { Party::without(s, k, rules) };
        #[cfg(not(feature = "lab"))]
        let party = |(s, k)| Party::new(s, k).map(|x| (x, rules).0);
        let parties: Vec<_> = shares.into_iter().zip(keys).map(|x| party(x).expect("they fit")).collect();
        #[allow(unused_mut)]
        let mut coordinator = Coordinator::new(parties[0].group()).unwrap();
        #[cfg(feature = "lab")]
        coordinator.leave_out(rules.0);
        World {
            p,
            parties,
            coordinator,
            all: (0..p.terms.n).collect(),
            here: p,
            seeds,
            stored,
            batches: 0,
            sizes: sizes(&p),
            short: false,
            made: 0,
            last: u64::MAX,
            no_kits: false,
            pooled: 0,
            secret: None,
            #[cfg(feature = "lab")]
            clear: Vec::new(),
        }
    }

    pub fn small(mut self, attempts: usize, kits: usize) -> World {
        self.sizes = [attempts, kits];
        self
    }

    pub fn pk(&self) -> Vec<u8> {
        self.parties[0].group().pk().to_vec()
    }

    /// The signers from number first on, in a circle.
    pub fn signers(&self, first: usize) -> Vec<usize> {
        let mut out: Vec<_> = (0..self.p.t).map(|i| (first + i) % self.p.terms.n).collect();
        out.sort();
        out
    }

    /// All spend their items.
    pub fn discard(&mut self) {
        self.parties.iter_mut().for_each(Party::discard);
        self.coordinator.discard();
    }

    /// The next batches run among these holders, on the most slots that they fill.
    pub fn seat(&mut self, members: &[usize]) {
        let slots = slots(&self.p, members.len());
        self.coordinator.seat(members, slots).unwrap();
        (self.all, self.here) = (members.to_vec(), self.p.among(members, slots).unwrap());
    }

    /// The batch that loads the key.
    pub fn load(&mut self, m: &mut Meter) -> Result<(), Fail> {
        m.begin(Phase::Offline);
        self.batches += 1;
        self.prepare(m, &LOAD)
    }

    /// Packed bytes of what a preparer holds beside its store: attempts with their coins, kits, and one load if holders
    /// may be absent. All lie on the present slots, and the names of batches are left out.
    pub fn pool_bytes(&self) -> usize {
        let ([attempts, kits, _], absent) = (self.parties[self.all[0]].held(), self.p.absent as usize);
        let attempt = (17 * 512 + 23 * self.here.bundles() + 14 * PLACES[1]) / 8 + 32 * (self.p.t + 1) + 64;
        attempts * (attempt + 64 * absent) + kits * 256 + absent * (17 * BOTH + 23 * PLACES[0] / 8 + 64)
    }

    /// A batch with Commit. If it does not pass everywhere, all give it up.
    pub fn batch(&mut self, m: &mut Meter, kits: bool) -> Result<(), Fail> {
        if !kits && self.coordinator.load().is_none() {
            self.load(m)?;
        }
        let order = Order { kits, count: self.sizes[kits as usize], short: self.short && !kits };
        m.begin(Phase::Offline);
        (self.batches, self.made) = (self.batches + 1, self.made + !kits as u64);
        let end = self.prepare(m, &order);
        if end.is_err() {
            self.parties.iter_mut().for_each(Party::abandon);
            self.coordinator.fail();
        }
        self.pooled = self.pooled.max(self.pool_bytes());
        end
    }

    fn prepare(&mut self, m: &mut Meter, order: &Order) -> Result<(), Fail> {
        let (ids, seeds, number) = (&self.all, self.seeds, self.batches);
        let asks = m.coordinator(|| self.coordinator.ask());
        let salt = |i, p: &mut Party, b: &[u8]| p.salt(&seeds.get("salt", i, number), b);
        let salts = of(ids, m.round(ids, &mut self.parties, To::Each(&asks), salt))?;
        #[cfg(feature = "lab")]
        if let Some(secret) = &self.secret {
            let digest = seeds.get("digest", 0, number);
            let (mut made, clear) = frazil_large::ideal::batch(&self.here, secret, *order, &digest);
            let load = self.coordinator.load().filter(|_| order.attempts()).unwrap_or([0; 64]);
            made.iter_mut().for_each(|x| x.seat.load = load);
            let here = self.parties.iter_mut().enumerate().filter(|x| ids.contains(&x.0)).map(|x| x.1);
            let both: Vec<_> = here.zip(made).collect();
            let hold = |i, (p, x): (&mut Party, _), _: &[u8]| {
                Ok::<_, frazil_large::Abort>(((), p.hold(x, &seeds.get("noise", i, number))))
            };
            let sent: Vec<_> = of(ids, m.round_by_value(ids, both, To::All(&[]), hold))?;
            let sent: Vec<_> = sent.into_iter().map(|x| x.1).collect();
            let shown = self.coordinator.hold(&digest, order, &sent).map_err(Fail::Coordinator)?;
            if order.loads() {
                return Ok(());
            }
            self.clear.push(clear);
            return of(ids, m.deliver(ids, &mut self.parties, To::All(&shown), |_, p, b| p.take(b)))
                .map(drop);
        }
        let request = m.coordinator(|| self.coordinator.request(order, &salts)).map_err(Fail::Coordinator)?;
        let join = |i, p: &mut Party, b: &[u8]| p.join(&seeds.get("join", i, number), b);
        let mut sent = of(ids, m.round(ids, &mut self.parties, To::All(&request), join))?;
        for round in 0.. {
            let (replies, last) =
                m.coordinator(|| self.coordinator.batch(&sent)).map_err(Fail::Coordinator)?;
            let next = |i, p: &mut Party, b: &[u8]| p.step(&seeds.get("step", i, number << 16 | round), b);
            if last && !order.attempts() {
                sent = of(ids, m.deliver(ids, &mut self.parties, To::Each(&replies), next))?;
                let end = m.coordinator(|| self.coordinator.committed(&sent));
                return end.map(drop).map_err(Fail::Coordinator);
            }
            sent = of(ids, m.round(ids, &mut self.parties, To::Each(&replies), next))?;
            if last {
                break;
            }
        }
        let shown = m.coordinator(|| self.coordinator.committed(&sent)).map_err(Fail::Coordinator)?;
        of(ids, m.deliver(ids, &mut self.parties, To::All(&shown), |_, p, b| p.take(b))).map(drop)
    }

    /// Signs a message under the stock verifiers, and runs batches when they are wanted.
    pub fn sign(
        &mut self,
        m: &mut Meter,
        ids: &[usize],
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, Fail> {
        let (before, group) = (self.coordinator.counts, self.parties[0].group().clone());
        m.begin(Phase::Online);
        let mut turn = m.coordinator(|| self.coordinator.begin(ids, ctx, message));
        let sig = loop {
            let (entries, list) = match turn.map_err(Fail::Coordinator)? {
                Turn::List(x) => (x, true),
                Turn::Step(x) => (x, false),
                Turn::Signed(sig) => break sig,
                Turn::Empty(kits) if [self.made == self.last, self.no_kits][kits as usize] => {
                    m.attempts(self.coordinator.counts.tested - before.tested, 0);
                    return Err(Fail::Stop);
                }
                Turn::Empty(kits) => {
                    self.batch(m, kits)?;
                    m.begin(Phase::Online);
                    turn = m.coordinator(|| self.coordinator.resume());
                    continue;
                }
            };
            let answer = |_, p: &mut Party, b: &[u8]| {
                p.sign(Approval::new(&group, ids, ctx, message).filter(|_| list), b)
            };
            let answers = of(ids, m.round(ids, &mut self.parties, To::Each(&entries), answer));
            if answers.is_err() {
                self.coordinator.abandon();
            }
            let answers = answers?;
            turn = m.coordinator(|| self.coordinator.round(&answers));
        };
        m.attempts(self.coordinator.counts.tested - before.tested, 1);
        m.signed_stock(&self.pk(), ctx, message, &sig);
        Ok(sig)
    }
}
