//! Runs of batches and of signing through a coordinator, on meters.
#![allow(dead_code)]
pub mod keys;
#[cfg(feature = "lab")]
pub mod play;
pub mod pool;

use frazil::coordinator::{Schedule, Turn};
use frazil::families;
use frazil::fixed::Moved;
use frazil::items::Order;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use frazil::{Abort, Announcement, Approval, Coordinator, Party};
use harness::meter::{Meter, Phase, Silence, Tally, To, all};
use harness::seed::Seeds;
use seed_engine::Set;
use seed_engine::family::Family;
use seed_engine::keys::{Keys, Long, Terms, deal_on};
use seed_engine::program::members;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Why a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    /// A party refused, or a message to it or from it was dropped.
    Party(usize, Silence<Abort>),
    /// The coordinator refused.
    Coordinator(Abort),
    /// The last batch that the caller allows has run.
    Stop,
}

/// All holders and one coordinator.
pub struct World {
    pub p: Profile,
    pub parties: Vec<Party>,
    pub coordinator: Coordinator,
    pub all: Vec<usize>,
    pub seeds: Seeds,
    pub terms: Terms,
    /// The most bytes that a holder stores.
    pub stored: usize,
    /// The batches so far, the attempts of the next one, and whether it runs on short circuits.
    pub batches: u64,
    pub size: usize,
    pub short: bool,
    /// Signing stops when it wants a batch after this many.
    pub last: u64,
    /// The most bytes of items that a holder had in memory after a batch, counted as if packed.
    pub pool: usize,
    /// With late approval, the rounds and the bytes of a signer before the approvals so far, and the Steps that waited.
    pub announced: (u64, u64),
    pub waited: AtomicU64,
    /// Whether the rounds on an announcement count as online, and the online tally after the approvals. Tests leave the
    /// first off, since the vectors hash these rounds as offline.
    pub counted: bool,
    pub approved: Tally,
    /// The signers that batches name, or none, and whether all holders keep items all the same.
    pub named: Set,
    pub all_keep: bool,
    /// The rules of the crate that are left out.
    pub rules: u64,
    /// The key in the clear, and copies of the shares if batches are dealt.
    pub secret: Vec<i32>,
    pub ideal: Option<Vec<Share>>,
    #[cfg(feature = "lab")]
    pub clear: Vec<frazil::ideal::Clear>,
}

pub fn of<T>(ids: &[usize], replies: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Fail> {
    all(replies).map_err(|(i, why)| Fail::Party(ids[i], why))
}

/// The schedule of the proof's table: three positions a step, or four on row 2, with masks ahead.
pub fn schedule(p: &Profile) -> Schedule {
    let width = 3 + (p.form == Form::Two && p.n > 17) as usize;
    Schedule { width, ahead: width, length: 3 * width, least: 3 * width }
}

/// A dealt set-up that stands in for a run, or a sealed run.
pub fn set_up(p: &Profile, long: Long, seeds: Seeds) -> Vec<Keys> {
    among([7; 64], p, long, seeds)
}

/// The same on fixed seeds under the digest of ML-KEM keys, which key generation tests.
pub fn listed(p: &Profile, long: Long, seeds: Seeds) -> keys::Listed {
    let kems = keys::kems(p.n, seeds);
    (among(seed_engine::setup::holders(&kems).unwrap(), p, long, seeds), kems)
}

fn among(holders: [u8; 64], p: &Profile, long: Long, seeds: Seeds) -> Vec<Keys> {
    let terms = Terms { n: p.n, f: p.f, holders, long, slots: p.slots };
    #[cfg(feature = "sealed")]
    if p.sealed() {
        return keys::set_up_sealed(&mut Meter::new(p.n), &terms, seeds).expect("a set-up").0;
    }
    let (family, seed) = (families::covering(p), seeds.get("set-up", 0, 0));
    let dealt = match &family {
        Some(family) => deal_on(&terms, family, &[5; 64], &seed),
        None => seed_engine::keys::deal(&terms, &[5; 64], &seed),
    };
    keys::as_run(dealt.expect("a set-up"), family.as_ref())
}

/// The fixed signers of tests: among nine every second holder, and else the last ones.
pub fn fixed_signers(p: &Profile) -> Set {
    if p.n == 9 { 0b101010101 } else { p.arc(p.n - p.t, p.t) }
}

/// Makes each party from its part, on the meter if there is one.
fn each<A: Send>(m: Option<&mut Meter>, parts: Vec<A>, make: impl Fn(A) -> Party + Sync) -> Vec<Party> {
    let Some(m) = m else { return parts.into_iter().map(make).collect() };
    let (ids, mut parts): (Vec<_>, Vec<_>) = parts.into_iter().map(Some).enumerate().unzip();
    m.local(&ids, &mut parts, |_, part| make(part.take().unwrap()))
}

impl World {
    /// A dealt key.
    #[cfg(feature = "lab")]
    pub fn dealt(p: &Profile, long: Long, seeds: Seeds) -> World {
        let keys = set_up(p, long, seeds);
        let (shares, secret) = frazil::lab::deal(p, &keys, &seeds.get("key", 0, 0));
        World { secret, ..World::of(shares, keys, seeds, (0, 0)) }
    }

    /// A key from key generation, on the stand-in for a set-up.
    pub fn made(m: &mut Meter, p: &Profile, long: Long, seeds: Seeds) -> World {
        let on = listed(p, long, seeds);
        m.begin(Phase::Keygen);
        World::of(keys::generate(m, p, &on, seeds).expect("a key"), on.0, seeds, (0, 0))
    }

    /// A key from key generation, on a set-up with ML-KEM keys.
    pub fn with_no_dealer(m: &mut Meter, p: &Profile, long: Long, seeds: Seeds) -> World {
        let terms = Terms { n: p.n, f: p.f, holders: [7; 64], long, slots: p.slots };
        #[cfg(feature = "sealed")]
        if p.sealed() {
            let (mut keys, kems) = keys::set_up_sealed(m, &terms, seeds).expect("a set-up");
            let shares = keys::generate_sealed(m, p, (&mut keys, &kems), seeds).expect("a key");
            return World::on(Some(m), shares, keys, seeds, (0, 0));
        }
        let on = keys::set_up_on(m, &terms, || families::covering(p), seeds).expect("a set-up");
        let (shares, keys) = (keys::generate(m, p, &on, seeds).expect("a key"), on.0);
        if !p.fixed() {
            return World::on(Some(m), shares, keys, seeds, (0, 0));
        }
        let family = || families::for_signers(p, fixed_signers(p)).unwrap();
        let second = keys::set_up_built(m, &keys, family, seeds).expect("a set-up");
        World::moved(m, shares, (keys, second), &family(), seeds)
    }

    /// After a move of the key, from the stored forms of the second keys and the move.
    pub fn moved(
        m: &mut Meter,
        shares: Vec<Share>,
        keys: (Vec<Keys>, Vec<Keys>),
        v: &Family,
        seeds: Seeds,
    ) -> World {
        let (moved, names) =
            keys::move_key(m, &shares, (&keys.0, &keys.1), v, (seeds, 0), &mut |_, _| {}).unwrap();
        let (group, terms) = (shares[0].group().clone(), keys.0[0].terms);
        let moved: Vec<_> = moved.into_iter().map(Result::unwrap).collect();
        let second = |j: usize| keys.1[j].stored_bytes() + moved[j].encode().len();
        let stored = (0..terms.n).map(|j| keys.0[j].stored_bytes() + second(j)).max().unwrap();
        let stored = stored + shares[0].stored_bytes();
        let all = shares.into_iter().zip(keys.0).zip(keys.1.into_iter().zip(moved));
        let read = |((s, k), (l, x)): ((Share, Keys), (Keys, Moved))| {
            let (l, x) = (Keys::decode_on(v, &l.encode()).unwrap(), Moved::decode(&s, &x.encode()).unwrap());
            (s, k, l, x)
        };
        let party = |(s, k, l, x)| Party::for_signers(s, k, l, x).expect("they fit");
        let parties = each(Some(m), all.map(read).collect(), party);
        let lead = || Coordinator::for_signers(&group, &terms, schedule(&group.profile), &names).unwrap();
        World::around(parties, m.coordinator(lead), seeds, terms, stored)
    }

    /// A dealt key and dealt batches, with rules left out at all parties.
    #[cfg(feature = "lab")]
    pub fn ideal(p: &Profile, seeds: Seeds, rules: u64) -> World {
        let keys = set_up(p, Long::Aes, seeds);
        let deal = || frazil::lab::deal(p, &keys, &seeds.get("key", 0, 0));
        let ((shares, secret), ideal) = (deal(), Some(deal().0));
        World { secret, ideal, ..World::of(shares, keys, seeds, (rules, 0)) }
    }

    /// From shares on these keys.
    pub fn of(shares: Vec<Share>, keys: Vec<Keys>, seeds: Seeds, rules: (u64, u64)) -> World {
        World::on(None, shares, keys, seeds, rules)
    }

    /// The same, with the making of each role on a meter.
    fn on(
        mut m: Option<&mut Meter>,
        shares: Vec<Share>,
        keys: Vec<Keys>,
        seeds: Seeds,
        rules: (u64, u64),
    ) -> World {
        let (p, terms) = (shares[0].group().profile, keys[0].terms);
        if p.fixed() {
            let (family, mut m) = (families::for_signers(&p, fixed_signers(&p)).unwrap(), Meter::new(p.n));
            let second = keys::set_up_beside(&mut m, &keys, &family, seeds).expect("a set-up");
            return World::moved(&mut m, shares, (keys, second), &family, seeds);
        }
        let stored = shares[0].stored_bytes() + keys.iter().map(Keys::stored_bytes).max().unwrap();
        #[cfg(feature = "lab")]
        let party = |(s, k)| if rules == (0, 0) { Party::new(s, k) } else { Party::without(s, k, rules) };
        #[cfg(not(feature = "lab"))]
        let party = |(s, k)| Party::new(s, k).map(|x| (x, rules).0);
        let all = shares.into_iter().zip(keys).collect();
        let parties = each(m.as_deref_mut(), all, |x| party(x).expect("they fit"));
        let lead = || Coordinator::new(parties[0].group(), &terms, schedule(&p)).unwrap();
        #[allow(unused_mut)]
        let mut coordinator = if let Some(m) = m { m.coordinator(lead) } else { lead() };
        #[cfg(feature = "lab")]
        coordinator.leave_out(rules.0);
        let mut out = World::around(parties, coordinator, seeds, terms, stored);
        out.rules = rules.0;
        // The coordinator for named signers takes the place of the first one, whose making stands for its own.
        #[cfg(feature = "sealed")]
        if p.guards == frazil::sealed::Guards::Signers(0) {
            out.serve(p.arc(1, p.t), rules.0);
        }
        out
    }

    /// Takes a new coordinator for these named signers, and gives the old one.
    #[cfg(feature = "sealed")]
    pub fn serve(&mut self, signers: Set, rules: u64) -> Coordinator {
        let (group, pace) = (self.parties[0].group(), self.coordinator.schedule());
        #[allow(unused_mut)]
        let mut new = Coordinator::for_named(group, &self.terms, pace, signers).unwrap();
        #[cfg(feature = "lab")]
        new.leave_out(rules);
        assert!(cfg!(feature = "lab") || rules == 0);
        self.named = signers;
        self.parties.iter_mut().for_each(|p| p.admit(&[signers]));
        core::mem::replace(&mut self.coordinator, new)
    }

    /// The holders that take commitments.
    fn keepers(&self) -> Vec<usize> {
        let some = if self.p.fixed() { self.p.signers } else { self.named };
        members(if some != 0 && !self.all_keep { some } else { self.p.all() })
    }

    pub fn around(
        parties: Vec<Party>,
        coordinator: Coordinator,
        seeds: Seeds,
        terms: Terms,
        stored: usize,
    ) -> World {
        let p = parties[0].group().profile;
        World {
            p,
            parties,
            coordinator,
            all: (0..p.n).collect(),
            seeds,
            terms,
            stored,
            batches: 0,
            size: p.slots * (36.0 / p.slots as f64).round() as usize,
            short: false,
            last: u64::MAX,
            pool: 0,
            announced: (0, 0),
            counted: false,
            approved: Meter::new(p.n).of(Phase::Online).clone(),
            waited: AtomicU64::new(0),
            named: 0,
            all_keep: false,
            rules: 0,
            secret: Vec::new(),
            ideal: None,
            #[cfg(feature = "lab")]
            clear: Vec::new(),
        }
    }

    /// Batches of a few attempts, and lists of any length.
    pub fn small(mut self, size: usize) -> World {
        self.size = size;
        self.coordinator.reschedule(Schedule { least: 1, ..self.coordinator.schedule() }).unwrap();
        self
    }

    /// Another width of steps, and of masks ahead.
    pub fn pace(&mut self, width: usize, ahead: usize) {
        self.coordinator.reschedule(Schedule { width, ahead, ..self.coordinator.schedule() }).unwrap();
    }

    /// Lists send the index first.
    #[cfg(feature = "levers")]
    pub fn index_first(mut self) -> World {
        self.coordinator.index_first(true).unwrap();
        self
    }

    pub fn pk(&self) -> Vec<u8> {
        self.parties[0].group().pk().to_vec()
    }

    /// The signers from number first on, in a circle.
    pub fn signers(&self, first: usize) -> Set {
        if self.named != 0 {
            return self.named;
        }
        if self.p.fixed() { self.p.signers } else { self.p.arc(first, self.p.t) }
    }

    /// All spend their items.
    pub fn discard(&mut self) {
        self.parties.iter_mut().for_each(Party::discard);
        self.coordinator.discard();
    }

    /// A batch with Commit. If it does not pass everywhere, all give it up.
    pub fn batch(&mut self, m: &mut Meter, order: &Order) -> Result<(), Fail> {
        m.begin(Phase::Offline);
        self.run(m, order)
    }

    /// The same in the phase that has begun.
    fn run(&mut self, m: &mut Meter, order: &Order) -> Result<(), Fail> {
        self.batches += 1;
        let end = self.prepare(m, order);
        if end.is_err() {
            self.parties.iter_mut().for_each(Party::abandon);
            self.coordinator.fail();
        }
        self.pool = self.keepers().iter().map(|&j| self.pooled(j, order)).fold(self.pool, usize::max);
        end
    }

    /// The bytes of a holder's items after this batch, counted as if packed. Items that earlier batches left
    /// count as one more batch. A batch that names its signers holds four bytes more.
    fn pooled(&self, j: usize, order: &Order) -> usize {
        let [attempts, kits, coins, _] = self.parties[j].held();
        let batches = 1 + ([attempts, kits, coins] != [order.attempts, order.kits, order.coins]) as usize;
        pool::bytes(&self.p, [attempts, kits, coins], batches) + 4 * batches * (self.named != 0) as usize
    }

    fn prepare(&mut self, m: &mut Meter, order: &Order) -> Result<(), Fail> {
        let (ids, seeds, number) = (&self.all, self.seeds, self.batches);
        let asks = m.coordinator(|| self.coordinator.ask());
        let salt = |i, p: &mut Party, b: &[u8]| p.salt(&seeds.get("salt", i, number), b);
        let salts = of(ids, m.round(ids, &mut self.parties, To::Each(&asks), salt))?;
        #[cfg(feature = "lab")]
        if let Some(shares) = &self.ideal {
            let (rid, digest) = (seeds.get("rid", 0, number), seeds.get("digest", 0, number));
            let (made, clear) = frazil::ideal::batch(shares, &self.secret, *order, &rid, &digest);
            #[cfg(feature = "sealed")]
            self.parties.iter_mut().for_each(|p| p.name_signers(self.named));
            let hold = |(i, (p, x)): (usize, (&mut Party, _))| p.hold(x, &seeds.get("noise", i, number));
            let sent: Vec<_> = self.parties.iter_mut().zip(made).enumerate().map(hold).collect();
            let shown = self.coordinator.hold(&digest, order, &sent).map_err(Fail::Coordinator)?;
            self.clear.push(clear);
            let ids = &self.keepers();
            return of(ids, m.deliver(ids, &mut self.parties, To::All(&shown), |_, p, b| p.take(b)))
                .map(drop);
        }
        let request = m.coordinator(|| self.coordinator.request(order, &salts)).map_err(Fail::Coordinator)?;
        let mut sent = of(ids, m.round(ids, &mut self.parties, To::All(&request), |_, p, b| p.join(b)))?;
        loop {
            let (replies, last) =
                m.coordinator(|| self.coordinator.batch(&sent)).map_err(Fail::Coordinator)?;
            let next = |i, p: &mut Party, b: &[u8]| {
                if last { p.verdict(&seeds.get("noise", i, number), b) } else { p.step(b) }
            };
            sent = of(ids, m.round(ids, &mut self.parties, To::Each(&replies), next))?;
            if last {
                let shown = m.coordinator(|| self.coordinator.committed(&sent)).map_err(Fail::Coordinator)?;
                let ids = &self.keepers();
                let taken = m.deliver(ids, &mut self.parties, To::All(&shown), |_, p, b| p.take(b));
                return of(ids, taken).map(drop);
            }
        }
    }

    /// The next batch of the usual size.
    pub fn fill(&mut self, m: &mut Meter) -> Result<(), Fail> {
        m.begin(Phase::Offline);
        let order = m.coordinator(|| self.coordinator.order(self.size, self.short));
        self.run(m, &order)
    }

    /// Signs a message under the stock verifiers, and runs batches when they are wanted.
    pub fn sign(&mut self, m: &mut Meter, signers: Set, ctx: &[u8], message: &[u8]) -> Result<Vec<u8>, Fail> {
        let (ids, before, group) =
            (members(signers), self.coordinator.counts, self.parties[0].group().clone());
        // With late approval the first list starts on an announcement, and later lists on the message are approved at
        // once.
        let (mut ahead, mut waits) = (1 + (self.p.form == Form::Three) as usize, self.p.late);
        let (first, counted, mut from) = (self.batches, self.counted, None);
        let phase = |waits| if waits && !counted { Phase::Offline } else { Phase::Online };
        m.begin(phase(waits));
        let mut turn = m.coordinator(|| self.coordinator.begin(signers, ctx, message));
        let sig = loop {
            let (entries, list) = match turn.map_err(Fail::Coordinator)? {
                Turn::List(x) => (x, true),
                Turn::Step(x) => (x, false),
                Turn::Signed(sig) => break sig,
                Turn::Empty if self.batches == self.last => {
                    m.attempts(self.coordinator.counts.tested - before.tested, 0);
                    self.since(from, m);
                    return Err(Fail::Stop);
                }
                Turn::Empty => {
                    assert!(self.batches < first + 40, "no list passes");
                    self.fill(m)?;
                    m.begin(phase(waits));
                    turn = m.coordinator(|| self.coordinator.resume());
                    continue;
                }
            };
            if waits && ahead == 0 {
                (waits, from) = (false, Some(m.of(Phase::Online).clone()));
                if !counted {
                    m.begin(Phase::Online);
                }
            }
            let answer = |_, p: &mut Party, b: &[u8]| {
                let approval = || Approval::new(&group, signers, ctx, message);
                if list && waits {
                    return p.announce(Announcement::new(&group, signers, ctx, message).unwrap(), b);
                }
                match (p.sign(approval().filter(|_| list), b), p.waiting().last()) {
                    (Err(Abort::Order), Some(newest)) if !list => {
                        self.waited.fetch_add(1, Relaxed);
                        p.approve(approval().unwrap(), &newest.list)?;
                        p.sign(None, b)
                    }
                    (answer, _) => answer,
                }
            };
            let answers = of(&ids, m.round(&ids, &mut self.parties, To::Each(&entries), answer));
            if answers.is_err() {
                self.coordinator.abandon();
            }
            let answers = answers?;
            if waits {
                ahead -= 1;
                self.announced = (self.announced.0 + 1, self.announced.1 + answers[0].len() as u64);
            }
            turn = m.coordinator(|| self.coordinator.round(&answers));
        };
        m.attempts(self.coordinator.counts.tested - before.tested, 1);
        self.since(from, m);
        m.signed_stock(&self.pk(), ctx, message, &sig);
        Ok(sig)
    }

    /// Adds what the meter has counted since an approval.
    fn since(&mut self, from: Option<Tally>, m: &Meter) {
        let (Some(from), now, sum) = (from, m.of(Phase::Online), &mut self.approved) else { return };
        (sum.rounds, sum.wall) = (sum.rounds + now.rounds - from.rounds, sum.wall + now.wall - from.wall);
        for j in 0..self.p.n {
            sum.sent[j] += now.sent[j] - from.sent[j];
            sum.cpu[j] += now.cpu[j] - from.cpu[j];
        }
    }
}
