//! A party's part of the search in a dead batch.
use super::firm::Phase;
use super::*;
use crate::check::trace;
use crate::check::trace::Replay;
use crate::firm::claims::Signer;
use crate::firm::claims::Tag;
use crate::firm::crew;
use crate::firm::dispute::Basic;
use crate::firm::dispute::Held;
use crate::firm::dispute::MOST_QUESTIONS;
use crate::firm::dispute::all_there;
use crate::firm::dispute::answer;
use crate::firm::dispute::answer::Own;
use crate::firm::dispute::asks;
use crate::firm::dispute::asks::Ask;
use crate::firm::dispute::asks::Public as Known;
use crate::firm::dispute::field::Base;
use crate::firm::dispute::field::Whole;
use crate::firm::dispute::sums;
use crate::firm::dispute::sums::Cache;
use crate::firm::dispute::sums::View;
use crate::firm::rule as firm_rule;

/// What a party computes once for a test.
struct Work<T> {
    known: Known<T>,
    replay: Replay,
    gap: Data,
    word: T,
}

/// What it keeps between questions: their count, and what saves work.
pub(crate) struct Dead {
    asked: usize,
    cache: Cache,
    k: Option<Work<K>>,
    f: Option<Work<F>>,
    p: Option<Work<P>>,
    l: Option<Work<Lam>>,
}

fn open(x: &Data) {
    ct::open_slice(x.words());
    ct::open_slice(x.residues());
    ct::open_slice(x.k());
    ct::open_slice(x.f());
    ct::open_slice(x.p());
    ct::open_slice(x.wide());
    ct::open_slice(x.l());
}

/// Whether the seeds give this key of a set again.
fn again(keys: &Keys, kid: &Digest, set: Set, key: &hash::Key) -> bool {
    let now = zeroize::Zeroizing::new(crew::sums(keys, kid, &[set]));
    hash::same(&now[0], key)
}

impl Run {
    /// Opens a batch after a pass of Join and before the lock. Its points are public from now on. Order at any other
    /// time.
    pub fn open_batch(&mut self) -> Result<(), Abort> {
        if self.firm.is_none() || self.plan.run {
            return Err(Abort::Order);
        }
        let phase = self.phase();
        let late = ((phase == Phase::Locked) | (phase == Phase::Ready)) & !self.holds(firm_rule::LOCK);
        if !((phase == Phase::Working) | (phase == Phase::Closed) | late) {
            return Err(Abort::Order);
        }
        self.state_mut().kill();
        for i in 0..self.store.points.len() {
            open(&self.store.points[i]);
            self.store.values[i] = Data::None;
        }
        let cache = Cache::new(&self.plan);
        self.dead = Some(Box::new(Dead { asked: 0, cache, k: None, f: None, p: None, l: None }));
        Ok(())
    }

    fn view(&self) -> View<'_> {
        View {
            plan: &self.plan,
            store: &self.store,
            rid: &self.rid,
            views: self.views(),
            without: self.without,
        }
    }

    /// Whether the batch is dead, the last reveal was sent and all public vectors are there.
    fn searched(&self, keys: &Keys) -> bool {
        self.dead.is_some()
            && self.phase() == Phase::Dead
            && self.fits(keys)
            && !self.sent(self.plan.rounds()).is_empty()
            && all_there(&self.store.publics)
    }

    /// The weight times the word of the last tally.
    fn word<T: Whole>(&self, keys: &Keys, test: usize) -> T {
        let (words, base) = (self.words(keys, self.plan.rounds() - 1), Base::of(&self.plan.terms, T::RING));
        let weight = T::small(base, base.weight(self.plan.parties.preparers, self.me, [0; 8]));
        ct::open(weight.times(&T::of(&words[test])[0]))
    }

    /// What this party computes once for test number at.
    fn work<T: Whole>(&self, keys: &Keys, at: usize) -> Work<T> {
        let (v, test, gap) = (self.view(), &asks::tests(&self.plan)[at], self.gap(0, at));
        let replay = trace::replay(&self.plan, test, (&self.store, &gap), v.views, (self.me, self.without));
        Work { known: Known::new(v, at), replay, gap, word: self.word(keys, at) }
    }

    fn answer<T: Whole, H: Held>(
        &self,
        held: &H,
        cache: &mut Cache,
        work: &mut Work<T>,
        ask: &Ask,
    ) -> Option<Vec<u8>> {
        let Some(crew) = &self.state().crew else { return None };
        let (replay, word, gap) = (&work.replay, &work.word, T::of(&work.gap));
        let own = Own { me: self.me, setup: &self.setup, crew, replay, word, gap };
        own.answer(self.view(), cache, held, &mut work.known, ask)
    }

    fn claims<T: Whole, H: Held>(
        &self,
        (keys, held): (&Keys, &H),
        cache: &mut Cache,
        work: &mut Option<Work<T>>,
        ask: &Ask,
    ) -> Option<Vec<u8>> {
        if work.is_none() {
            *work = Some(self.work(keys, ask.test));
        }
        match work {
            Some(work) => self.answer(held, cache, work, ask),
            None => None,
        }
    }

    /// The own value in a key dispute, with its signature, if the seeds give the key again.
    fn sworn(&self, keys: &Keys, (signer, kid): (&mut Signer, &Digest), ask: &Ask) -> Option<Vec<u8>> {
        let Some(crew) = &self.state().crew else { return None };
        let q = answer::quarrel(self.view(), &crew.sets, [ask.n[0], ask.n[1], ask.n[2]])?;
        let key = crew.of(q.set)?;
        let good = again(keys, &crew.kid, q.set, key);
        #[cfg(feature = "lab")]
        let good = good || crew.lies;
        if !good {
            return None;
        }
        let mut out = q.value(&self.setup, key);
        ct::open_slice(&out);
        let signature = signer.sign(kid, Tag::Claim, &q.digest(&self.setup), &out);
        out.extend_from_slice(&signature);
        Some(out)
    }

    /// The claims in the ring of the test.
    fn in_ring<H: Held>(&self, by: (&Keys, &H), dead: &mut Dead, ask: &Ask) -> Option<Vec<u8>> {
        match asks::tests(&self.plan)[ask.test].ring {
            Ring::K => self.claims(by, &mut dead.cache, &mut dead.k, ask),
            Ring::F => self.claims(by, &mut dead.cache, &mut dead.f, ask),
            Ring::L(_) => self.claims(by, &mut dead.cache, &mut dead.l, ask),
            _ => self.claims(by, &mut dead.cache, &mut dead.p, ask),
        }
    }

    fn reply<H: Held>(
        &self,
        by: (&Keys, &H),
        signer: (&mut Signer, &Digest),
        dead: &mut Dead,
        ask: &Ask,
    ) -> Option<Vec<u8>> {
        if dead.asked > MOST_QUESTIONS {
            None
        } else if ask.kind == asks::CLAIM {
            self.sworn(by.0, signer, ask)
        } else {
            self.in_ring(by, dead, ask)
        }
    }

    /// The claims on a question, in a dead batch whose last reveal was sent. Order on one outside the view,
    /// and after MOST_QUESTIONS. Refused ones count too, if they have the form and name a ring of the tally.
    pub fn claim<H: Held>(
        &mut self,
        keys: &Keys,
        signer: (&mut Signer, &Digest),
        held: &H,
        question: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Some(ask) = Ask::decode(question) else { return Err(Abort::Malformed) };
            if !self.searched(keys) || ask.test >= asks::tests(&self.plan).len() {
                return Err(Abort::Order);
            }
            let Some(mut dead) = self.dead.take() else { return Err(Abort::Order) };
            dead.asked += 1;
            let out = self.reply((keys, held), signer, &mut dead, &ask);
            self.dead = Some(dead);
            out.ok_or(Abort::Order)
        })
    }

    fn lane<T: Whole>(&self, cache: &Cache, w: Wire, lane: usize) -> Data {
        let base = Base::of(&self.plan.terms, T::RING);
        sums::point::<T>(self.view(), cache, w, lane).data(base, self.plan.nodes[w.0].ring)
    }

    /// Forgets the count of questions.
    #[cfg(feature = "lab")]
    pub fn ask_again(&mut self) {
        self.dead.iter_mut().for_each(|d| d.asked = 0);
    }

    /// Changes one of the own keys, as Crew::spoil does. A second call undoes it.
    #[cfg(feature = "lab")]
    pub fn spoil_key(&mut self, i: usize) {
        let me = self.me;
        self.state_mut().crew.as_mut().expect("a crew").spoil(me, i);
    }

    /// The point on a basic row that the seeds give, but for a value of a set, which comes as it is held.
    #[cfg(feature = "lab")]
    pub fn true_point<H: Held>(&mut self, keys: &Keys, held: &H, row: Basic) -> Data {
        let base = Base::of(&self.plan.terms, Ring::K);
        match row {
            Basic::Join => {
                let weight = K::small(base, base.weight(self.plan.parties.preparers, self.me, [0; 8]));
                return Data::K(vec![weight.times(&self.words(keys, 0)[0].k()[0])]);
            }
            Basic::Lane(w, _)
                if matches!(self.plan.nodes[w.0].ring, Ring::Z(_) | Ring::L(_))
                    || matches!(self.plan.nodes[w.0].op, Op::Low(_)) =>
            {
                let from = if let Op::Low(a) = self.plan.nodes[w.0].op { a } else { w };
                let Op::Drawn(r, _) = self.plan.nodes[from.0].op else { panic!("a drawn wire") };
                let count = self.plan.nodes.len();
                let (points, values) = (nothing(count), nothing(count));
                let mut all =
                    Store { points, values, publics: Vec::new(), handed: Vec::new(), stars: Vec::new() };
                draw(keys, &self.plan, self.plan.regions[r].stream, &self.rid, &mut all);
                if from != w {
                    terms::form(&self.plan, &mut all, w.0, self.small, self.me);
                }
                core::mem::swap(&mut self.store.points[w.0], &mut all.points[w.0]);
            }
            Basic::Lane(w, _) if matches!(self.plan.nodes[w.0].op, Op::Drawn(..)) => {
                crate::firm::probe::wires(keys, &self.plan, &[self.rid], &[w], &mut self.store)
            }
            _ => {}
        }
        self.basic(keys, held, row).expect("a basic row")
    }

    /// The element that this party has revealed in Join.
    fn revealed(&self, keys: &Keys) -> Result<Data, Abort> {
        let sent = self.firm.is_some() && !self.plan.run && self.fits(keys) && self.sent(0).len() == 64;
        if sent { Data::decode(Ring::K, 1, &self.sent(0)[..32]) } else { Err(Abort::Order) }
    }

    /// The weight times the word of the last tally in a ring.
    fn word_in(&self, keys: &Keys, ring: Ring) -> Result<Data, Abort> {
        let Some(i) = first(&self.plan.rings_of(0), ring) else { return Err(Abort::Order) };
        Ok(match ring {
            Ring::K => Data::K(vec![self.word(keys, i)]),
            Ring::F => Data::F(vec![self.word(keys, i)]),
            Ring::L(_) => Data::L(vec![self.word(keys, i)]),
            _ => Data::P(vec![self.word(keys, i)]),
        })
    }

    /// The point on a lane of a basic wire.
    fn lane_of(&self, cache: &Cache, w: Wire, lane: usize) -> Result<Data, Abort> {
        let nodes = &self.plan.nodes;
        if w.0 >= nodes.len() || lane >= nodes[w.0].count || !sums::basic(&self.plan, w) {
            return Err(Abort::Order);
        }
        Ok(match nodes[w.0].ring {
            Ring::Bit | Ring::K => self.lane::<K>(cache, w, lane),
            Ring::Residue | Ring::F => self.lane::<F>(cache, w, lane),
            Ring::Z(_) | Ring::L(_) => self.lane::<Lam>(cache, w, lane),
            _ => self.lane::<P>(cache, w, lane),
        })
    }

    /// The point on a carried value.
    fn carried<H: Held>(&self, held: &H, ring: Ring, number: usize) -> Result<Data, Abort> {
        if ring.whole() {
            return Err(Abort::Order);
        }
        let base = Base::of(&self.plan.terms, ring);
        let Some(x) = sums::carried(held, ring, number) else { return Err(Abort::Order) };
        Ok(sums::Value { small: x, whole: K::ZERO }.data(base, ring))
    }

    /// This party's true claim on a basic row, for its account. Order before the reveal that it is about.
    pub fn basic<H: Held>(&self, keys: &Keys, held: &H, row: Basic) -> Result<Data, Abort> {
        ct::wiped!(STACK, {
            if row == Basic::Join {
                return self.revealed(keys);
            }
            let (Some(dead), true) = (&self.dead, self.searched(keys)) else { return Err(Abort::Order) };
            match row {
                Basic::Word(ring) => self.word_in(keys, ring),
                Basic::Lane(w, lane) => self.lane_of(&dead.cache, w, lane),
                Basic::Carried(ring, number) => self.carried(held, ring, number),
                _ => Err(Abort::Order),
            }
        })
    }
}

/// The first place of a ring in a list.
fn first(rings: &[Ring], ring: Ring) -> Option<usize> {
    let mut out = None;
    for i in 0..rings.len() {
        if out.is_none() && rings[i] == ring {
            out = Some(i);
        }
    }
    out
}
