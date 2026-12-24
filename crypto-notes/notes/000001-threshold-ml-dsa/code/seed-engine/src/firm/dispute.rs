//! The search in a dead batch: claims in the clear, cuts, pads and the key dispute. Each question stands alone, so a
//! party answers from its view and keeps no state of the search but a count.
pub(crate) mod answer;
pub(crate) mod asks;
pub(crate) mod field;
mod folds;
mod rows;
pub(crate) mod sums;
mod walk;

use super::Fault;
use super::claims::Roster;
use super::tally;
use crate::Abort;
use crate::Set;
use crate::fp::P;
use crate::fq::F;
use crate::hash::Digest;
use crate::k::K;
use crate::keys::Keys;
use crate::lam::Lam;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Wire;
use crate::relay::Relay;
use crate::store::Data;
use crate::store::Store;
use sums::Cache;
use sums::View;
use walk::Desk;
use walk::Walk;

/// The most questions of a search, and the most that a preparer takes. Six questions cut a range under 2^32.
/// A path has at most eleven before it cuts a lane (start, levels, six on rows, a row, pads, a second row,
/// or two and a cut of X, Y, Z, gap or mu), then three such cuts: a link wire, a sum of bits, a given wire.
pub const MOST_QUESTIONS: usize = 32;

/// A lane that a given wire reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Read {
    /// A lane of a wire of the program.
    Lane(Wire, usize),
    /// A carried residue, by a number that the program fixes. It is never cut.
    Carried(usize),
}

/// What only the signing layer knows of its given wires, from public values alone.
pub trait Outer {
    /// A lane of a given wire as a sum with public factors, and its public term. A carried residue counts with its own
    /// public term inside. For a wire modulo 2^22 factors and term count modulo 2^32. The sides of tie_sum are not asked for.
    /// The lanes are those of drawn or shown wires or of values of sets, or a search may end with no name. A false or
    /// empty list can name honest preparers.
    fn reads(&self, w: Wire, lane: usize) -> (Vec<(Read, u32)>, u32);
}

/// What a preparer holds of its carried parts. A dead batch opens these points to its coordinator, which can end any
/// batch, so carried parts are dropped after a failure.
pub trait Held: Outer {
    /// Its point of a carried residue, or None if there is no such number.
    fn carried(&self, number: usize) -> Option<u32>;
    /// The same for a carried value modulo 2^22, such as a form that the signing layer draws.
    fn carried_wide(&self, _: usize) -> Option<crate::gr::Element> {
        None
    }
}

/// Whether no public vector is missing.
pub(crate) fn all_there(publics: &[Data]) -> bool {
    let mut all = true;
    for i in 0..publics.len() {
        all &= !matches!(publics[i], Data::None);
    }
    all
}

/// A row on which each preparer gives an account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Basic {
    /// The word of Join, against the m_j that was revealed.
    Join,
    /// The word of the last tally in a check ring, times the weight of its sender.
    Word(Ring),
    /// A lane of a drawn wire or of a value of a set.
    Lane(Wire, usize),
    /// A carried residue, in its ring.
    Carried(Ring, usize),
}

/// The next step of the search.
pub enum Next {
    /// A question to these preparers, for Run::claim.
    Ask(Set, Vec<u8>),
    /// A request to all holders that are not named, for key_point.
    Key(Vec<u8>),
    /// Each preparer accounts for its claim, by rank. One of these claims is false.
    Accounts(Basic, Vec<Data>),
    /// The search has ended.
    End(Fault),
}

enum Branch {
    None,
    K(Box<Walk<K>>),
    F(Box<Walk<F>>),
    P(Box<Walk<P>>),
    L(Box<Walk<Lam>>),
}

impl Branch {
    /// The search in test number i, which lies in this ring.
    fn new(v: View, ring: Ring, i: usize) -> (Branch, Next) {
        match ring {
            Ring::K => {
                let (walk, next) = Walk::new(v, i);
                (Branch::K(Box::new(walk)), next)
            }
            Ring::F => {
                let (walk, next) = Walk::new(v, i);
                (Branch::F(Box::new(walk)), next)
            }
            Ring::L(_) => {
                let (walk, next) = Walk::new(v, i);
                (Branch::L(Box::new(walk)), next)
            }
            _ => {
                let (walk, next) = Walk::new(v, i);
                (Branch::P(Box::new(walk)), next)
            }
        }
    }

    fn take<O: Outer>(
        &mut self,
        on: (Desk, &Roster),
        cache: &mut Cache,
        outer: &O,
        from: Set,
        answers: &[Option<Vec<u8>>],
    ) -> Next {
        match self {
            Branch::None => Next::End(Fault::Order),
            Branch::K(walk) => walk.take(on, cache, outer, from, answers),
            Branch::F(walk) => walk.take(on, cache, outer, from, answers),
            Branch::P(walk) => walk.take(on, cache, outer, from, answers),
            Branch::L(walk) => walk.take(on, cache, outer, from, answers),
        }
    }
}

/// The values m_j of Join.
fn joins(messages: &[Vec<u8>]) -> Vec<Data> {
    let mut words = Vec::new();
    for j in 0..messages.len() {
        words.push(Data::K(vec![K::decode(&messages[j][..32])]));
    }
    words
}

/// The len bytes of each message from back bytes before its end on, with zeros for a salt.
fn entries(messages: &[Vec<u8>], back: usize, len: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for j in 0..messages.len() {
        let first = messages[j].len() - back;
        let mut entry = messages[j][first..first + len].to_vec();
        entry.resize(len + 32, 0);
        out.push(entry);
    }
    out
}

/// The first ring whose entries do not cancel. They lie in the last tail bytes of the messages.
fn failed(rings: &[Ring], messages: &[Vec<u8>], tail: usize) -> Option<usize> {
    for i in 0..rings.len() {
        let entries = entries(messages, tail - Ring::elements(&rings[..i]), rings[i].bytes(1));
        if !matches!(tally::cancels(&rings[i..i + 1], &entries), Ok(true)) {
            return Some(i);
        }
    }
    None
}

/// The coordinator's search.
pub struct Search {
    plan: Plan,
    store: Store,
    views: Vec<Digest>,
    log: Vec<Vec<Vec<u8>>>,
    setup: Digest,
    cache: Cache,
    branch: Branch,
    asked: usize,
    without: u64,
}

impl Search {
    /// After a Join or a last tally that has failed. The caller has given the relay all public vectors that it gives
    /// to a run. End(Order) at any other time, or after a last tally if a public vector is missing.
    pub fn new(relay: Relay, setup: &Digest) -> (Search, Next) {
        Search::begin(relay, setup, 0)
    }

    /// The same, after a batch with some rules left out.
    #[cfg(feature = "lab")]
    pub fn without(relay: Relay, setup: &Digest, rules: u64) -> (Search, Next) {
        Search::begin(relay, setup, rules)
    }

    fn begin(relay: Relay, setup: &Digest, without: u64) -> (Search, Next) {
        let failed = relay.passed() == Some(false);
        let (plan, publics, views, log) = relay.into_parts();
        let store =
            Store { points: Vec::new(), values: Vec::new(), publics, handed: Vec::new(), stars: Vec::new() };
        let (cache, branch) = (Cache::new(&plan), Branch::None);
        let mut out = Search { plan, store, views, log, setup: *setup, cache, branch, asked: 1, without };
        let next = if failed & !out.plan.run { out.first() } else { Next::End(Fault::Order) };
        (out, next)
    }

    fn first(&mut self) -> Next {
        if self.log.len() == 1 {
            return Next::Accounts(Basic::Join, joins(&self.log[0]));
        }
        if !all_there(&self.store.publics) {
            return Next::End(Fault::Order);
        }
        let (plan, store, views) = (&self.plan, &self.store, &self.views);
        let (v, rings) =
            (View { plan, store, rid: &views[0], views, without: self.without }, plan.rings_of(0));
        let Some(i) = failed(&rings, &self.log[plan.rounds()], plan.tails(plan.rounds()).0) else {
            return Next::End(Fault::Order);
        };
        let (branch, next) = Branch::new(v, rings[i], i);
        self.branch = branch;
        next
    }

    /// Takes the answers of those that were asked, rising, where None is a missing one. It ends (Order) where it would
    /// pass MOST_QUESTIONS.
    pub fn take<O: Outer>(
        &mut self,
        roster: &Roster,
        outer: &O,
        from: Set,
        answers: &[Option<Vec<u8>>],
    ) -> Next {
        let (plan, store, views) = (&self.plan, &self.store, &self.views);
        if views.is_empty() {
            return Next::End(Fault::Order);
        }
        let v = View { plan, store, rid: &views[0], views, without: self.without };
        let desk = Desk { v, setup: &self.setup, log: &self.log };
        let next = self.branch.take((desk, roster), &mut self.cache, outer, from, answers);
        self.asked += matches!(next, Next::Ask(..)) as usize;
        if self.asked > MOST_QUESTIONS {
            self.branch = Branch::None;
            return Next::End(Fault::Order);
        }
        next
    }

    /// The plan and the digests of the batch.
    pub fn view(&self) -> (&Plan, &[Digest]) {
        (&self.plan, &self.views)
    }
}

/// A holder's answer to Next::Key.
pub fn key_point(keys: &Keys, roster: &Roster, request: &[u8]) -> Result<Vec<u8>, Abort> {
    Ok(super::spot::point(keys, roster, request)?.1)
}

#[cfg(feature = "lab")]
impl crate::program::Place {
    /// Its number.
    pub fn number(self) -> usize {
        self.0
    }
}

#[cfg(feature = "lab")]
impl Plan {
    /// All wires, with their rings, counts and rounds.
    pub fn all_wires(&self) -> Vec<(Wire, Ring, usize, usize)> {
        self.nodes.iter().enumerate().map(|(i, n)| (Wire(i), n.ring, n.count, n.ready)).collect()
    }
}

#[cfg(feature = "lab")]
impl super::crew::Crew {
    /// Changes key number i as flip does, for a cheater, which signs what the changed key gives.
    pub fn spoil(&mut self, me: usize, i: usize) -> Set {
        self.lies = true;
        self.flip(me, i)
    }

    /// Changes key number i among those of pairs and for covers, as a fault does, and gives its set.
    pub fn flip(&mut self, me: usize, i: usize) -> Set {
        let others = crate::program::members(self.preparers & !(1 << me));
        let i = i % (others.len() + self.sets.len());
        if i < others.len() {
            self.pairs[others[i]][0] ^= 1;
            return 1 << me | 1 << others[i];
        }
        self.covers[i - others.len()][0] ^= 1;
        self.sets[i - others.len()]
    }
}
