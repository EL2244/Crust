//! The coordinator's steps in one check ring.
mod levels;
mod pads;
mod parts;
mod row;
mod start;
mod take;
mod ties;

use super::Basic;
use super::Next;
use super::Outer;
use super::Read;
use super::answer;
use super::asks::*;
use super::field::Base;
use super::field::Curve;
use super::field::Pt;
use super::field::Reader;
use super::field::Whole;
use super::field::at_slots;
use super::field::pt;
use super::field::set_of;
use super::field::width;
use super::folds;
use super::rows;
use super::rows::Reads;
use super::sums::Cache;
use super::sums::Sum;
use super::sums::Value;
use super::sums::View;
use super::sums::basic;
use crate::Abort;
use crate::Set;
use crate::bundle::firm as vectors;
use crate::firm::Fault;
use crate::firm::claims::Roster;
use crate::firm::crew;
use crate::firm::pads::Class;
use crate::firm::spot;
use crate::firm::spot::Signed;
use crate::hash::Digest;
use crate::keys::Terms;
use crate::program::Line;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Step;
use crate::program::Wire;
use crate::program::firm::Last;
use crate::program::firm::Load;
use crate::program::firm::Summed;
use crate::program::firm::Test;
use crate::program::members;
use crate::store::Data;
use crate::store::Store;
use crate::wire;

/// What the coordinator reads.
#[derive(Clone, Copy)]
pub struct Desk<'a> {
    pub v: View<'a>,
    pub setup: &'a Digest,
    /// The messages by round and rank.
    pub log: &'a [Vec<Vec<u8>>],
}

/// The answers by rank, where None is a missing one.
type Answers = [Option<Vec<u8>>];

/// Each party's claims.
type Claims<T> = [Vec<Value<T>>];

/// The values of two members.
type Two = (Vec<u8>, Vec<u8>);

/// What an open question must meet, by rank.
enum Wait<T> {
    Start,
    /// The claims on X by place of Open, and on the parts of the sum by slot.
    Levels(Vec<Vec<T>>, Vec<Vec<T>>),
    /// The parts sum to these values.
    Sum(Vec<T>),
    /// The row gives these terms.
    Term(Vec<T>),
    /// The row gives these parts of an element of a bundle.
    Part(Vec<Pt>),
    /// The terms at the place, or the parts in its bundle.
    Pads(Vec<Value<T>>),
    /// The parts of the gap by slot.
    Ties(Vec<Vec<T>>),
    /// The values that two members have claimed.
    Claim(spot::Spot, Two),
    Key(spot::Spot, [Signed; 2]),
    Over,
}

/// The search in one ring.
pub struct Walk<T> {
    public: Public<T>,
    curve: Curve<T>,
    all: Vec<usize>,
    /// Each party's factor of a row in each slot.
    factors: Vec<Vec<T>>,
    ask: Ask,
    asked: Set,
    wait: Wait<T>,
}

fn named(bad: Set) -> Result<(), Next> {
    if bad == 0 { Ok(()) } else { Err(Next::End(Fault::Named(bad))) }
}

/// No honest majority gives such answers.
const STUCK: Next = Next::End(Fault::Order);

/// The bytes of an answer, or none.
fn bytes(answer: &Option<Vec<u8>>) -> &[u8] {
    if let Some(x) = answer { x } else { Default::default() }
}

fn total<T: Whole>(x: &[T]) -> T {
    let mut out = T::default();
    for i in 0..x.len() {
        out = out.plus(&x[i]);
    }
    out
}

/// Entry k of each party's claims.
fn column<T: Whole>(claims: &Claims<T>, k: usize) -> Vec<T> {
    let mut out = Vec::with_capacity(claims.len());
    for j in 0..claims.len() {
        out.push(claims[j][k].whole);
    }
    out
}

fn value<T: Whole>(base: Base, whole: bool, r: &mut Reader, answer: &[u8]) -> Value<T> {
    if whole { Value::whole(r.whole(answer)) } else { Value::small(base, r.small(answer, base)) }
}

/// One value for each entry of whole, a whole one or a small one, and whether the answer has this form.
fn read_one<T: Whole>(base: Base, answer: &[u8], whole: &[bool]) -> (Vec<Value<T>>, bool) {
    let (mut r, mut row) = (Reader::new(), Vec::with_capacity(whole.len()));
    for k in 0..whole.len() {
        row.push(value(base, whole[k], &mut r, answer));
    }
    (row, r.ends(answer))
}

/// The power of two under which claims on a lane modulo 2^n count.
fn shift(plan: &Plan, lane: Option<Wire>) -> usize {
    if let Some(w) = lane
        && let Some(n) = width(plan.nodes[w.0].ring)
    {
        return plan.firm_bits() - plan.held(n);
    }
    0
}

/// Entry k of each party's claims, less a value, as one lane of points.
fn rests<T: Whole>(base: Base, ring: Ring, claims: &Claims<T>, k: usize, less: &Value<T>) -> Vec<Data> {
    let mut out = Vec::new();
    for j in 0..claims.len() {
        out.push(claims[j][k].minus(base, less).data(base, ring));
    }
    out
}

/// The basic row under a lane, its ring, and what comes off the claims. None if the lane is a sum.
fn basic_row<T: Whole>(v: View, cache: &Cache, w: Wire, lane: usize) -> Option<(Basic, Ring, Value<T>)> {
    let (node, base) = (&v.plan.nodes[w.0], Base::of(&v.plan.terms, T::RING));
    if let Some((mask, p)) = cache.shown[w.0] {
        let less = Value::of(base, node.ring, v.store.public(p), node.count, lane);
        Some((Basic::Lane(mask, lane), node.ring, less))
    } else if basic(v.plan, w) {
        Some((Basic::Lane(w, lane), node.ring, Value::default()))
    } else {
        None
    }
}

impl<T: Whole> Walk<T> {
    pub fn new(v: View, test: usize) -> (Walk<T>, Next) {
        let (all, mut factors) = (members(v.plan.parties.preparers), Vec::new());
        for j in 0..all.len() {
            factors.push(at_slots(&v.plan.terms, v.plan.parties.preparers, all[j]));
        }
        let (public, mut curve) = (Public::new(v, test), Curve::new(&v.plan.terms, v.plan.parties.preparers));
        if crate::rule::off(v.without, crate::firm::rule::FIT_ALL) {
            curve.among(2 * v.plan.terms.f);
        }
        let (ask, asked, wait) =
            (Ask { kind: START, test, n: [0; 5] }, v.plan.parties.preparers, Wait::Start);
        (Walk { public, curve, all, factors, ask, asked, wait }, Next::Ask(asked, ask.encode()))
    }

    fn put(&mut self, to: Set, kind: usize, n: [usize; 5], wait: Wait<T>) -> Next {
        (self.ask, self.asked, self.wait) = (Ask { kind, test: self.ask.test, n }, to, wait);
        Next::Ask(to, self.ask.encode())
    }

    fn everyone(&self) -> Set {
        set_of(&self.all)
    }

    /// Reads from each answer one value for each entry of whole, a whole one or a small one.
    fn read(&self, base: Base, answers: &Answers, whole: &[bool]) -> Result<Vec<Vec<Value<T>>>, Next> {
        let (mut out, mut bad, from) = (Vec::new(), 0, members(self.asked));
        for j in 0..answers.len() {
            let (row, good) = read_one(base, bytes(&answers[j]), whole);
            bad |= (!good as Set) << from[j];
            out.push(row);
        }
        named(bad)?;
        Ok(out)
    }

    /// Whether claims fit. Those on a lane modulo 2^n count modulo the power in which the points are held.
    fn fit(&self, plan: &Plan, lane: Option<Wire>, points: &[T]) -> bool {
        let factor = T::small(Base::of(&plan.terms, T::RING), pt(1 << shift(plan, lane)));
        let mut scaled = Vec::with_capacity(points.len());
        for j in 0..points.len() {
            scaled.push(factor.times(&points[j]));
        }
        self.curve.fits(&scaled)
    }

    /// Cuts a sum whose claims, with its constant, do not fit.
    fn cut<O: Outer>(&mut self, v: View, cache: &mut Cache, outer: &O, of: [usize; 3], claims: &[T]) -> Next {
        let Some(sum) = self.public.sum(v, cache, outer, of) else { return STUCK };
        let (len, constant, mut rest, mut bad) = (sum.len(), sum.constant, Vec::new(), 0);
        for j in 0..claims.len() {
            rest.push(claims[j].minus(&constant));
            bad |= (!rest[j].is_zero() as Set) << self.all[j];
        }
        if len == 0 {
            return Next::End(Fault::Named(bad));
        }
        self.put(self.everyone(), CUT, [of[0], of[1], of[2], 0, len], Wait::Sum(rest))
    }

    /// Ends with accounts on a row.
    fn accounts(&mut self, row: Basic, claims: Vec<Data>) -> Next {
        self.wait = Wait::Over;
        Next::Accounts(row, claims)
    }

    /// Goes on with a lane whose claims do not fit.
    fn descend<O: Outer>(
        &mut self,
        v: View,
        cache: &mut Cache,
        outer: &O,
        at: Read,
        (claims, k): (&Claims<T>, usize),
    ) -> Next {
        let base = Base::of(&v.plan.terms, T::RING);
        match at {
            Read::Carried(n) => self
                .accounts(Basic::Carried(T::SMALL, n), rests(base, T::SMALL, claims, k, &Value::default())),
            Read::Lane(w, lane) => match basic_row(v, cache, w, lane) {
                Some((row, ring, less)) => self.accounts(row, rests(base, ring, claims, k, &less)),
                None => self.cut(v, cache, outer, [LANE, w.0, lane], &column(claims, k)),
            },
        }
    }

    /// Cuts rows whose terms have a sum other than zero.
    fn rows(&mut self, from: usize, to: usize, terms: Vec<T>) -> Next {
        if total(&terms).is_zero() {
            return STUCK;
        }
        if to - from > 1 {
            return self.put(self.everyone(), ROWS, [from, to, 0, 0, 0], Wait::Sum(terms));
        }
        let (i, lane) = self.public.rows.find(from);
        self.put(self.everyone(), ROW, [self.public.rows.lines[i], lane, i, 0, 0], Wait::Term(terms))
    }

    fn pads(&mut self, plan: &Plan, place: usize, lane: usize, terms: Vec<Value<T>>) -> Next {
        self.put(plan.steps[place].senders, PADS, [place, lane, 0, 0, 0], Wait::Pads(terms))
    }

    /// Asks two members of a set to sign the values that they have claimed.
    fn quarrel(&mut self, v: View, on: [usize; 3], two: Set, values: Two) -> Next {
        let Some(q) = answer::quarrel(v, &[on[2] as Set], on) else { return STUCK };
        self.put(two, CLAIM, [on[0], on[1], on[2], 0, 0], Wait::Claim(q, values))
    }
}

fn bits(ring: Ring) -> usize {
    if let Ring::Z(n) = ring { n } else { 1 }
}

/// The reply to a place of whole values.
fn reply<'a, T: Whole>(plan: &Plan, store: &'a Store, place: usize) -> &'a [T] {
    if let Some(p) = plan.steps[place].public { T::of(store.public(p)) } else { Default::default() }
}

/// The value that a place of Open has shown.
fn opened<T: Whole>(plan: &Plan, store: &Store, last: &Last) -> T {
    reply::<T>(plan, store, last.place.0)[0]
}

/// Whether two small values agree: in the Galois ring in the low n bits of each coordinate, else in full.
fn agree(base: Base, a: Pt, b: Pt, n: usize) -> bool {
    base.cut(base.sub(a, b), n) == [0; 8]
}
