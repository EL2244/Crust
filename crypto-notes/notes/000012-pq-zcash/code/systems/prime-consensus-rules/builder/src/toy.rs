//! A toy chain: deposits, payments from new and old notes, builders, a sync service and mergers.
//! Keys, notes and routing words come from a fixed seed.

use crate::builder::{self, Index};
use crate::chain::{Chain, Coin, Item, Tx};
use crate::names::*;
use crate::prover::{Mode, Object, Prover};
use crate::schedule;
use crate::steps::Step;
use crate::wallet::*;
use prime_rows::base::Rng;

pub struct World {
    pub prover: Prover,
    pub chain: Chain,
    pub g: Rng,
    coins: Vec<Coin>,
    pub alice: Account,
    /// Two of three keys.
    pub board: Account,
    loud: bool,
}

pub const NO: Hd = [0; 24];

impl World {
    pub fn new(mode: Mode, loud: bool) -> World {
        let mut g = Rng::new(1);
        let coins: Vec<Coin> = (0..16).map(|_| Coin { id: g.dg(), amount: 1_000_000, owner: g.dg() }).collect();
        let (alice, board) = (Account::new(1, 1, &mut g), Account::new(2, 3, &mut g));
        World { prover: Prover::new(mode), chain: Chain::new(&coins), g, coins, alice, board, loud }
    }
    /// Prints the steps run since the last report.
    pub fn report(&self, what: &str) {
        let steps = self.prover.take_steps();
        let list: Vec<String> = steps.iter().map(|(k, n)| format!("{n} {k}")).collect();
        if self.loud {
            println!("{what}: {} steps ({})", steps.values().sum::<usize>(), list.join(", "));
        }
    }
    pub fn words(&mut self, n: usize) -> Vec<Dg> {
        (0..n).map(|_| self.g.dg()).collect()
    }
    /// A coin that the chain holds.
    pub fn coin(&self) -> Coin {
        self.coins[0]
    }
    pub fn mine(&mut self, items: Vec<Item>) {
        self.chain.block(&self.prover, &items).expect("block");
    }
    /// A block of other people's stamps of these sizes.
    pub fn others(&mut self, sizes: &[usize]) {
        let items = sizes.iter().map(|n| Item::Others(self.words(*n))).collect();
        self.mine(items);
    }
    pub fn close_epoch(&mut self) {
        self.chain.close_epoch(&self.prover);
    }
    pub fn to(&mut self, values: &[u64]) -> Vec<(Owned, u64)> {
        values.iter().map(|v| (self.alice.address(&mut self.g), *v)).collect()
    }
    /// Alice's plan to pay herself these values from these notes, with a coin if there are none.
    pub fn plan(&mut self, spends: &[&Owned], values: &[u64], e: u64) -> Plan {
        let pay = self.to(values);
        let coin: Vec<Coin> = if spends.is_empty() { self.coins.pop().into_iter().collect() } else { vec![] };
        Plan::new(&self.alice, spends, &pay, &coin, e, &mut self.g)
    }
    /// The two steps after Alice's approval.
    pub fn approve(&self, plan: &Plan, bun: &Object, list: &List) -> Object {
        let a = plan.approval(&self.alice);
        let auths = self.alice.sign(&self.prover, &[0], &a);
        self.prover.release("WalkJoinClose", &[bun, &auths], plan.finish(list, self.alice.walk(&a, 0)))
    }
    /// A plan of up to 15 outputs, four to a step but for the first, at the newest anchor.
    pub fn outputs(&self, plan: &Plan) -> (Object, List) {
        let (n, mut held): (usize, Option<(Object, List)>) = (plan.slots.len(), None);
        let mut from = 0;
        loop {
            let kept = held.as_ref().map_or(List::default(), |h| List::new(h.1.words.clone()));
            let last = n - from <= 4;
            let to = if last { n } else { from + (n - from - 1) % 4 + 1 };
            let (w, list) = plan.pay(from..to, self.chain.anchor, &kept, last);
            let o = match &held {
                None => self.prover.small("Pay", &[], w),
                Some(h) => self.prover.small("PayA", &[&h.0], w),
            };
            if last {
                return (o, list);
            }
            held = Some((o, list));
            from = to;
        }
    }
    /// Shields a coin into notes of these values and mines it among other stamps.
    pub fn deposit(&mut self, values: &[u64]) -> Plan {
        let plan = self.plan(&[], values, self.chain.epoch());
        let (bun, list) = self.outputs(&plan);
        let tx = plan.stamped(self.prover.wrap(&self.approve(&plan, &bun, &list)), &[]);
        let (before, after) = (self.words(20), self.words(9));
        self.mine(vec![Item::Others(before), Item::Tx(tx), Item::Others(after)]);
        plan
    }
    /// A Stretch over the whole of the running epoch.
    pub fn stretch(&self) -> (Object, Set) {
        builder::stretch(&self.prover, &self.chain.ticks_of(self.chain.epoch()))
    }
    /// A payment from two notes of this epoch: the masked Stamp.
    pub fn pay_new(&mut self, a: &Owned, b: &Owned, values: &[u64], s: &(Object, Set)) -> (Plan, Object) {
        let mut plan = self.plan(&[a, b], values, self.chain.epoch());
        plan.locate(&self.chain, Some(&s.1));
        let (w, list) = plan.pay(0..plan.slots.len(), hw(&s.0.header, 1), &List::default(), true);
        let bun = self.prover.small("PayS", &[&s.0], Step { inputs: [NO, NO, s.0.header], ..w });
        let stamp = self.approve(&plan, &bun, &list);
        (plan, stamp)
    }
    pub fn tx(&self, plan: &Plan, stamp: &Object) -> Tx {
        plan.stamped(self.prover.wrap(stamp), &[])
    }
    pub fn index(&mut self, e: u64, plan: schedule::Plan) -> Index {
        let r0 = self.g.dg();
        Index::build(&self.prover, &self.chain, plan, e, r0)
    }
    /// Indexes all closed epochs that the history lacks, and makes the Range afresh.
    pub fn history(&mut self, mut epochs: Vec<Index>) -> History {
        for e in epochs.len() as u64..self.chain.epoch() {
            epochs.push(self.index(e, schedule::Plan::DIRECT));
        }
        let (range, paths) = builder::range(&self.prover, &epochs.iter().map(|x| &x.tree).collect::<Vec<_>>());
        History { epochs, range, paths }
    }
}
