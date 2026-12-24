//! A toy chain that uses every circuit: mints, payments from new and old notes, a shared account, caches, merges, cuts and wide merges.

use crate::bundle::{Body, Mint, Note, Plan, Request};
use crate::cache::{self, Cache, Entry, Fact};
use crate::chain::{Block, Chain, Pack};
use crate::join::{self, Lane as DeriveLane, Part, Promise, Slot, Store};
use crate::keys::{shared, Account, Address, Device, HostKey, Label};
use crate::net::Net;
use crate::stamp::{Host, Prover, Stamp};
use crate::witness::Witness;
use crate::{bytes, num, wire, Rng, W, Z};
use std::rc::Rc;

/// An account with its devices and the notes that it has been told of.
pub struct Wallet {
    pub account: Account,
    pub label: Label,
    pub devices: Vec<Device>,
    pub addr: Address,
    pub notes: Vec<Note>,
}
impl Wallet {
    pub fn single(net: &Net, seed: u8) -> Wallet {
        let d = Device::new([seed; 32]);
        let account = d.single(net, 0);
        Wallet { addr: account.address(net, &num(0)), account, label: Label::Single(0), devices: vec![d], notes: vec![] }
    }
    pub fn shared(net: &Net, seed: u8, t: u64, members: u8) -> Wallet {
        let (devices, label): (Vec<Device>, W) =
            ((0..members).map(|i| Device::new([seed + i; 32])).collect(), [1 + 256 * seed as u64, 0, 0, 0]);
        let account = shared(net, &devices.iter().collect::<Vec<_>>(), label, t);
        Wallet { addr: account.address(net, &num(0)), account, label: Label::Shared(label), devices, notes: vec![] }
    }
    /// A plan that spends the first `inputs` notes, pays `v` to each payee, and returns the rest but the cap as change.
    pub fn plan(&mut self, net: &Net, rng: &mut Rng, inputs: usize, payees: &[W], v: u64, till: u64) -> Plan {
        let spends: Vec<(Note, Address)> = self.notes.drain(..inputs).map(|n| (n, self.addr)).collect();
        let (cap, total) = (10, spends.iter().map(|s| s.0.v).sum::<u64>());
        let mut outputs: Vec<_> = payees.iter().map(|p| (*p, v, rng.word())).collect();
        outputs.push((self.addr.pk, total - v * payees.len() as u64 - cap, rng.word()));
        let memo = (0..60).map(|_| rng.word()).collect();
        let rq = Request { spends, outputs, cap, change: self.addr.pk, till, memo, fill: true, ..Default::default() };
        Plan::new(net, &self.account, &rq, rng.word()).expect("a funded request")
    }
    /// Proves V at the anchor of length l, asks the devices, and proves S.
    pub fn pay<P: Prover>(
        &self,
        h: &mut Host<P>,
        chain: &Chain,
        plan: &Plan,
        l: u64,
        cache: Option<(&Cache, &P::Object)>,
    ) -> Stamp<P::Object> {
        let (net, a) = (h.net, chain.anchors[l as usize]);
        let body = plan.body(net, a.e, 3);
        let cache = cache.map(|c| (c.0, c.1, chain.lift(net, chain.height_of(&c.0.a).unwrap(), l)));
        let value = h.prove_value(plan, &body, &a, &|cm| chain.path(net, cm, l), &chain.epochs, cache).expect("V holds");
        let approve = |d: &Device| d.approve(net, self.label, &self.account, plan).expect("the device approves");
        let approvals: Vec<_> = self.devices.iter().rev().take(self.account.policy.t as usize).map(approve).collect();
        h.release(chain, &a, &self.account, plan, &body, &value, &approvals).expect("S holds")
    }
    /// Takes the notes of a mined plan that are addressed to this wallet.
    pub fn receive(&mut self, plan: &Plan, body: &Body) {
        self.notes.extend(plan.outputs().chain([plan.change(body.fee)]).filter(|n| n.pk == self.addr.pk && n.v > 0));
    }
}

/// The transparent pool, as far as the scenario needs it.
pub trait Lane {
    /// What a block carries for a proof.
    fn evidence(&mut self, object: Vec<u8>) -> Vec<u8>;
    /// The mints of the next block, whose coinbase mints to `pay` or else pays the miner a coin. None if the block is refused.
    fn mine(&mut self, packs: &[Pack], pay: Option<W>) -> Option<Vec<Mint>>;
    /// A section that spends the miner's coins: its digest, its first input's id, and its value.
    fn deposit(&mut self) -> (W, W, u64);
    /// The digest of a section that pays out v.
    fn exit(&mut self, v: u64) -> W;
}
/// Random ids, and a constant issuance.
pub struct ToyLane(pub Rng);
impl Lane for ToyLane {
    fn evidence(&mut self, object: Vec<u8>) -> Vec<u8> {
        object
    }
    fn mine(&mut self, _: &[Pack], pay: Option<W>) -> Option<Vec<Mint>> {
        Some(pay.iter().map(|k| Mint { id: self.0.word(), kappa: *k, v: 50000 }).collect())
    }
    fn deposit(&mut self) -> (W, W, u64) {
        (self.0.word(), self.0.word(), 50000)
    }
    fn exit(&mut self, _: u64) -> W {
        self.0.word()
    }
}

/// The chain and its blocks, each checked as it is added.
pub struct Run<'a> {
    pub chain: Chain,
    pub blocks: Vec<Block>,
    /// The objects of the mined stamps, in order.
    pub objects: Vec<Vec<u8>>,
    pub lane: &'a mut dyn Lane,
}
impl Run<'_> {
    pub fn mine(&mut self, net: &Net, packs: Vec<Pack>, pay: Option<W>) -> Vec<Mint> {
        let b = Block { mints: self.lane.mine(&packs, pay).expect("an honest block"), packs };
        self.chain.check(net, &b).expect("an honest block");
        self.chain.push(net, &b);
        self.blocks.push(b.clone());
        b.mints
    }
    /// n blocks whose coinbases go to the wallet.
    pub fn fund(&mut self, net: &Net, rng: &mut Rng, w: &mut Wallet, n: usize) {
        for _ in 0..n {
            let note = Note { pk: w.addr.pk, v: 0, psi: Z, rcm: rng.word() };
            let m = self.mine(net, vec![], Some(note.kappa(net)))[0];
            w.notes.push(Note { v: m.v, psi: Mint::psi(net, &m.id), ..note });
        }
    }
    /// Each block with the header's two words and its length.
    pub fn image(&self, net: &Net) -> Vec<u8> {
        let mut o = vec![];
        for (b, a) in self.blocks.iter().zip(&self.chain.anchors[1..]) {
            let x = wire::block(b);
            assert_eq!(wire::parse_block(&x).as_ref(), Some(b));
            o.extend(bytes(&[a.word, wire::block_root(net, b)]));
            o.extend((x.len() as u64).to_le_bytes());
            o.extend(x);
        }
        o
    }
    pub fn idle(&mut self, net: &Net, n: u64) {
        (0..n).for_each(|_| drop(self.mine(net, vec![], Some(num(1)))));
    }
    /// Wraps a fresh stamp and mines it.
    pub fn mine_fresh<P: Prover>(&mut self, h: &mut Host<P>, s: &Stamp<P::Object>) {
        let sealed = h.seal(s);
        let mut pack = h.pack(&self.chain, &sealed);
        self.objects.push(pack.evidence.clone());
        pack.evidence = self.lane.evidence(pack.evidence);
        self.mine(h.net, vec![pack], Some(num(1)));
    }
    /// Rerandomizes a stamp at the tip's anchor first.
    pub fn mine_stamp<P: Prover>(&mut self, h: &mut Host<P>, s: &Stamp<P::Object>) {
        let fresh = h.cut(&self.chain, &self.chain.tip(), s, |_| true).expect("the stamp lifts");
        self.mine_fresh(h, &fresh);
    }
}

/// `wide` payments go through the wide circuits at the end (0 for none), and `gap` epochs pass before a cache is extended.
pub fn run<'a, P: Prover>(h: &mut Host<P>, lane: &'a mut dyn Lane, wide: usize, gap: u64) -> Run<'a> {
    let (net, mut rng) = (h.net, Rng::seeded(1));
    let mut r = Run { chain: Chain::genesis(net), blocks: vec![], objects: vec![], lane };
    let (mut alice, mut bob, mut carol) = (Wallet::single(net, 1), Wallet::single(net, 2), Wallet::shared(net, 3, 4, 5));
    r.mine(net, vec![], None);
    r.fund(net, &mut rng, &mut carol, 1);
    r.fund(net, &mut rng, &mut alice, 10 + wide);
    r.idle(net, 104u64.saturating_sub(r.chain.len()).max(3));

    // A shielding: outputs only, under a one-time key of the host.
    let (l, (digest, id, v), once) = (r.chain.len(), r.lane.deposit(), HostKey::new(net, &rng.word()));
    let outputs = vec![(bob.addr.pk, v - 10, rng.word())];
    let rq = Request {
        outputs,
        vbal: -(v as i64),
        cap: 10,
        change: bob.addr.pk,
        till: l + 56,
        coin: id,
        lane: digest,
        fill: true,
        ..Default::default()
    };
    let (plan, a) = (Plan::new(net, &once.account, &rq, rng.word()).unwrap(), r.chain.tip());
    let body = plan.body(net, a.e, 3);
    let value = h.prove_value(&plan, &body, &a, &|_| None, &[], None).unwrap();
    let s = h.release(&r.chain, &a, &once.account, &plan, &body, &value, &[once.sign(h.message(&plan))]).unwrap();
    r.mine_stamp(h, &s);
    bob.receive(&plan, &body);

    // Three payments from new notes at different anchors: one group, two groups, and four signers of five.
    let (l, to) = (r.chain.len(), [bob.addr.pk; 70]);
    let plans = [
        alice.plan(net, &mut rng, 2, &to[..1], 700, l + 56),
        alice.plan(net, &mut rng, 3, &to[..3], 100, l + 56),
        carol.plan(net, &mut rng, 1, &to[..1], 50, l + 56),
    ];
    let s = [
        alice.pay(h, &r.chain, &plans[0], l - 2, None),
        alice.pay(h, &r.chain, &plans[1], l - 1, None),
        carol.pay(h, &r.chain, &plans[2], l, None),
    ];
    let tip = r.chain.tip();
    let two = h.merge(&r.chain, &tip, &s[0], &s[1]).unwrap();
    let three = h.merge(&r.chain, &tip, &two, &s[2]).unwrap();
    let first = three.bodies[0].clone();
    let (one, rest) =
        (h.cut(&r.chain, &tip, &three, |b| *b == first).unwrap(), h.cut(&r.chain, &tip, &three, |b| *b != first).unwrap());
    let overlap = h.merge(&r.chain, &tip, &rest, &two).unwrap();
    let again = h.merge(&r.chain, &tip, &overlap, &one).unwrap();
    r.mine_stamp(h, &again);
    for (p, s) in plans.iter().zip(&s) {
        [&mut alice, &mut bob, &mut carol].into_iter().for_each(|w| w.receive(p, &s.bodies[0]));
    }

    // A bundle of 18 groups, and an exit.
    let plan = alice.plan(net, &mut rng, 1, &to, 1, l + 56);
    let s = alice.pay(h, &r.chain, &plan, r.chain.len(), None);
    r.mine_stamp(h, &s);
    let spends = vec![(bob.notes.remove(0), bob.addr)];
    let rq = Request {
        spends,
        vbal: 20000,
        cap: 10,
        change: bob.addr.pk,
        till: l + 56,
        lane: r.lane.exit(20000),
        fill: true,
        ..Default::default()
    };
    let plan = Plan::new(net, &bob.account, &rq, rng.word()).unwrap();
    let s = bob.pay(h, &r.chain, &plan, r.chain.len(), None);
    r.mine_stamp(h, &s);

    // One epoch later: a spend with history reads, and the start of a cache.
    r.idle(net, net.epoch_len() + net.lag + 8 - r.chain.len());
    let l1 = r.chain.len();
    let plan = bob.plan(net, &mut rng, 2, &[alice.addr.pk], 10, l1 + 56);
    let s = bob.pay(h, &r.chain, &plan, l1 - 3, None);
    r.mine_stamp(h, &s);
    let keys: Vec<W> = alice.notes[..2].iter().map(|n| n.ka(net, &alice.addr)).collect();
    let a1 = r.chain.anchors[l1 as usize];
    let (wit, old) = cache::hs(net, a1.word, &[], &a1, &[(keys[0], 0), (keys[1], 0)], &r.chain.epochs).unwrap();
    let old_proof = h.step(&[], &wit, old.word(net), a1.word).object;

    let cur = if net.join { joined(h, &mut r, &keys, old, old_proof, gap) } else { served(h, &mut r, &keys, old, old_proof, gap) };
    let l2 = r.chain.len();
    r.idle(net, 5);
    let plan = alice.plan(net, &mut rng, 2, &to[..1], 10, l2 + 56);
    let s = alice.pay(h, &r.chain, &plan, l2 + 2, Some((&cur.0, &cur.1)));
    r.mine_stamp(h, &s);

    if wide > 0 {
        let l = r.chain.len();
        let plans: Vec<_> = (0..wide).map(|_| alice.plan(net, &mut rng, 1, &to[..1], 10, l + 56)).collect();
        let stamps: Vec<_> = plans.iter().map(|p| alice.pay(h, &r.chain, p, l, None)).collect();
        r.idle(net, 1);
        let all = h.merge_wide(&r.chain, &r.chain.tip(), &stamps.iter().collect::<Vec<_>>()).unwrap();
        r.mine_fresh(h, &all);
    }
    r
}

type Held<P> = (Cache, Rc<<P as Prover>::Object>);
/// Later, one key's fact is extended by the wallet, and the other's through a service. With no gap both are made anew.
fn served<P: Prover>(h: &mut Host<P>, r: &mut Run, keys: &[W], old: Cache, old_proof: Rc<P::Object>, gap: u64) -> Held<P> {
    let (net, l1) = (h.net, r.chain.height_of(&old.a).unwrap());
    let a1 = r.chain.anchors[l1 as usize];
    r.idle(net, 1 + gap * net.epoch_len());
    let (l2, a2, lo) = (r.chain.len(), r.chain.tip(), if gap == 0 { 0 } else { a1.e });
    let steps = r.chain.lifts(net, l1, l2);
    let (wit, own) = cache::hs(net, a1.word, &steps, &a2, &[(keys[0], lo)], &r.chain.epochs).unwrap();
    let own_proof = h.step(&[], &wit, own.word(net), a2.word).object;
    let list: Vec<W> = (lo..a2.e).rev().map(|e| net.fin(&keys[1], e)).collect();
    let (wit, served) = cache::hv(net, a1.word, &steps, &a2, &[list], &r.chain.epochs).unwrap();
    let served_proof = h.step(&[], &wit, served.word(net), a2.word).object;
    let (wit, bound) = cache::bd(net, &served, &[(keys[1], lo, a2.e)]).unwrap();
    let bound_proof = h.step(&[&served_proof], &wit, bound.word(net), a2.word).object;
    let mut cur: (Cache, Rc<P::Object>) = (old, old_proof);
    for (i, (new, proof)) in [(own, own_proof), (bound, bound_proof)].into_iter().enumerate() {
        let (mut entries, fact) = ([Entry::Keep; 8], new.find(&keys[i], lo, a2.e).unwrap());
        entries[i] = if gap == 0 { Entry::Replace(fact) } else { Entry::Extend(fact) };
        let (wit, c) = cache::up(net, &new, &cur.0, false, 0, &entries).unwrap();
        cur = (c.clone(), h.step(&[&proof, &cur.1], &wit, c.word(net), a2.word).object);
    }
    cur
}
/// Two visits to services, each gap + 1 epochs long. One key's segment is extended, and the other's two segments are merged.
/// The wallet derives both promises at anchor 0, binds them, and appends the results to its old facts.
fn joined<P: Prover>(h: &mut Host<P>, r: &mut Run, keys: &[W], old: Cache, old_proof: Rc<P::Object>, gap: u64) -> Held<P> {
    let (net, l1, l, n) = (h.net, r.chain.height_of(&old.a).unwrap(), r.chain.len(), gap + 1);
    let e1 = r.chain.anchors[l1 as usize].e;
    let (e2, e3, own) = (e1 + n, e1 + 2 * n, Store::of(net, &old));
    let values = |k: usize, lo, te| (lo..te).map(|e| net.fin(&keys[k], e)).collect::<Vec<W>>();
    let part = |k, l, lo, te| Part { l, lo, before: join::digest(net, Z, &values(k, l, lo)), values: values(k, lo, te) };
    let segment = |k, lo, te| Fact { lo, te, key: join::digest(net, Z, &values(k, lo, te)), service: true };
    let mut step = |kids: &[&P::Object], x: (Witness, Store)| (h.step(kids, &x.0, x.0.out, x.1.a).object, x.1);
    let mut visit = |parts: [Part; 2], from| {
        r.idle(net, n * net.epoch_len());
        let (steps, a0) = (r.chain.lifts(net, from, r.chain.len()), r.chain.anchors[from as usize].word);
        join::serve(net, a0, &steps, &r.chain.tip(), &parts, &r.chain.epochs).unwrap()
    };
    let first = step(&[], visit([part(0, e1, e1, e2), part(1, e1, e1, e2)], l1));
    let second = step(&[], visit([part(0, e2, e2, e3), part(1, e1, e2, e3)], l + n * net.epoch_len()));
    let page = |l: &[Slot]| std::array::from_fn(|i| l.get(i).copied().unwrap_or(Slot::Drop));
    let slots = page(&[Slot::Unite(segment(0, e1, e2), segment(0, e2, e3)), Slot::Extend(segment(1, e1, e3).word(net))]);
    let both = step(&[&second.0, &first.0], join::join(net, &second.1, &first.1, &slots).unwrap());
    let lane = |k: usize, t, steps, fold, write| DeriveLane { start: Promise::fresh(t, t, keys[k], Z), steps, fold, write };
    let (wit, s, p) = join::derive(net, &own, &[lane(0, e1, n, false, false), lane(0, e2, n, true, true), lane(1, e1, 2 * n, false, true)]);
    let promised = step(&[&old_proof], (wit, s));
    let slots = page(&[Slot::Keep, Slot::Keep, Slot::Take(both.1.leaves[0]), Slot::Take(both.1.leaves[1])]);
    let lifted = step(&[&both.0, &old_proof], join::join(net, &both.1, &own, &slots).unwrap());
    let fact = |k: usize, lo, te| Fact { lo, te, key: keys[k], service: false };
    let bind = |k: usize| Slot::Bind(p[k + 1].premise(net), fact(k, e1, e3).word(net));
    let slots = page(&[Slot::Drop, bind(0), bind(1), Slot::Take(own.leaves[0]), Slot::Take(own.leaves[1])]);
    let bound = step(&[&lifted.0, &promised.0], join::join(net, &lifted.1, &promised.1, &slots).unwrap());
    let append = |k| Slot::Unite(fact(k, 0, e1), fact(k, e1, e3));
    let last = step(&[&bound.0, &bound.0], join::join(net, &bound.1, &bound.1, &page(&[Slot::Drop, Slot::Drop, Slot::Drop, append(0), append(1)])).unwrap());
    let mut facts = vec![None; last.1.leaves.len()];
    (facts[3], facts[4]) = (Some(fact(0, 0, e3)), Some(fact(1, 0, e3)));
    (Cache { a0: last.1.a0, a: last.1.a, facts }, last.0)
}
