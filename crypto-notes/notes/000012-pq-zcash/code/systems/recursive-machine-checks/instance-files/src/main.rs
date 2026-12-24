//! instance-files DIR SIZE NODE OUT: makes a chain with real proofs on the circuits in DIR, with Lean's validator NODE as the miner,
//! and writes all that the provers held. SIZE is 1 for one spend of an old note, and 2 for a chain that uses all sixteen circuits.
//! For step N, OUT/o.N has the id, the rank, the root, the key of the trees and the object, OUT/t.N the table, OUT/z.N the zone and
//! the mask, OUT/s.N the salts, and OUT/i.N the table of the inner proof that the step verifies. OUT/notes has the wallets' notes.
//! The wallets' keys and notes come from fixed seeds.
use circuits::host::{setting, System};
use circuits::{lean::Node, variant};
use ledger::bundle::{Note, Plan, Request};
use ledger::cache::{self, Entry};
use ledger::{chain::Chain, keys::HostKey, scenario::*, stamp, witness::Witness, Rng, W};
use prover::{block::*, hash::*, matrix::Table, node::*, prove::*, wide::triple};
use std::cell::RefCell;

struct Recording<'a> {
    system: &'a System,
    formats: [inner::Format; 2],
    out: String,
    steps: usize,
    /// table, zone with mask, salts
    held: RefCell<[Vec<u64>; 3]>,
}
impl Provers for Recording<'_> {
    fn key(&self) -> W {
        self.system.proofs.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        self.system.proofs.oracle()
    }
    fn checker(&self) -> Box<dyn Oracle + '_> {
        self.system.proofs.checker()
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        let (sh, mut t, mut o) = (&self.system.proofs.frames.spec(id).shape, table.clone(), vec![]);
        if sh.wide() {
            for u in sh.zb()..sh.cap() {
                let mut z = [&vec![0; t.off][..], &t.block(u)[..sh.words() - t.off]].concat();
                z.resize(256, 0);
                triple::fill(&mut z);
                o.extend(&z[..sh.words()]);
            }
        } else {
            let (st, mut scratch) = (t.stride, vec![0; 1 << 14]);
            t.w[sh.zb() * st..].chunks_mut(16 * st).for_each(|w| trace16(w, st, &mut scratch[..2 * 16 * RW]));
            (sh.zb()..sh.cap()).for_each(|u| o.extend(&t.block(u)[..sh.words()]));
        }
        let zone = coins.iter().flat_map(|c| c.zone.iter().copied().chain(c.g.iter().flat_map(|e| e.0))).collect();
        let salts = coins.iter().flat_map(|c| (0..(sh.lv[0].t as u64) << sh.lv[0].d).flat_map(|x| c.salts.at(x))).collect();
        *self.held.borrow_mut() = [o, zone, salts];
        self.system.proofs.prove(id, table, coins, attempt)
    }
}
impl stamp::Prover for Recording<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let (p, strings) = (&self.system.proofs, Strings::new(&[0; 4], None, [0; 4]));
        let filling = self.system.relations.filling(wit);
        let o = p.frames.step(self, wit.id as u64, children, &filling, &strings, None).expect("an honest step");
        let write = |x: &str, w: &[u64]| std::fs::write(format!("{}/{x}.{}", self.out, self.steps), bytes_of(w)).unwrap();
        let km = keys(proof_word(p.frames.spec(o.id).shape.tag, o.rank), &p.key)[0];
        let classes: Vec<u64> = (0..32).flat_map(|h| kx(&km, h)).collect();
        write("o", &[&[o.id, o.rank][..], &o.out, &classes, &o.acc, &o.proof].concat());
        ["t", "z", "s"].iter().zip(self.held.borrow().iter()).for_each(|(x, w)| write(x, w));
        if let Some(x) = &wit.inner {
            let f = &self.formats[x.service as usize];
            let mut t = inner::Table::new(f, x.hist);
            for (j, reads) in x.reads.iter().enumerate() {
                if x.service {
                    t.service_run(f, j, &x.words[j], reads);
                } else {
                    t.key_run(f, j, x.ports[j].1, reads);
                }
            }
            write("i", &[&[f.words() as u64][..], &t.words].concat());
        }
        self.steps += 1;
        o
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (net, frames) = setting(&a[1]);
    let (system, mut node, all) = (System::load(&net, &a[1], frames), Node::start(&a[3], &a[1]), a[2] == "2");
    let formats = variant::formats(variant::of_dir(&a[1]), net.chid);
    let rec = Recording { system: &system, formats, out: a[4].clone(), steps: 0, held: RefCell::default() };
    let (net, mut rng) = (&net, Rng::seeded(1));
    let h = &mut stamp::Host::new(net, rec);
    let mut r = Run { chain: Chain::genesis(net), blocks: vec![], objects: vec![], lane: &mut node };
    let (mut alice, mut bob, mut carol) = (Wallet::single(net, 1), Wallet::single(net, 2), Wallet::shared(net, 3, 4, 5));
    r.mine(net, vec![], None);
    r.fund(net, &mut rng, &mut carol, 1);
    r.fund(net, &mut rng, &mut alice, 7);
    let mut named: Vec<(usize, Note)> = alice.notes.iter().map(|n| (0, *n)).chain(carol.notes.iter().map(|n| (2, *n))).collect();
    let to = [bob.addr.pk];
    if all {
        // a shielding, and a merge of a single account's payment with a shared account's
        r.idle(net, 104 - r.chain.len());
        let (l, (lane, coin, v), once) = (r.chain.len(), r.lane.deposit(), HostKey::new(net, &rng.word()));
        let outputs = vec![(to[0], v - 10, rng.word())];
        let rq = Request { outputs, vbal: -(v as i64), cap: 10, change: to[0], till: l + 56, coin, lane, fill: true, ..Default::default() };
        let (plan, tip) = (Plan::new(net, &once.account, &rq, rng.word()).unwrap(), r.chain.tip());
        let body = plan.body(net, tip.e, 3);
        let value = h.prove_value(&plan, &body, &tip, &|_| None, &[], None).unwrap();
        let s = h.release(&r.chain, &tip, &once.account, &plan, &body, &value, &[once.sign(h.message(&plan))]).unwrap();
        r.mine_fresh(h, &s);
        bob.receive(&plan, &body);
        let l = r.chain.len();
        let plans = [alice.plan(net, &mut rng, 1, &to, 700, l + 56), carol.plan(net, &mut rng, 1, &to, 50, l + 56)];
        let s = [alice.pay(h, &r.chain, &plans[0], l - 2, None), carol.pay(h, &r.chain, &plans[1], l, None)];
        let two = h.merge(&r.chain, &r.chain.tip(), &s[0], &s[1]).unwrap();
        r.mine_stamp(h, &two);
        plans.iter().zip(&s).for_each(|(p, s)| bob.receive(p, &s.bodies[0]));
    }
    // one epoch later, a spend that reads history
    r.idle(net, net.epoch_len() + net.lag + 8 - r.chain.len());
    let l = r.chain.len();
    let plan = alice.plan(net, &mut rng, 2, &to, 10, l + 56);
    let s = alice.pay(h, &r.chain, &plan, l - 3, None);
    r.mine_fresh(h, &s);
    bob.receive(&plan, &s.bodies[0]);
    if all {
        // a spend from a cache, with one fact from the wallet and one from a service
        let (l, tip) = (r.chain.len(), r.chain.tip());
        let keys: Vec<W> = alice.notes[..2].iter().map(|n| n.ka(net, &alice.addr)).collect();
        let (wit, own) = cache::hs(net, tip.word, &[], &tip, &[(keys[0], 0)], &r.chain.epochs).unwrap();
        let own_proof = h.step(&[], &wit, own.word(net), tip.word).object;
        let list: Vec<W> = (0..tip.e).rev().map(|e| net.fin(&keys[1], e)).collect();
        let (wit, served) = cache::hv(net, tip.word, &[], &tip, &[list], &r.chain.epochs).unwrap();
        let served_proof = h.step(&[], &wit, served.word(net), tip.word).object;
        let (wit, bound) = cache::bd(net, &served, &[(keys[1], 0, tip.e)]).unwrap();
        let bound_proof = h.step(&[&served_proof], &wit, bound.word(net), tip.word).object;
        let mut entries = [Entry::Keep; 8];
        entries[1] = Entry::Replace(bound.find(&keys[1], 0, tip.e).unwrap());
        let (wit, both) = cache::up(net, &bound, &own, false, 0, &entries).unwrap();
        let both_proof = h.step(&[&bound_proof, &own_proof], &wit, both.word(net), tip.word).object;
        r.idle(net, 3);
        let plan = alice.plan(net, &mut rng, 2, &to, 10, l + 56);
        let s = alice.pay(h, &r.chain, &plan, l + 2, Some((&both, &both_proof)));
        r.mine_fresh(h, &s);
        // two payments through the wide circuits, one of them offered twice
        let l = r.chain.len();
        let plans: Vec<_> = (0..2).map(|_| alice.plan(net, &mut rng, 1, &to, 10, l + 56)).collect();
        let stamps: Vec<_> = plans.iter().map(|p| alice.pay(h, &r.chain, p, l, None)).collect();
        r.idle(net, 1);
        let merged = h.merge_wide(&r.chain, &r.chain.tip(), &[&stamps[0], &stamps[1], &stamps[0]]).unwrap();
        r.mine_fresh(h, &merged);
    }
    named.extend(bob.notes.iter().map(|n| (1, *n)));
    let mut o = vec![named.len() as u64];
    for (i, n) in named {
        let w = [&alice, &bob, &carol][i];
        let p = &w.account.policy;
        o.extend([w.account.avk, w.addr.beta, w.addr.nk, w.account.hk(net), n.pk, n.psi, n.rcm, p.hv].concat());
        o.extend([n.v, p.t, p.seats.len() as u64]);
        p.seats.iter().for_each(|s| o.extend([s.0, s.1].concat()));
    }
    std::fs::write(format!("{}/notes", a[4]), bytes_of(&o)).unwrap();
    let count = |id| h.steps.iter().filter(|x| **x as u64 == id).count();
    let by_id: Vec<String> = system.proofs.frames.specs.iter().map(|s| format!("{} {}", s.name, count(s.id))).collect();
    println!("{} blocks, {} block proofs, {} steps: {}", r.blocks.len(), r.objects.len(), h.steps.len(), by_id.join(", "));
}
