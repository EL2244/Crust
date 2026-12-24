//! tables DIR [WIDE]: tests tables, without proofs, on the rows of the circuit files that read a word of the relations.
//! First come the steps of the ledger's scenario, and then witnesses that break one check and agree with all the hashes.
use circuits::host::{setting, Relations};
use ledger::bundle::{Act, Body, Note, Plan, Request};
use ledger::cache::{self, Cache, Entry, Fact, PAGES};
use ledger::chain::Anchor;
use ledger::fixture::Fixture;
use ledger::keys::{Account, Approval, HostKey};
use ledger::net::{tag, Net, MAX};
use ledger::stamp::Lifts;
use ledger::witness::{self as wt, Auth, Book, Check, Count, Kid, Vars, Witness};
use ledger::{num, num2, scenario, signer, stamp, W, Z};
use prover::matrix::Circuit;
use prover::node::{Blank, Frames, Inputs, Object};
use std::collections::{HashMap, HashSet};

struct Dry(Relations, Frames, HashMap<u64, Circuit>, HashMap<u64, usize>);
impl Dry {
    /// The object, and with test the number of rows that fail and of rows tested.
    fn table(&self, children: &[&Object], wit: &Witness, test: bool) -> (Object, [usize; 2]) {
        let (id, mut set) = (wit.id as u64, HashSet::new());
        let coins = vec![7; self.1.dims(self.1.spec(id).iota).coins()];
        let inp = Inputs { key: [1; 4], children, root: wit.out, trapdoor: None, coins: &coins };
        let (mut cx, _, o) = self.1.witness(id, &inp, &mut Blank);
        _ = self.0.filling(wit).fill_seen(&mut cx, &mut |c| _ = set.insert(c));
        let (t, c, mut mine) = (cx.finish(id).0, &self.2[&id], HashSet::new());
        if !test {
            return (o, [0; 2]);
        }
        let lane = |s: usize| [0, 0, 0, 3].get(s).copied().unwrap_or(8);
        (0..32).for_each(|s| c.entries(s, |r, col, _| _ = set.contains(&col) && mine.insert((lane(s), r))));
        (o, [c.failures(&t).into_iter().filter(|x| mine.contains(x)).count(), mine.len()])
    }
}
impl stamp::Prover for Dry {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        let seen = self.3.entry(wit.id as u64).or_default();
        *seen += 1;
        let test = *seen <= 4;
        let (o, [bad, rows]) = self.table(children, wit, test);
        if test {
            println!("{}: {bad} of {rows} rows fail", self.1.spec(o.id).name);
        }
        o
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}

fn note(p: &mut Plan, i: usize) -> &mut Note {
    let (Act::Spend { note, .. } | Act::Output { note, .. }) = &mut p.groups[0].pos[i].act else { panic!("an action") };
    note
}
/// Gives the plan another source of nonces.
fn source(net: &Net, p: &mut Plan, rho: W) {
    p.groups[0].link.rho = rho;
    for x in &mut p.groups[0].pos {
        if let Act::Output { note, s } = &mut x.act {
            note.psi = net.h2(tag::PAD, &rho, s);
        }
    }
}
fn no_ground(p: &mut Plan) {
    if let Act::Spend { ground, .. } = &mut p.groups[0].pos[0].act {
        *ground = false;
    }
}
fn app(w: &mut Witness) -> &mut Vars {
    &mut w.parts.iter_mut().find(|p| p.0 == "app").unwrap().1
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (net, frames) = setting(&a[1]);
    let net = &net;
    let r = Relations::load(net, &a[1], &frames.specs.iter().map(|s| s.id).collect::<Vec<_>>());
    let c = frames.specs.iter().map(|s| (s.id, Circuit::load(&s.shape, &format!("{}/c.{}", a[1], s.id)).unwrap())).collect();
    let (mut h, mut lane) = (stamp::Host::new(net, Dry(r, frames, c, HashMap::new())), scenario::ToyLane(ledger::Rng::seeded(2)));
    scenario::run(&mut h, &mut lane, a.get(2).map_or(70, |x| x.parse().unwrap()), 2);
    let dry = &h.prover;
    let report =
        |name: &str, children: &[&Object], wit: &Witness| println!("{name}: {} rows fail", dry.table(children, wit, true).1[0]);

    // V: two notes of 1,000 from epoch 0 are spent in epoch 2, into outputs of 1,200 and 790, with a cap of 10 and a fee of 3.
    let mut f = Fixture::new(net, 1, 2, 100);
    let (p, at) = (f.payments(net).remove(0), f.anchor);
    type Change = (&'static str, fn(&Net, &mut Plan), fn(&mut Body));
    let changes: [Change; 20] = [
        ("V, honest", |_, _| (), |_| ()),
        ("[cell] an output raised", |_, p| note(p, 2).v += 1, |_| ()),
        ("[cell] vbal raised", |_, p| p.head.vbal += 1, |_| ()),
        ("[rng] an output below 0", |_, p| (note(p, 2).v, note(p, 3).v) = (1991, u64::MAX), |_| ()),
        ("[wmax] a fee note below 0", |_, p| (note(p, 2).v, p.fee.w) = (1211, u64::MAX), |_| ()),
        ("[wmax] a fee note above MAX", |_, p| (p.head.vbal, p.fee.w) = (9 - MAX as i64, MAX + 1), |_| ()),
        ("[capw] a cap above the fee note", |_, p| p.fee.cap += 1, |_| ()),
        ("[fee] a fee above the cap", |_, p| p.fee.cap = 2, |_| ()),
        ("[x1] an epoch above the bound", |_, p| p.groups[0].link.e_max = 1, |_| ()),
        ("[xe] another epoch than the anchor's", |_, _| (), |b| b.x = 1),
        ("[cell] no ground, and nothing owed", |_, p| no_ground(p), |_| ()),
        ("[newOk] no ground, and a debt left", |_, p| (_, p.groups[0].link.owed) = (no_ground(p), true), |_| ()),
        ("[rho] a free source of nonces", |n, p| source(n, p, num(1)), |_| ()),
        (
            "[clr] a ground that is not spent",
            |n, p| (p.ground, _) = (num(1), source(n, p, n.h2(tag::RHO, &p.tau.clone(), &num(1)))),
            |_| (),
        ),
        (
            "[hasU] the ground 0, without an id",
            |n, p| (p.ground, p.by_u, _, _) = (Z, true, no_ground(p), source(n, p, n.h2(tag::RHO, &p.tau.clone(), &Z))),
            |_| (),
        ),
        ("[clrU] a ground that is not the id's", |_, p| (p.head.coin, p.by_u) = (num(1), true), |_| ()),
        ("[cmF] another change", |_, _| (), |b| b.cm_chg[0] ^= 1),
        ("[g0] another nullifier", |_, _| (), |b| b.pairs[0].0[0] ^= 1),
        ("[g1] another pad", |_, _| (), |b| b.pairs[2].1[0] ^= 1),
        ("[path] a note that is no leaf", |_, p| (note(p, 0).v, note(p, 2).v) = (1001, 1201), |_| ()),
    ];
    let paths = [Some(p.paths[0].1.clone()), Some(p.paths[1].1.clone()), None, None];
    for (name, plan_change, body_change) in changes {
        let mut plan = p.plan.clone();
        plan_change(net, &mut plan);
        plan.rehash(net);
        let mut body = plan.body(net, at.e, 3);
        body_change(&mut body);
        report(name, &[], &wt::pay(net, &plan, &body, 0, &at, &paths, &f.epochs).unwrap());
    }

    // S: three keys, and a bundle of two groups.
    let keys = [1, 2, 3].map(|i| HostKey::new(net, &num(i)));
    let account = |t, n: usize| Account::new(net, t, keys[..n].iter().map(|k| k.account.policy.seats[0]).collect(), Z);
    let signed = |seat: usize, msg| Approval { seat, ..keys[seat].sign(msg) };
    let child = dry.table(&[], &wt::pay(net, &p.plan, &p.body, 0, &at, &paths, &f.epochs).unwrap(), false).0;
    let rq = Request { outputs: vec![(Z, 0, Z); 8], coin: num(1), ..Default::default() };
    let plan = |a: &Account| Plan::new(net, a, &rq, Z).unwrap();
    let message = |p: &Plan, hi| net.h2(tag::MSG, &p.head.txid(net), &num2(0, hi));
    // rl on the plan of owner, under the terms of acct, after the count from
    let rl = |name: &str,
              owner: &Account,
              acct: &Account,
              from: Option<Count>,
              check: Option<(usize, u64)>,
              change: &dyn Fn(&mut Witness)| {
        let (q, mut book) = (plan(owner), Book::default());
        let (seat, hi) = check.unwrap_or((0, 2));
        let (leaves, approval) = ([num(5), num(6)], signed(seat, message(&q, hi)));
        let u = book.join(net, &leaves);
        let y = from.map_or(u, |c| book.sn(net, u, c.word(net)));
        let auths = [0, 1].map(|k| Auth { numbers: [k as u64, 0, hi], ..Auth::new(net, &q, k) });
        let check = Check { active: check.is_some(), policy: &acct.policy, approval: &approval };
        let kid = Kid { y, anchor: at.word, lift: None };
        let mut wit = wt::rl(net, &mut book, &at, &kid, from, &acct.policy, check, &leaves, &auths).unwrap().0;
        change(&mut wit);
        report(name, &[&Object { out: net.item(&y, &at.word), ..child.clone() }], &wit);
    };
    let (none, one, two) = (account(0, 1), account(1, 3), account(2, 3));
    let count = |a: &Account, used, hi| Some(Count { need: 1, used, msg: message(&plan(a), hi), avk: a.avk });
    let s = net.lg_e + 43; // where the count starts among the variables of rl
    rl("S, honest", &one, &one, None, Some((1, 2)), &|_| ());
    rl("S, honest, second of two signers", &two, &two, count(&two, 1, 2), Some((1, 2)), &|_| ());
    rl("a threshold of 0", &none, &none, None, None, &|_| ());
    rl("[sHi] a signature on the first group only", &one, &one, None, Some((1, 1)), &|_| ());
    rl("[sOpen] another account's signature", &two, &one, None, Some((1, 2)), &|_| ());
    rl("[57] a lower threshold", &two, &one, None, Some((1, 2)), &|w| app(w).w[s + 5] = two.avk);
    rl("a count that starts below the threshold", &two, &one, None, Some((1, 2)), &|w| {
        (app(w).w[s + 5], app(w).n[s + 2]) = (two.avk, 2)
    });
    rl("[58] a key outside the account", &account(1, 1), &one, None, Some((1, 2)), &|w| {
        let own = account(1, 1);
        (app(w).w[s + 5], app(w).w[s + 6]) = (own.avk, own.policy.root(net))
    });
    rl("one seat twice", &two, &two, count(&two, 2, 2), Some((1, 2)), &|_| ());
    rl("one seat twice, shown as free", &two, &two, count(&two, 2, 2), Some((1, 2)), &|w| app(w).b[s + 17] = false);
    rl("a count for another message", &two, &two, count(&two, 1, 3), Some((1, 2)), &|_| ());
    for (rule, name) in
        ["wrong test bits", "a wrong counter word in the digest", "wrong counter words in the layers"].into_iter().enumerate()
    {
        let vars = signer::Set::new(&net.chid).malformed_vars(&num(2), &message(&plan(&one), 2), rule);
        rl(&format!("a signature with {name}"), &one, &one, None, Some((1, 2)), &|w| w.sigs[0] = vars.clone());
    }
    for (name, seats) in [("null, honest", [0, 1]), ("null, one seat twice", [1, 1])] {
        let approvals = seats.map(|i| signed(i, Z));
        let check = |i: usize| Check { active: true, policy: &two.policy, approval: &approvals[i] };
        report(name, &[], &wt::null(net, Z, &two.policy, [check(0), check(1)], true).0);
    }

    // Anchors, and caches with one fact at place 0.
    let mg = |name: &str, a: &Anchor, lift, zero| {
        let kid = Kid { y: num(5), anchor: at.word, lift };
        let mut wit = wt::mg(net, &mut Book::default(), a, [&kid, &kid], true).0;
        [6, net.lg_e + 10].into_iter().for_each(|i| app(&mut wit).b(i, zero));
        let c = Object { out: net.item(&kid.y, &kid.anchor), ..child.clone() };
        report(name, &[&c, &c], &wit);
    };
    mg("mg, honest", &f.later, f.lift(net, &at.word, &f.later.word), false);
    mg("another anchor, without a lift", &f.later, None, false);
    mg("another anchor, shown as 0", &f.later, None, true);
    mg(
        "a lift to an anchor that does not open",
        &Anchor { word: num(1), ..f.later },
        f.lift(net, &at.word, &f.later.word),
        false,
    );
    let started = dry.table(&[], &cache::hs(net, at.word, &[], &at, &[], &f.epochs).unwrap().0, false).0;
    let object = |out| Object { out, ..started.clone() };
    let cache = |a0, a, lo, te, key| {
        let mut facts = vec![None; 8 * PAGES];
        facts[0] = Some(Fact { lo, te, key, service: false });
        Cache { a0, a, facts }
    };
    let leaves = |c: &Cache| c.facts.iter().map(|x| x.map_or(Z, |x| x.word(net))).collect::<Vec<W>>();
    // up is filled for the new fact (2, 5), and then shown the old anchor and the new fact's first epoch.
    let up = |name: &str, old_anchor: W, lo: u64| {
        let (old, new) = (cache(Z, num(7), 0, 2, num(9)), cache(num(7), num(8), 2, 5, num(9)));
        let mut entries = [Entry::Keep; 8];
        entries[0] = Entry::Extend(new.facts[0].unwrap());
        let mut wit = cache::up(net, &new, &old, false, 0, &entries).unwrap().0;
        let (old, new, g) = (Cache { a: old_anchor, ..old }, cache(num(7), num(8), lo, 5, num(9)), &mut wit.parts[0].1);
        (g.w[3], g.w[5], g.n[22]) = (net.root(tag::PAGE, 8, &leaves(&new)), old.a, lo);
        report(name, &[&object(new.word(net)), &object(old.word(net))], &wit);
    };
    up("up, honest", num(7), 1);
    up("a fact extended over a gap", num(7), 3);
    up("an old cache at an unrelated anchor", num(6), 2);
    // val for one note from epoch 0, shown a fact for the epochs lo to te - 1.
    let Act::Spend { note: spent, addr, .. } = p.plan.groups[0].pos[0].act else { panic!("a spend") };
    let rq = Request { spends: vec![(spent, addr)], cap: 10, fill: true, ..Default::default() };
    let q = Plan::new(net, &f.wallet.account, &rq, Z).unwrap();
    let val = |name: &str, a: W, lo, te, key: W| {
        let (body, paths) = (q.body(net, at.e, 3), [paths[0].clone(), None, None, None]);
        let mut wit = cache::val(net, &q, &body, 0, &at, &paths, &cache(Z, at.word, 0, 2, spent.ka(net, &addr)), None).unwrap();
        let (c, g) = (cache(Z, a, lo, te, key), &mut wit.parts[0].1);
        (g.w[5], g.w[6], g.n[13], g.n[14]) = (a, net.root(tag::PAGE, 8, &leaves(&c)), lo, te);
        report(name, &[&object(c.word(net))], &wit);
    };
    let key = spent.ka(net, &addr);
    val("val, honest", at.word, 0, 2, key);
    val("a fact that starts late", at.word, 1, 2, key);
    val("a fact that ends early", at.word, 0, 1, key);
    val("a fact for another key", at.word, 0, 2, num(1));
    val("a cache at another anchor", num(1), 0, 2, key);
}
