//! attacks DIR: thefts and mints, with real proofs without the circuits for wide merges. DIR holds the parts p.ID, and is written
//! to.
use ledger::chain::{Anchor, Block, Chain};
use ledger::net::{tag, Net};
use ledger::stamp::Node;
use ledger::witness::{self as wt, Book, Witness};
use ledger::{num2, word, Rng, W, Z};
use prover::cx::{Cx, Mode};
use prover::node::{Object, Provers};
use ring_proofs::cheat::{force, Cheat, Hint};
use ring_proofs::leaves::{self, Data, Signed};
use shifted_keys::wire::twice_rows;
use twice::relations::{self as rel, Step};
use twice::{body::*, host::*, registry::*, wallet::*, witness as w};

const NARROW: Setting = Setting { wide: false, ..Setting::DESIGN };
const L: u64 = 3;
struct World {
    chain: Chain,
    a: Anchor,
    thief: Wallet,
    victim: Wallet,
    shared: Wallet,
    rng: Rng,
}
fn world(net: &Net, ring: &Ring) -> World {
    let (mut rng, mut chain) = (Rng::seeded(2), Chain::genesis(net));
    let mut w = [Wallet::new(net, ring, 1, 1, 1), Wallet::new(net, ring, 2, 1, 1), Wallet::new(net, ring, 3, 2, 3)];
    let mints =
        w.iter_mut().flat_map(|w| (0..40).map(|_| mint(net, &mut rng, w.addr.pk, &mut w.notes)).collect::<Vec<_>>()).collect();
    chain.push(net, &Block { packs: vec![], mints });
    chain.push_empty(net, 4);
    let [thief, victim, shared] = w;
    World { a: chain.anchors[L as usize], chain, thief, victim, shared, rng }
}
/// Rows from signers that make none of a device's checks.
fn sign(net: &Net, ring: &Ring, w: &Wallet, plan: &Plan, body: &Body) -> Vec<u8> {
    let signers: Vec<_> = plan.rows.iter().map(|r| r.0.map(|s| w.devices[s].signer())).collect();
    twice_rows(&ring.p, &plan.draw, &signers, &HOST, &b32(&body.phi(net))).ok().unwrap().0
}
fn verdict(ok: Option<bool>) -> &'static str {
    match ok {
        None => "no proof",
        Some(false) => "refused",
        Some(true) => "ACCEPTED",
    }
}
/// Whether a transaction is accepted, and a block made from it.
fn accepted(h: &mut Host, w: &World, v: Validator, t: &Tx) -> bool {
    let block = h.merge(&w.chain, &w.a, None, &[t]).map(|x| h.seal(&x));
    let mined = block.is_some_and(|x| h.sys.check(v, &x.bodies, &w.a.word, true, &x.node.object.bytes()));
    assert_eq!(mined, h.sys.check_tx(v, &t.body, &t.rows, &w.a.word, &t.node.object.bytes()));
    mined
}

/// A payment with a transparent output is approved, and then shown with another output.
fn redirected(h: &mut Host, w: &mut World) {
    let (net, ring) = (h.sys.net, h.sys.ring);
    let rq = ledger::bundle::Request { vbal: 50, lane: w.rng.word(), ..w.victim.request(&mut w.rng, 1, w.thief.addr.pk) };
    let plan = w.victim.plan_for(net, ring, &mut w.rng, &rq, &[0]);
    let body = plan.body(net, w.a.e, 3);
    let (v, k) = (h.value(&w.chain, L, &plan, &body).unwrap(), h.link(&plan.links(ring)).unwrap());
    let node = h.attach(&w.chain, &w.a, &w.victim.account.policy, &plan, &body, &v, &k).unwrap();
    let t = Tx { rows: w.victim.approve(net, ring, &plan).unwrap(), body, node };
    let block = h.merge(&w.chain, &w.a, None, &[&t]).map(|x| h.seal(&x)).unwrap();
    for what in ["nothing", "transparent outputs", "memo"] {
        let mut b = t.body.clone();
        match what {
            "memo" => b.base.head.memo[0] = Z,
            "nothing" => (),
            _ => b.base.head.lane = w.rng.word(),
        }
        let both = |v| {
            let tx = h.sys.check_tx(v, &b, &t.rows, &w.a.word, &t.node.object.bytes());
            [tx, h.sys.check(v, &[b.clone()], &w.a.word, true, &block.node.object.bytes())].map(|x| verdict(Some(x))).join(", ")
        };
        let lax = Validator { phi: Some(t.body.phi(net)), ..Validator::SOUND };
        println!(
            "{what} changed after approval, unmerged and in a block: {}; with the sender's sighash: {}",
            both(Validator::SOUND),
            both(lax)
        );
    }
}
/// Group 0 spends the thief's notes and group 1 the victim's, as the head of its own range or as a follower.
fn two_accounts(h: &mut Host, w: &mut World, head: bool) -> Option<Tx> {
    let (net, ring) = (h.sys.net, h.sys.ring);
    let mut rq = w.thief.request(&mut w.rng, 1, w.thief.addr.pk);
    rq.spends.extend(w.thief.notes.drain(..2).map(|n| (n, w.thief.addr)));
    rq.spends.push((w.victim.notes.remove(0), w.victim.addr));
    let mut plan = w.thief.plan_for(net, ring, &mut w.rng, &rq, &[0]);
    let ranges = if head { [(0, 1), (1, 2)] } else { [(0, 2); 2] };
    for (j, g) in plan.base.groups.iter_mut().enumerate() {
        let avk = [&w.thief, &w.victim][j].account.avk;
        g.pos.iter_mut().for_each(|p| p.ak = net.h2(tag::OW, &avk, &p.beta));
        g.gamma = net.h2(tag::RANGE, &g.zeta, &num2(ranges[j].0, ranges[j].1));
        g.link.rk = net.h(tag::RK, &[g.gamma].into_iter().chain(g.pos.iter().map(|p| p.ak)).collect::<Vec<_>>());
        plan.base.head.cells[j] = g.link.cell(net);
    }
    let other = Plan::new(net, ring, &mut w.rng, plan.base.clone(), &[(0, w.victim.devices[0].export(ring))]);
    if head {
        *plan.base.head.memo.last_mut().unwrap() = other.body(net, 0, 3).extra()[0];
    }
    let body = plan.body(net, w.a.e, 3);
    let (mut n, x) = (h.value(&w.chain, L, &plan, &body).unwrap().remove(0), body.words(net));
    let first = h.base.book.sn(net, x[0], x[1]);
    for (j, (who, p)) in [(&w.thief, &plan), (&w.victim, &other)].into_iter().enumerate() {
        let (k, policy) = (h.link(&p.links(ring)).unwrap(), &who.account.policy);
        let seats = p.rows.iter().zip(&k.keys).map(|(r, k)| w::seat(net, policy, r.0, k.0, k.1)).collect();
        let (kid, pick) = (w::kid(&w.a, &h.base.kid(&w.chain, &n, &w.a)?), w::pick(&h.base.book, n.y, n.y)?);
        let mut l = w::link(net, policy, seats, &plan.base, 0, &[[x[0], first][j], x[2]], kid, pick);
        (l.lo, l.hi, l.groups[1 - j].select, l.groups[1].head) = (ranges[j].0, ranges[j].1, false, head);
        let y = if j == 0 { h.base.book.sn(net, first, x[2]) } else { h.base.book.join(net, &x) };
        n = h.step(LINK_STEP, &[&n.object, &k.proof], &Step::Link(l), y, w.a.word)?;
    }
    Some(Tx { rows: sign(net, ring, &w.thief, &plan, &body), body, node: n })
}
/// One member of a two-of-three account signs alone, at these seats.
fn alone(h: &mut Host, w: &mut World, seats: &[usize]) -> Option<Tx> {
    let (net, ring) = (h.sys.net, h.sys.ring);
    let plan = w.shared.plan(net, ring, &mut w.rng, 1, w.thief.addr.pk, seats);
    let body = plan.body(net, w.a.e, 3);
    let (v, k) = (h.value(&w.chain, L, &plan, &body).unwrap(), h.link(&plan.links(ring)).unwrap());
    let node = h.attach(&w.chain, &w.a, &w.shared.account.policy, &plan, &body, &v, &k)?;
    Some(Tx { rows: sign(net, ring, &w.shared, &plan, &body), body, node })
}
fn thefts(dir: &str, net: &Net, ring: &Ring) {
    type Attack = fn(&mut Host, &mut World) -> Option<Tx>;
    let list: [(&str, &'static [&'static str], Attack); 4] = [
        ("a second head", &["headIsGroup0"], |h, w| two_accounts(h, w, true)),
        ("a follower on another account", &["inherits"], |h, w| two_accounts(h, w, false)),
        ("one member on both rows", &["seatsRise"], |h, w| alone(h, w, &[1, 1])),
        ("one member and a dummy", &["quorum"], |h, w| alone(h, w, &[1])),
    ];
    lay_all(dir, net, ring, NARROW);
    let (sys, mut w) = (System::load(dir, net, ring, NARROW), world(net, ring));
    redirected(&mut Host::new(&sys), &mut w);
    for (name, off, attack) in list {
        let setting = Setting { off, ..NARROW };
        lay(dir, net, ring, setting, LINK_STEP);
        let weak = System::load(dir, net, ring, setting);
        let mut line = vec![];
        for (sys, off) in [(&sys, "all checks"), (&weak, off[0])] {
            let h = &mut Host::new(sys);
            let t = attack(h, &mut w);
            let [a, b] = [true, false]
                .map(|zeros| verdict(t.as_ref().map(|t| accepted(h, &w, Validator { zeros, ..Validator::SOUND }, t))));
            line.push(format!("{} {off}: {a}, and without the zeros {b}", if off == "all checks" { "with" } else { "without" }));
        }
        println!("{name}: {}", line.join("; "));
    }
}

/// A forced ring proof with the output `out`.
fn forge(sys: &mut System, id: u64, d: &Data, out: &W) -> Object {
    force(&mut sys.base.proofs, true);
    let p = &sys.base.proofs;
    let mut c = Cx::new(Mode::Witness, &p.frames.spec(id).shape);
    let real = sys.ring.code(id)(&mut c, d);
    let (ports, a) = p.frames.leaf(&mut c, id, &p.key, out);
    c.eqd(&real, &ports.root);
    let table = c.finish(id).0;
    let proof = (0..8).find_map(|i| p.prove(id, table.clone(), None, i).ok()).unwrap();
    force(&mut sys.base.proofs, false);
    Object { proof, ..a }
}
/// A prover that hides each lie in a value on a ring matrix.
struct Crook<'a> {
    sys: &'a System<'a>,
    cheat: Cheat<'a>,
    book: Book,
    a: Anchor,
}
impl Crook<'_> {
    fn kid(&self, n: &Node<Object>) -> wt::Kid {
        wt::Kid { y: n.y, anchor: n.anchor, lift: None }
    }
    fn own(&self, id: u64, kids: &[&Object], step: Step, y: W, anchor: W) -> Option<Node<Object>> {
        let o = self.cheat.step(id, kids, &Own { net: self.sys.net, setting: self.sys.setting, step: &step }).ok()?;
        Some(Node { id: id as usize, y, anchor, object: o.into() })
    }
    fn base(&self, kids: &[&Object], wit: &Witness, y: W) -> Option<Node<Object>> {
        let o = self.cheat.step(wit.id as u64, kids, &self.sys.base.relations.filling(wit)).ok()?;
        Some(Node { id: wit.id, y, anchor: self.a.word, object: o.into() })
    }
    fn rows(&mut self, size: usize, n: &Node<Object>, leaf: &Object, open: Vec<(W, W)>) -> Option<Node<Object>> {
        let (net, facts) = (self.sys.net, rel::Facts { public: leaf.out, open });
        if size == 2 {
            let (y, batch) = (
                self.book.join(net, &[leaf.out; BATCH]),
                rel::Batch { proofs: vec![facts; BATCH], chain: false, keep: vec![false; 64] },
            );
            let mid = self.own(ROWS[2].2, &[leaf; BATCH], Step::Batch(batch), y, Z)?;
            return Some(Node { anchor: Z, ..self.base(&[&mid.object], &Witness::new(19, mid.object.out, vec![]), y)? });
        }
        let (kid, y) = (w::kid(&self.a, &self.kid(n)), self.book.sn(net, n.y, leaf.out));
        self.own(ROWS[size].2, &[&n.object, leaf], Step::Rows(kid, facts), y, self.a.word)
    }
    /// From a node that holds the value fact to a block proof.
    fn finish(
        &mut self,
        who: &Wallet,
        plan: &Plan,
        body: &Body,
        n: &Node<Object>,
        link: &Linked,
        rows: &Object,
    ) -> Option<Object> {
        let (net, x, policy) = (self.sys.net, body.words(self.sys.net), &who.account.policy);
        let seats = plan.rows.iter().zip(&link.keys).map(|(r, k)| w::seat(net, policy, r.0, k.0, k.1)).collect();
        let l =
            w::link(net, policy, seats, &plan.base, 0, &x[..1], w::kid(&self.a, &self.kid(n)), w::pick(&self.book, n.y, x[0])?);
        let y = self.book.join(net, &x);
        let n = self.own(LINK_STEP, &[&n.object, &link.proof], Step::Link(l), y, self.a.word)?;
        let n = self.rows(0, &n, rows, vec![(body.extra()[0], body.phi(net))])?;
        let all = list(net, &mut self.book, &[body.clone()]);
        let kid = self.kid(&n);
        let (wit, y) = wt::mv(net, &mut self.book, &self.a, &kid, &[], &[], &all, &all)?;
        let n = self.base(&[&n.object], &wit, y)?;
        Some((*self.base(&[&n.object], &Witness::new(SEAL as usize, n.object.out, vec![]), y)?.object).clone())
    }
}
fn mints(dir: &str, net: &Net, ring: &Ring, split: bool, typed: bool) {
    let setting = Setting { split, typed, ..NARROW };
    lay_all(dir, net, ring, setting);
    let (mut sys, mut w) = (System::load(dir, net, ring, setting), world(net, ring));
    let prove = |sys: &System, id, d: &Data| leaves::prove(&sys.base.proofs, id, &ring.code(id), d).unwrap();
    let rows = |sys: &System, who, plan, body: &Body| sys.rows(body, &sign(net, ring, who, plan, body), &body.phi(net)).unwrap();
    let data = |s: &[Signed], n: usize| Data::rows(&ring.row, &s.iter().cycle().take(n).collect::<Vec<_>>());
    // a body that pays out a million more than it spends
    let plan = w.thief.plan(net, ring, &mut w.rng, 1, w.thief.addr.pk, &[0]);
    let (honest, a) = (plan.body(net, w.a.e, 3), w.a);
    let mut body = honest.clone();
    body.base.head.vbal += 1_000_000;
    let (d, signed) = (body.words(net)[0], rows(&sys, &w.thief, &plan, &body));
    let (value, link) = {
        let h = &mut Host::new(&sys);
        (h.value(&w.chain, L, &plan, &honest).unwrap().remove(0), h.link(&plan.links(ring)).unwrap())
    };
    let spent = |p: &ledger::bundle::Pos| match &p.act {
        ledger::bundle::Act::Spend { note, .. } => w.chain.path(net, &note.cm(net), L),
        _ => None,
    };
    let paths: Vec<_> = plan.base.groups[0].pos.iter().map(spent).collect();
    let wit = wt::pay(net, &plan.base, &body.base, 0, &a, &paths, &w.chain.epochs).unwrap();
    let pay = Node { id: 5, y: d, anchor: a.word, object: sys.base.forced(&[], &wit).into() };
    let forged = ROWS.map(|r| forge(&mut sys, r.1, &data(&signed, r.0), &d));
    let two = prove(&sys, ROWS[0].1, &data(&signed, 2));
    // the victim's payment, under the thief's shifted keys and a forged link
    let mut stolen = w.victim.plan(net, ring, &mut w.rng, 1, w.thief.addr.pk, &[0]);
    (stolen.draw, stolen.rows) = (plan.draw.clone(), plan.rows.clone());
    *stolen.base.head.memo.last_mut().unwrap() = honest.extra()[0];
    let (taken, mut keys) = (stolen.body(net, a.e, 3), link.keys.clone());
    keys[0].0 = word(&w.victim.devices[0].export(ring).lk(&ring.p));
    let (links, out) = (plan.links(ring), net.h(rel::tag::LINKS, &[keys[0].0, keys[0].1, keys[1].0, keys[1].1]));
    let false_link =
        Linked { keys, proof: forge(&mut sys, LINK, &Data::links(&ring.link, &[&links[0], &links[1]]), &out).into() };
    let true_value = Host::new(&sys).value(&w.chain, L, &stolen, &taken).unwrap().remove(0);
    let thief_rows = prove(&sys, ROWS[0].1, &data(&rows(&sys, &w.thief, &stolen, &taken), 2));

    let mut line = vec![];
    for way in 0..6 {
        let mut c = Crook { sys: &sys, cheat: Cheat::new(&sys.base.proofs), book: Book::default(), a };
        let mut run = || match way {
            0 | 1 => {
                c.cheat.cover(&pay.object, Hint::Glue);
                let mut n = pay.clone();
                if way == 1 {
                    let kids = [c.kid(&value), c.kid(&pay)];
                    let (wit, y) = wt::mg(net, &mut c.book, &a, [&kids[0], &kids[1]], true);
                    n = c.base(&[&value.object, &pay.object], &wit, y)?;
                }
                c.finish(&w.thief, &plan, &body, &n, &link, &two)
            }
            5 => {
                c.cheat.cover(&false_link.proof, Hint::Bits);
                c.finish(&w.victim, &stolen, &taken, &true_value, &false_link, &thief_rows)
            }
            _ => {
                c.cheat.cover(&forged[way - 2], Hint::Bits);
                let n = c.rows(way - 2, &value, &forged[way - 2], vec![(Z, Z); ROWS[way - 2].0 / 2])?;
                c.finish(&w.thief, &plan, &body, &n, &link, &two)
            }
        };
        let (block, b) = (run(), [if way == 5 { taken.clone() } else { body.clone() }]);
        let check =
            |rings| block.as_ref().map(|o| sys.check(Validator { rings, ..Validator::SOUND }, &b, &a.word, true, &o.bytes()));
        assert_ne!(check(true), Some(true));
        line.push(verdict(check(false)));
    }
    println!("split {split}, typed {typed}: mints {}; theft {}", line[..5].join(", "), line[5]);
}
fn main() {
    let (dir, net) = (std::env::args().nth(1).expect("usage: attacks DIR"), Net::test());
    let ring = Ring::new(&net);
    thefts(&dir, &net, &ring);
    println!("Against a validator that does not evaluate the ring matrices. Mints: a false value proof moved onto a ring matrix in the");
    println!(
        "linking step, or in mg; a forged proof of 2, 4 or 32 rows whose output is a value fact. Theft: a forged link proof."
    );
    println!("The sound validator refuses every block proof.");
    for (split, typed) in [(false, false), (true, false), (false, true), (true, true)] {
        mints(&dir, &net, &ring, split, typed);
    }
}
