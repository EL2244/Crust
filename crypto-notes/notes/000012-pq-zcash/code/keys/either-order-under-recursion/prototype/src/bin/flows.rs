//! flows DIR: runs every flow on a chain with real proofs, and prints its proofs, its bytes and the validator's verdict.
use ledger::chain::{Block, Chain, Pack};
use ledger::{net::Net, Rng};
use twice::{host::*, registry::*, wallet::*};

fn names(h: &mut Host) -> String {
    let steps = std::mem::take(&mut h.base.steps);
    let l: Vec<_> = steps.iter().map(|i| h.sys.base.proofs.frames.spec(*i as u64).name).collect();
    format!("{} proofs ({})", l.len(), l.join(" "))
}
fn tx(h: &mut Host, what: &str, t: &Tx) {
    let e = t.node.object.bytes();
    let ok = h.sys.check_tx(Validator::SOUND, &t.body, &t.rows, &t.node.anchor, &e);
    println!("{what}: {}, {} + {} bytes, accepted {ok}", names(h), e.len(), t.rows.len());
}
fn agg(h: &mut Host, what: &str, x: &Aggregate, block: bool) {
    let e = x.node.object.bytes();
    let ok = h.sys.check(Validator::SOUND, &x.bodies, &x.node.anchor, block, &e);
    println!("{what}: {}, {} bytes, accepted {ok}", names(h), e.len());
}
fn mine(h: &mut Host, c: &mut Chain, what: &str, x: &Aggregate) {
    let x = h.seal(x);
    agg(h, what, &x, true);
    let bodies = x.bodies.iter().map(|b| b.base.clone()).collect();
    let b = Block { packs: vec![Pack { bodies, anchor: c.height_of(&x.node.anchor).unwrap(), evidence: vec![] }], mints: vec![] };
    c.check(h.sys.net, &b).expect("the ledger's other rules");
    c.push(h.sys.net, &b);
}
fn main() {
    let (dir, net, mut rng) = (std::env::args().nth(1).expect("usage: flows DIR"), &Net::test(), Rng::seeded(1));
    let ring = &Ring::new(net);
    let sys = System::load(&dir, net, ring, Setting::DESIGN);
    let h = &mut Host::new(&sys);
    let (mut one, mut two) = (Wallet::new(net, ring, 1, 1, 1), Wallet::new(net, ring, 2, 2, 3));
    let mut c = Chain::genesis(net);
    let mut mints: Vec<_> = (0..400).map(|_| mint(net, &mut rng, one.addr.pk, &mut one.notes)).collect();
    mints.extend((0..20).map(|_| mint(net, &mut rng, two.addr.pk, &mut two.notes)));
    c.push(net, &Block { packs: vec![], mints });
    c.push_empty(net, 4);
    let (l, to) = (3, two.addr.pk);
    let (a, tip) = (c.anchors[l as usize], c.tip());
    let spare = one.plan(net, ring, &mut rng, 1, to, &[]);
    h.spare = h.link(&spare.links(ring));
    names(h);

    let mut txs = vec![];
    for (w, seats) in [(&mut one, &[0][..]), (&mut two, &[0, 2])] {
        for order in ["VLA", "VAL", "LVA", "LAV", "AVL", "ALV"] {
            let plan = w.plan(net, ring, &mut rng, 1, to, seats);
            let body = plan.body(net, a.e, 3);
            let (mut v, mut k, mut rows, mut node, mut after) = (None, None, None, None, 0);
            for x in order.chars() {
                match x {
                    'V' => v = h.value(&c, l, &plan, &body),
                    'L' => k = h.link(&plan.links(ring)),
                    _ => (rows, after) = (w.approve(net, ring, &plan), h.base.steps.len()),
                }
                if let (Some(v), Some(k), None) = (&v, &k, &node) {
                    node = h.attach(&c, &a, &w.account.policy, &plan, &body, v, k);
                }
            }
            let after = h.base.steps.len() - after;
            txs.push(Tx { body, rows: rows.unwrap(), node: node.unwrap() });
            tx(h, &format!("{} of {}, order {order}, {after} after approval", seats.len(), w.devices.len()), txs.last().unwrap());
        }
    }
    let mut pay = |h: &mut Host, groups| {
        let plan = one.plan(net, ring, &mut rng, groups, to, &[0]);
        let body = plan.body(net, a.e, 3);
        let (v, k) = (h.value(&c, l, &plan, &body).unwrap(), h.link(&plan.links(ring)).unwrap());
        let node = h.attach(&c, &a, &one.account.policy, &plan, &body, &v, &k).unwrap();
        (Tx { rows: one.approve(net, ring, &plan).unwrap(), body, node }, plan, k)
    };
    for groups in [2, 3, 16, 18] {
        txs.push(pay(h, groups).0);
        tx(h, &format!("{groups} groups"), txs.last().unwrap());
    }
    let (t, mut plan, k) = pay(h, 1);
    names(h);
    let policy = Wallet::new(net, ring, 1, 1, 1);
    let lifted = h.lift(&c, &tip, &t).unwrap();
    tx(h, "lift", &lifted);
    for kept in [false, true] {
        let body = plan.body(net, a.e, 4 + kept as u64);
        let v = h.value(&c, l, &plan, &body).unwrap();
        let k = if kept { k.clone() } else { h.link(&plan.links(ring)).unwrap() };
        let node = h.attach(&c, &a, &policy.account.policy, &plan, &body, &v, &k).unwrap();
        let what = if kept { "fee bump, link proof kept" } else { "fee bump from the plan" };
        tx(h, what, &Tx { body, node, rows: t.rows.clone() });
    }
    plan.base.head.memo[0][0] ^= 1;
    let body = plan.body(net, a.e, 3);
    tx(h, "new memo, old rows", &Tx { body: body.clone(), ..t.clone() });
    let t = Tx { body, rows: policy.approve(net, ring, &plan).unwrap(), ..t };
    tx(h, "new memo, new rows", &t);

    let x = h.merge(&c, &tip, None, &[&txs[0], &txs[6]]).unwrap();
    agg(h, "merge of two", &x, false);
    let y = h.merge(&c, &tip, Some(&x), &[&txs[12]]).unwrap();
    agg(h, "one more", &y, false);
    let z = h.merge(&c, &tip, Some(&y), &[&txs[1], &txs[15]]).unwrap();
    agg(h, "two more", &z, false);
    let cut = h.cut(&c, &tip, &z, |b| *b == txs[12].body).unwrap();
    agg(h, "cut to one", &cut, false);
    let back = h.pass(&c, &tip, &cut.node, txs[12].node.y, &h.spare.clone().unwrap()).unwrap();
    tx(h, "unmerged again", &Tx { node: back, ..txs[12].clone() });
    let u = h.join(&c, &tip, &cut, &x).unwrap();
    agg(h, "two aggregates", &u, false);
    let u = h.cut(&c, &tip, &u, |_| true).unwrap();
    let mut many: Vec<Tx> = (0..170).map(|_| pay(h, 1).0).collect();
    names(h);
    let first = h.merge(&c, &tip, None, &[&t]).unwrap();
    let mut chain = c;
    mine(h, &mut chain, "one payment into a block", &first);
    mine(h, &mut chain, "an aggregate sealed", &u);
    for n in [20, 64, 86] {
        let part: Vec<Tx> = many.drain(..n).collect();
        let x = h.merge_wide(&chain, &tip, &part.iter().collect::<Vec<_>>()).unwrap();
        mine(h, &mut chain, &format!("{n} payments into a block"), &x);
    }
}
