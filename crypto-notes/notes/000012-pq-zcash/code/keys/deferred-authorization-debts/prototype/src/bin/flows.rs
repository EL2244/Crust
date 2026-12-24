//! flows DIR debts|alone [ideal]: runs every flow, and prints its steps, its bytes and the verdict of Check.
use debts::{device::*, host::*, provers::*, registry::*, world::*};
use ledger::{net::Net, Rng};

fn show<P: Proofs>(h: &mut Host<P>, what: &str, f: &Form<P>, block: bool) {
    let (specs, steps) = (specs(Some(h.ring)), std::mem::take(&mut h.base.steps));
    let names: Vec<_> = steps.iter().map(|i| specs.iter().find(|s| s.id == *i as u64).unwrap().name).collect();
    let bytes = (h.base.prover.bytes(&f.node.object).len(), f.row.as_ref().map_or(0, |r| r.bytes.len()));
    println!(
        "{what}: {} proofs ({}), {} + {} bytes, accepted {}",
        names.len(),
        names.join(" "),
        bytes.0,
        bytes.1,
        h.check(f, block)
    );
}
fn run<P: Proofs>(h: &mut Host<P>) {
    let (net, ring, mut rng) = (h.net, h.ring, Rng::seeded(1));
    let w = |seed, t, kinds: &[bool]| Wallet::new(net, ring, seed, t, kinds);
    let (mut hid, mut sole, mut three, mut five) =
        (w(1, 1, &[false]), w(2, 1, &[true]), w(3, 2, &[true, true, false]), w(4, 4, &[false; 5]));
    let c = chain(net, &mut rng, &mut [&mut hid, &mut sole, &mut three, &mut five], 24);
    let (a, tip, to) = (c.anchors[3], c.tip(), hid.addr.pk);
    let mut forms = vec![];
    for groups in [1, 2, 3] {
        let plan = hid.plan(net, &mut rng, groups, to);
        let body = plan.body(net, a.e, 3);
        let (v, s) = (h.value(&c, &a, &plan, &body), hid.approve(net, ring, 0, &plan));
        forms.push(h.release(&c, &a, &hid.account, &plan, &body, &v, &[s.clone()]));
        show(h, &format!("hidden signer, {groups} groups"), &forms[groups - 1], false);
        if groups == 1 {
            let body = plan.body(net, a.e, 4);
            let v = h.value(&c, &a, &plan, &body);
            let f = h.release(&c, &a, &hid.account, &plan, &body, &v, &[s]);
            show(h, "new fee, the hidden signature checked again", &f, false);
        }
    }
    let plan = five.plan(net, &mut rng, 1, to);
    let body = plan.body(net, a.e, 3);
    let (v, s) = (h.value(&c, &a, &plan, &body), [0, 1, 3, 4].map(|i| five.approve(net, ring, i, &plan)));
    let f = h.release(&c, &a, &five.account, &plan, &body, &v, &s);
    show(h, "four hidden signers of five", &f, false);
    if h.debts {
        let m = sole.devices[0].export(&ring.p).unwrap();
        let nothing = h.null(&sole.account.policy.clone(), [0; 4], &[]).node;
        h.base.steps.clear();
        for (groups, apart) in [(1, false), (2, false), (1, true), (2, true)] {
            let plan = sole.plan(net, &mut rng, groups, to);
            let (body, id) = (plan.body(net, a.e, 3), plan.head.txid(net));
            let (d, v) = (m.draw(net, &ring.p, &mut rng, &message(net, &plan), &id), h.value(&c, &a, &plan, &body));
            let mut p = h.start(&v, &sole.account, &plan);
            if apart {
                p.node = nothing.clone();
                let linked = h.link(&p, None, 0, &m, &d, id);
                p = h.beside(&c, &a, &v, &linked);
            } else {
                p = h.link(&p, Some(v.y), 0, &m, &d, id);
            }
            let node = h.close(&c, &a, &p, &plan, &body, None, None);
            let f = Form { bodies: vec![body], node, row: Some(sole.row(net, ring, 0, &plan, &d)) };
            show(
                h,
                &format!("clear signer last, {groups} groups, link {} the value proof", if apart { "apart from" } else { "on" }),
                &f,
                false,
            );
            if (groups, apart) == (1, false) {
                let g = h.lift(&c, &tip, &f);
                show(h, "after approval, ledger moved", &g, false);
                let g = h.update(&c, &a, &f);
                show(h, "after approval, without the token", &g, false);
                let g = h.bump(&c, &a, &plan, &plan.body(net, a.e, 4), &f);
                show(h, "new fee under a lattice row", &g, false);
                forms.push(f);
            }
        }
        // two of three: a link and a hidden signature, in rl or in sgx; then two links, of which either rides
        for how in ["rl", "sgx", "left", "right"] {
            let plan = three.plan(net, &mut rng, 1, to);
            let (body, id, msg) = (plan.body(net, a.e, 3), plan.head.txid(net), message(net, &plan));
            let m = [0, 1].map(|i| three.devices[i].export(&ring.p).unwrap());
            let (d, v) = ([0, 1].map(|i| m[i].draw(net, &ring.p, &mut rng, &msg, &id)), h.value(&c, &a, &plan, &body));
            let start = h.start(&v, &three.account, &plan);
            let p = h.link(&start, (how != "sgx").then_some(v.y), 0, &m[0], &d[0], id);
            let (node, rides) = match how {
                "rl" => (h.close(&c, &a, &p, &plan, &body, Some(&three.approve(net, ring, 2, &plan)), None), 0),
                "sgx" => {
                    let p = h.sign(&p, &three.approve(net, ring, 2, &plan));
                    let p = h.beside(&c, &a, &v, &p);
                    (h.close(&c, &a, &p, &plan, &body, None, None), 0)
                }
                _ => {
                    let (p, r) = (h.link(&p, Some(v.y), 1, &m[1], &d[1], id), (how == "right") as usize);
                    let n = h.close(&c, &a, &p, &plan, &body, None, None);
                    let x = core(net, &mut h.base.book, &body);
                    (h.pay(&n, x, &three.row(net, ring, 1 - r, &plan, &d[1 - r]), Some((d[r].k, r == 0)), None), r)
                }
            };
            let mut f = Form { bodies: vec![body], node, row: Some(three.row(net, ring, rides, &plan, &d[rides])) };
            if f.node.id != 11 {
                f = h.lift(&c, &a, &f);
            }
            show(h, &format!("two of three, {how}"), &f, false);
        }
    }
    let f = h.update(&c, &tip, &forms[0]);
    show(h, "someone else's form updated", &f, false);
    let f = h.to_block(&c, &tip, &forms[0]);
    show(h, "one payment to a block", &f, true);
    let f = h.merge(&c, &tip, &[&forms[0], &forms[1]], false);
    show(h, "two payments merged", &f, false);
    while forms.len() < 16 {
        let plan = hid.plan(net, &mut rng, 1, to);
        let body = plan.body(net, a.e, 3);
        let (v, s) = (h.value(&c, &a, &plan, &body), hid.approve(net, ring, 0, &plan));
        forms.push(h.release(&c, &a, &hid.account, &plan, &body, &v, &[s]));
    }
    h.base.steps.clear();
    for (n, large) in [(8, false), (16, false), (16, true)].into_iter().filter(|x| h.debts || !x.1).collect::<Vec<_>>() {
        let f = h.merge(&c, &tip, &forms[..n].iter().collect::<Vec<_>>(), large);
        let f = h.seal(&f);
        show(h, &format!("{n} payments to a block{}", if large { ", on the leaf of 32 rows" } else { "" }), &f, true);
    }
}
fn main() {
    let (a, net): (Vec<String>, _) = (std::env::args().skip(1).collect(), Net::test());
    if a.len() < 2 || !["debts", "alone"].contains(&&*a[1]) {
        eprintln!("usage: flows DIR debts|alone [ideal]");
        std::process::exit(2);
    }
    let (ring, debts) = (Ring::new(&net), a[1] == "debts");
    if a.len() > 2 {
        run(&mut Host::new(&net, &ring, debts, Ideal::new(&a[0], &ring), 1));
    } else {
        let loaded = Loaded::new(&net, &a[0], debts.then_some(&ring));
        run(&mut Host::new(&net, &ring, debts, Real::new(&loaded, &ring), 1));
    }
}
